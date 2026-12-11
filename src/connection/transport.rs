//! Platform-specific IPC sockets and length-prefixed message framing: the
//! transport that moves framed messages in and out over the local socket.

use core::hash::{Hash as _, Hasher as _};
use std::{
    ffi::{OsStr, OsString},
    io::{BufReader, Read, Write as _},
    path::Path,
};
#[cfg(not(target_os = "windows"))]
use std::{
    os::unix::net::{SocketAddr, UnixListener},
    path::PathBuf,
};

use rustc_hash::FxHasher;

use super::{IpcError, IpcResult, Sink, Wire};
use crate::proc::Pid;

pub(super) const SOCKET_NAME_PREFIX: &str = "subspy-";
pub(super) const SOCKET_NAME_SUFFIX: &str = ".sock";

// IPC runs over Unix domain sockets: std's on Unix, and uds_windows' AF_UNIX
// sockets on Windows until std supports them there (rust-lang/rust#56533).
#[cfg(not(target_os = "windows"))]
pub type IpcStream = std::os::unix::net::UnixStream;
#[cfg(target_os = "windows")]
pub type IpcStream = uds_windows::UnixStream;

/// A listening socket that removes its socket file, if any, when dropped.
#[cfg(not(target_os = "windows"))]
pub struct IpcListener {
    listener: UnixListener,
    /// The socket file. Abstract sockets have none.
    path: Option<PathBuf>,
}
#[cfg(target_os = "windows")]
pub type IpcListener = uds_windows::UnixListener;

#[cfg(not(target_os = "windows"))]
impl IpcListener {
    /// Iterates over incoming connections.
    pub fn incoming(&self) -> std::os::unix::net::Incoming<'_> {
        self.listener.incoming()
    }
}

#[cfg(not(target_os = "windows"))]
impl Drop for IpcListener {
    fn drop(&mut self) {
        if let Some(path) = &self.path {
            let _ = std::fs::remove_file(path);
        }
    }
}

/// Whether IPC uses filesystem sockets that need manual cleanup.
///
/// Only Linux and Android have an abstract namespace, where the kernel drops the
/// socket when the owning process exits. Everywhere else a socket is a file in
/// the temp directory that outlives a crashed server.
#[must_use]
pub const fn uses_filesystem_sockets() -> bool {
    cfg!(not(any(target_os = "linux", target_os = "android")))
}

/// Returns `true` if the error indicates no server is listening.
///
/// Covers the common cases: no socket exists (`NotFound`), server not
/// accepting (`ConnectionRefused`), and stale/dead sockets that produce
/// `ConnectionReset` or `ConnectionAborted`. On Windows, `WSAEINVAL`
/// (error 10022) from a stale `AF_UNIX` socket file is also treated as
/// retryable.
#[inline]
#[must_use]
pub fn server_not_started(error: &std::io::Error) -> bool {
    #[cfg(target_os = "windows")]
    {
        if error.raw_os_error() == Some(windows_sys::Win32::Networking::WinSock::WSAEINVAL) {
            return true;
        }
    }

    matches!(
        error.kind(),
        std::io::ErrorKind::ConnectionRefused
            | std::io::ErrorKind::NotFound
            | std::io::ErrorKind::ConnectionReset
            | std::io::ErrorKind::ConnectionAborted
    )
}

/// Size of the LE u32 length prefix prepended to every IPC message.
pub(super) const MSG_PREFIX_LEN: usize = size_of::<u32>();

/// Maximum encoded size of a fixed-size IPC message stored in a stack buffer.
/// The largest is `ServerMessage::Indexing { u32, u32 }` at 9 bytes.
pub(super) const MAX_FIXED_MSG_LEN: usize = 9;

/// Stack buffer size for [`write_full_message_fixed`]'s single-write fast path.
const INLINE_WRITE_BUF_LEN: usize = MSG_PREFIX_LEN + MAX_FIXED_MSG_LEN;

/// Encodes `msg` into `buf` with a LE u32 length prefix and writes the
/// entire framed message to `conn` in a single `write_all` call.
///
/// `buf` is cleared and reused to avoid allocating on every call. The
/// length prefix is reserved up front, the message is encoded after it,
/// and the prefix is backfilled before writing.
///
/// # Errors
///
/// Returns [`std::io::Error`] if writing to `conn` fails.
pub fn encode_and_write(
    conn: &mut BufReader<IpcStream>,
    msg: &impl Wire,
    buf: &mut Vec<u8>,
) -> std::io::Result<()> {
    buf.clear();
    buf.extend_from_slice(&[0u8; MSG_PREFIX_LEN]);
    msg.encode(buf);
    let msg_len = (buf.len() - MSG_PREFIX_LEN) as u32;
    buf[..MSG_PREFIX_LEN].copy_from_slice(&msg_len.to_le_bytes());
    conn.get_mut().write_all(buf)
}

/// Writes a fixed-size `msg` to `conn`, prepended by the length as a LE u32.
///
/// The message is encoded after its length prefix in a stack buffer, and both
/// go out in a single `write_all` call.
///
/// # Errors
///
/// Returns `std::io::Error` if writing to `conn` fails.
///
/// # Panics
///
/// Panics if `msg` encodes to more than [`MAX_FIXED_MSG_LEN`] bytes.
#[inline]
pub fn write_full_message_fixed(
    conn: &mut BufReader<IpcStream>,
    msg: &impl Wire,
) -> std::io::Result<()> {
    let mut frame = StackFrame::new();
    msg.encode(&mut frame);
    conn.get_mut().write_all(frame.finish())
}

/// A length prefix and a message of at most [`MAX_FIXED_MSG_LEN`] bytes.
struct StackFrame {
    buf: [u8; INLINE_WRITE_BUF_LEN],
    len: usize,
}

impl StackFrame {
    const fn new() -> Self {
        Self {
            buf: [0; INLINE_WRITE_BUF_LEN],
            len: MSG_PREFIX_LEN,
        }
    }

    /// Fills in the length prefix and returns the frame's bytes.
    fn finish(&mut self) -> &[u8] {
        let msg_len = (self.len - MSG_PREFIX_LEN) as u32;
        self.buf[..MSG_PREFIX_LEN].copy_from_slice(&msg_len.to_le_bytes());
        &self.buf[..self.len]
    }
}

impl Sink for StackFrame {
    fn put(&mut self, bytes: &[u8]) {
        let end = self.len + bytes.len();
        self.buf[self.len..end].copy_from_slice(bytes);
        self.len = end;
    }
}

/// Reads a length-prefixed message of at most [`MAX_FIXED_MSG_LEN`] bytes into
/// a stack buffer and decodes it.
///
/// # Errors
///
/// Returns [`IpcError::IO`] if reading fails, [`IpcError::MessageLength`] if the
/// incoming message is longer than [`MAX_FIXED_MSG_LEN`], or
/// [`IpcError::Request`] or [`IpcError::Response`] if it cannot be decoded.
pub fn read_full_message_fixed<T: Wire>(conn: &mut BufReader<IpcStream>) -> IpcResult<T>
where
    IpcError: From<T::Error>,
{
    let mut len_buf = [0u8; 4];
    conn.read_exact(&mut len_buf)?;
    let msg_len = u32::from_le_bytes(len_buf) as usize;
    let mut buffer = [0u8; MAX_FIXED_MSG_LEN];
    let Some(payload) = buffer.get_mut(..msg_len) else {
        return Err(IpcError::MessageLength {
            len: msg_len,
            max: MAX_FIXED_MSG_LEN,
        });
    };
    conn.read_exact(payload)?;
    Ok(T::from_bytes(payload)?)
}

/// Reads from `conn` into `buffer` expecting the message length as a LE u32 first.
///
/// The caller is responsible for setting any socket timeout via
/// `set_read_timeout` before calling this function.
///
/// # Errors
///
/// Returns [`std::io::Error`] if reading fails or the timeout elapses.
pub fn read_full_message(
    conn: &mut BufReader<IpcStream>,
    buffer: &mut Vec<u8>,
) -> std::io::Result<()> {
    buffer.clear();
    let msg_len = {
        let mut len_buf = [0u8; 4];
        conn.read_exact(&mut len_buf)?;
        u32::from_le_bytes(len_buf) as usize
    };
    buffer.resize(msg_len, 0);
    conn.read_exact(buffer)
}

/// Returns the socket path used for IPC on the current platform.
///
/// On Unix with namespace support, returns a short name like `subspy-{hash}.sock`.
/// On Unix without namespace support or on Windows, returns a filesystem path
/// like `{tmpdir}/subspy-{hash}.sock`.
#[must_use]
pub fn ipc_socket_path(path: &Path) -> OsString {
    let mut hasher = FxHasher::default();
    path.hash(&mut hasher);
    let hash = hasher.finish();

    if !uses_filesystem_sockets() {
        return socket_name(hash).into();
    }

    let mut sock_path = std::env::temp_dir();
    sock_path.push(socket_name(hash));
    sock_path.into_os_string()
}

fn socket_name(hash: u64) -> String {
    format!("{SOCKET_NAME_PREFIX}{hash}{SOCKET_NAME_SUFFIX}")
}

/// The address of the socket at `sock_path`: an abstract name on Linux and
/// Android, a socket file elsewhere.
#[cfg(not(target_os = "windows"))]
fn socket_addr(sock_path: &OsStr) -> std::io::Result<SocketAddr> {
    #[cfg(target_os = "android")]
    use std::os::android::net::SocketAddrExt as _;
    #[cfg(target_os = "linux")]
    use std::os::linux::net::SocketAddrExt as _;

    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        SocketAddr::from_abstract_name(sock_path.as_encoded_bytes())
    }
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    {
        SocketAddr::from_pathname(sock_path)
    }
}

/// Connects to the IPC socket at the given socket path (as returned by
/// [`ipc_socket_path`]).
///
/// # Errors
///
/// Returns `std::io::Error` if the connection cannot be established.
pub fn ipc_connect(sock_path: &OsStr) -> std::io::Result<IpcStream> {
    #[cfg(not(target_os = "windows"))]
    {
        IpcStream::connect_addr(&socket_addr(sock_path)?)
    }
    #[cfg(target_os = "windows")]
    {
        IpcStream::connect(sock_path)
    }
}

/// Returns the ID of the process at the other end of `stream`, or `None` if it
/// is outside this process's PID namespace.
///
/// # Errors
///
/// Returns [`std::io::Error`] if `getsockopt(SO_PEERCRED)` fails.
///
/// # Panics
///
/// Panics if `getsockopt(SO_PEERCRED)` does not return a whole `ucred`.
#[cfg(any(target_os = "linux", target_os = "android"))]
pub fn peer_pid(stream: &IpcStream) -> std::io::Result<Option<Pid>> {
    use std::os::fd::AsRawFd as _;

    let mut cred = libc::ucred {
        pid: 0,
        uid: 0,
        gid: 0,
    };
    let mut len = size_of::<libc::ucred>() as libc::socklen_t;
    // SAFETY: `cred` and `len` describe a writable `ucred`, which is what
    // `SO_PEERCRED` writes.
    let ret = unsafe {
        libc::getsockopt(
            stream.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            (&raw mut cred).cast(),
            &raw mut len,
        )
    };
    if ret == -1 {
        return Err(std::io::Error::last_os_error());
    }
    assert_eq!(len as usize, size_of::<libc::ucred>());
    // The kernel reports 0 for a peer outside this PID namespace.
    Ok((cred.pid != 0).then_some(cred.pid))
}

/// Returns the ID of the process at the other end of `stream`.
///
/// # Errors
///
/// Returns [`std::io::Error`] if `getsockopt(LOCAL_PEERPID)` fails.
///
/// # Panics
///
/// Panics if `getsockopt(LOCAL_PEERPID)` does not return a whole process ID.
#[cfg(target_os = "macos")]
pub fn peer_pid(stream: &IpcStream) -> std::io::Result<Option<Pid>> {
    use std::os::fd::AsRawFd as _;

    let mut pid: Pid = 0;
    let mut len = size_of::<Pid>() as libc::socklen_t;
    // SAFETY: `pid` and `len` describe a writable `pid_t`, which is what
    // `LOCAL_PEERPID` writes.
    let ret = unsafe {
        libc::getsockopt(
            stream.as_raw_fd(),
            libc::SOL_LOCAL,
            libc::LOCAL_PEERPID,
            (&raw mut pid).cast(),
            &raw mut len,
        )
    };
    if ret == -1 {
        return Err(std::io::Error::last_os_error());
    }
    assert_eq!(len as usize, size_of::<Pid>());
    Ok(Some(pid))
}

/// Returns `None`, as this platform does not report the peer's process ID.
///
/// # Errors
///
/// Never fails.
#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_os = "macos",
    target_os = "windows"
)))]
pub const fn peer_pid(_stream: &IpcStream) -> std::io::Result<Option<Pid>> {
    Ok(None)
}

/// Returns the ID of the process at the other end of `stream`.
///
/// # Errors
///
/// Returns [`std::io::Error`] if `SIO_AF_UNIX_GETPEERPID` fails.
///
/// # Panics
///
/// Panics if `SIO_AF_UNIX_GETPEERPID` succeeds without writing a PID.
#[cfg(target_os = "windows")]
pub fn peer_pid(stream: &IpcStream) -> std::io::Result<Option<Pid>> {
    use std::os::windows::io::AsRawSocket as _;

    use windows_sys::Win32::Networking::WinSock::{SIO_AF_UNIX_GETPEERPID, SOCKET_ERROR, WSAIoctl};

    let mut pid: Pid = 0;
    let mut returned: u32 = 0;
    // SAFETY: the output buffer is a writable `u32`, which is what
    // `SIO_AF_UNIX_GETPEERPID` writes, and the call is synchronous.
    let ret = unsafe {
        WSAIoctl(
            stream.as_raw_socket() as usize,
            SIO_AF_UNIX_GETPEERPID,
            std::ptr::null(),
            0,
            (&raw mut pid).cast(),
            size_of::<Pid>() as u32,
            &raw mut returned,
            std::ptr::null_mut(),
            None,
        )
    };
    if ret == SOCKET_ERROR {
        return Err(std::io::Error::last_os_error());
    }
    // The AF_UNIX provider writes the ID but reports 0 bytes returned. No
    // process has ID 0.
    assert_ne!(pid, 0);
    Ok(Some(pid))
}

/// Creates a new listener for incoming client connections to the watch server for `root_dir`.
///
/// On platforms using filesystem sockets (Windows, or Unix without namespace
/// support), a stale socket file from a crashed server is detected and removed
/// automatically.
///
/// # Errors
///
/// Returns [`IpcError::SocketInUse`] if the socket for `root_dir` is in use, or
/// [`IpcError::IO`] if the listener cannot be created.
pub fn create_listener(root_dir: &Path) -> IpcResult<IpcListener> {
    let sock_path = ipc_socket_path(root_dir);
    match bind(&sock_path) {
        Err(e) if e.kind() == std::io::ErrorKind::AddrInUse => {
            if uses_filesystem_sockets()
                && ipc_connect(&sock_path).is_err_and(|error| server_not_started(&error))
                && std::fs::remove_file(&sock_path).is_ok()
            {
                Ok(bind(&sock_path)?)
            } else {
                Err(IpcError::SocketInUse(root_dir.to_path_buf()))
            }
        }
        result => Ok(result?),
    }
}

/// Listens on the socket at `sock_path`.
#[cfg(not(target_os = "windows"))]
fn bind(sock_path: &OsStr) -> std::io::Result<IpcListener> {
    Ok(IpcListener {
        listener: UnixListener::bind_addr(&socket_addr(sock_path)?)?,
        path: uses_filesystem_sockets().then(|| PathBuf::from(sock_path)),
    })
}

/// Listens on the socket at `sock_path`.
#[cfg(target_os = "windows")]
fn bind(sock_path: &OsStr) -> std::io::Result<IpcListener> {
    uds_windows::UnixListener::bind(sock_path)
}

/// Removes the socket file for `root_dir` if it exists on the filesystem.
/// No-op on platforms using abstract/namespaced sockets.
pub fn cleanup_socket(root_dir: &Path) {
    if !uses_filesystem_sockets() {
        return;
    }
    let sock_path = ipc_socket_path(root_dir);
    let _ = std::fs::remove_file(&sock_path);
}
