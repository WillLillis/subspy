//! Platform-specific IPC sockets and length-prefixed message framing: the
//! transport that moves framed messages in and out over the local socket.

use core::hash::{Hash as _, Hasher as _};
use std::{
    ffi::{OsStr, OsString},
    io::{BufReader, Read, Write as _},
    path::Path,
    time::Duration,
};

#[cfg(not(target_os = "windows"))]
use interprocess::local_socket::{
    GenericFilePath, GenericNamespaced, ListenerOptions, Name, ToFsName as _, ToNsName as _,
};
use rustc_hash::FxHasher;

use super::{IpcError, IpcResult, Sink, Wire};
use crate::proc::Pid;

pub(super) const SOCKET_NAME_PREFIX: &str = "subspy-";
pub(super) const SOCKET_NAME_SUFFIX: &str = ".sock";

// Platform-specific IPC stream and listener types.
//
// On Unix, we use interprocess's local sockets (Unix domain sockets).
// On Windows, interprocess only supports named pipes, which lack native
// read timeouts (SO_RCVTIMEO). We use uds_windows instead, which provides
// AF_UNIX sockets with full timeout support.
//
// Once std gains Unix domain socket support on Windows (rust-lang/rust#56533),
// interprocess can adopt it (kotauskas/interprocess#45) and we can drop
// uds_windows in favor of a single interprocess backend on all platforms.
#[cfg(not(target_os = "windows"))]
pub type IpcStream = interprocess::local_socket::Stream;
#[cfg(target_os = "windows")]
pub type IpcStream = uds_windows::UnixStream;

#[cfg(not(target_os = "windows"))]
pub type IpcListener = interprocess::local_socket::Listener;
#[cfg(target_os = "windows")]
pub type IpcListener = uds_windows::UnixListener;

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

/// Sets the receive timeout on the IPC stream.
///
/// # Errors
///
/// Returns `std::io::Error` if the timeout cannot be set.
#[cfg(not(target_os = "windows"))]
pub fn set_recv_timeout(stream: &IpcStream, timeout: Option<Duration>) -> std::io::Result<()> {
    use interprocess::local_socket::traits::Stream as _;
    stream.set_recv_timeout(timeout)
}

/// Sets the receive timeout on the IPC stream.
///
/// # Errors
///
/// Returns `std::io::Error` if the timeout cannot be set.
#[cfg(target_os = "windows")]
pub fn set_recv_timeout(stream: &IpcStream, timeout: Option<Duration>) -> std::io::Result<()> {
    stream.set_read_timeout(timeout)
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
/// [`set_recv_timeout`] before calling this function.
///
/// # Errors
///
/// Returns `std::io::Error` if reading fails or the timeout elapses.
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
    // SAFETY: `read_exact` will fill exactly `msg_len` bytes, so there's no
    // risk of reading uninitialized memory. We set the length first so
    // `read_exact` can write directly into the buffer without a redundant
    // zero-fill from `resize`.
    #[expect(
        clippy::uninit_vec,
        reason = "read_exact fills the buffer before it's read"
    )]
    {
        buffer.reserve(msg_len);
        unsafe {
            buffer.set_len(msg_len);
        };
    }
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

/// Converts a socket path string into an `interprocess` `Name`.
#[cfg(not(target_os = "windows"))]
fn ipc_name(sock_path: &OsStr) -> std::io::Result<Name<'_>> {
    if uses_filesystem_sockets() {
        sock_path.to_fs_name::<GenericFilePath>()
    } else {
        sock_path.to_ns_name::<GenericNamespaced>()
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
        use interprocess::local_socket::traits::Stream as _;
        let name = ipc_name(sock_path)?;
        IpcStream::connect(name)
    }
    #[cfg(target_os = "windows")]
    {
        IpcStream::connect(sock_path)
    }
}

/// Returns the ID of the process at the other end of `stream`, or `None` if the
/// platform does not report it.
///
/// # Errors
///
/// Returns [`std::io::Error`] if reading the peer's credentials fails.
#[cfg(all(unix, not(target_os = "macos")))]
pub fn peer_pid(stream: &IpcStream) -> std::io::Result<Option<Pid>> {
    use interprocess::local_socket::traits::StreamCommon as _;
    Ok(stream.peer_creds()?.pid())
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

    let IpcStream::UdSocket(stream) = stream;
    let mut pid: Pid = 0;
    let mut len = size_of::<Pid>() as libc::socklen_t;
    // SAFETY: `pid` and `len` describe a writable `pid_t`, which is what
    // `LOCAL_PEERPID` writes.
    let ret = unsafe {
        libc::getsockopt(
            stream.inner().as_raw_fd(),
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

    #[cfg(not(target_os = "windows"))]
    {
        let name = ipc_name(&sock_path)?;
        let opts = ListenerOptions::new().name(name);
        match opts.create_sync() {
            Ok(listener) => Ok(listener),
            Err(e) if e.kind() == std::io::ErrorKind::AddrInUse => {
                if uses_filesystem_sockets()
                    && ipc_connect(&sock_path).is_err_and(|error| server_not_started(&error))
                    && std::fs::remove_file(&sock_path).is_ok()
                {
                    let name = ipc_name(&sock_path)?;
                    Ok(ListenerOptions::new().name(name).create_sync()?)
                } else {
                    Err(IpcError::SocketInUse(root_dir.to_path_buf()))
                }
            }
            Err(e) => Err(e.into()),
        }
    }
    #[cfg(target_os = "windows")]
    {
        match uds_windows::UnixListener::bind(&sock_path) {
            Ok(listener) => Ok(listener),
            Err(e) if e.kind() == std::io::ErrorKind::AddrInUse => {
                if uses_filesystem_sockets()
                    && ipc_connect(&sock_path).is_err_and(|error| server_not_started(&error))
                    && std::fs::remove_file(&sock_path).is_ok()
                {
                    Ok(uds_windows::UnixListener::bind(&sock_path)?)
                } else {
                    Err(IpcError::SocketInUse(root_dir.to_path_buf()))
                }
            }
            Err(e) => Err(e.into()),
        }
    }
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
