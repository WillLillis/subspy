//! The `stop` subcommand: sends shutdown requests to watch servers.

use std::{ffi::OsStr, path::Path, time::Duration};

use thiserror::Error;

use crate::{
    connection::{
        IpcError, IpcStream, ServerMessage, client::request_shutdown, discover_ipc_endpoints,
        ipc_connect, ipc_socket_path, peer_pid, server_not_started, set_recv_timeout,
        uses_filesystem_sockets,
    },
    proc::{Pid, terminate_process},
};

pub type ShutdownResult<T> = Result<T, ShutdownError>;

#[derive(Debug, Error)]
pub enum ShutdownError {
    #[error(transparent)]
    Ipc(#[from] IpcError),
    #[error("could not enumerate watch server sockets: {0}")]
    Discovery(#[source] std::io::Error),
    #[error("{failed} watch server(s) could not be stopped")]
    Incomplete { failed: usize },
    #[error(transparent)]
    Stop(#[from] StopError),
}

/// How [`stop_endpoint`] handled an endpoint.
enum Stopped {
    /// The server acknowledged the shutdown request.
    ShutDown,
    /// Nothing listened on the socket file, so it was removed.
    StaleSocketRemoved,
    /// No server was running. Holds the connect error.
    NotRunning(std::io::Error),
    /// The server did not acknowledge the shutdown request, so its process was
    /// terminated.
    Terminated { pid: Pid },
}

/// Why a watch server endpoint could not be stopped.
#[derive(Debug, Error)]
pub enum StopError {
    #[error(transparent)]
    Connect(std::io::Error),
    #[error("could not remove the socket: {0}")]
    RemoveSocket(#[source] std::io::Error),
    #[error("the server's process could not be identified: {0}")]
    PeerPid(#[source] std::io::Error),
    #[error("the platform does not report the server's process ID")]
    PeerPidUnavailable,
    #[error("terminating the server (pid {pid}) failed: {error}")]
    Terminate {
        pid: Pid,
        #[source]
        error: std::io::Error,
    },
}

/// Stops the watch server for `root_path`.
///
/// # Errors
///
/// Returns `Err` if the server cannot be reached or stopped.
pub fn shutdown(root_path: &Path) -> ShutdownResult<()> {
    let endpoint = ipc_socket_path(root_path);
    match stop_endpoint(&endpoint)? {
        Stopped::ShutDown => println!(
            "Successfully shutdown watch server for {}",
            root_path.display()
        ),
        Stopped::Terminated { pid } => println!(
            "Terminated watch server (pid {pid}) for {}",
            root_path.display()
        ),
        Stopped::StaleSocketRemoved => println!("Removed stale socket for {}", root_path.display()),
        Stopped::NotRunning(error) => Err(StopError::Connect(error))?,
    }
    Ok(())
}

/// Stops every watch server discoverable on this machine.
///
/// Servers that do not acknowledge shutdown are terminated. On platforms
/// whose sockets are files, stale sockets are removed.
///
/// # Errors
///
/// Returns `Err` if the socket namespace cannot be enumerated, or if any
/// endpoint cannot be stopped or cleaned up.
pub fn shutdown_all() -> ShutdownResult<()> {
    let endpoints = discover_ipc_endpoints().map_err(ShutdownError::Discovery)?;
    let mut failed = 0usize;

    for endpoint in &endpoints {
        let name = Path::new(endpoint).display();
        match stop_endpoint(endpoint) {
            Ok(Stopped::ShutDown) => println!("Successfully shutdown watch server at {name}"),
            Ok(Stopped::StaleSocketRemoved) => println!("Removed stale socket {name}"),
            Ok(Stopped::NotRunning(_)) => println!("Watch server at {name} already stopped"),
            Ok(Stopped::Terminated { pid }) => {
                println!("Terminated watch server (pid {pid}) at {name}");
            }
            Err(error) => {
                failed += 1;
                eprintln!("{name}: {error}");
            }
        }
    }

    if failed > 0 {
        return Err(ShutdownError::Incomplete { failed });
    }
    if endpoints.is_empty() {
        println!("No watch servers found");
    }
    Ok(())
}

/// Stops the server listening on `endpoint`.
///
/// The server is asked to shut down. One that answers with anything but an
/// acknowledgement, or not at all, is terminated instead. On platforms whose
/// sockets are files, a socket nothing listens on is removed.
fn stop_endpoint(endpoint: &OsStr) -> Result<Stopped, StopError> {
    let conn = match ipc_connect(endpoint) {
        Ok(conn) => conn,
        Err(error) if server_not_started(&error) => {
            if uses_filesystem_sockets() && remove_socket(endpoint)? {
                return Ok(Stopped::StaleSocketRemoved);
            }
            return Ok(Stopped::NotRunning(error));
        }
        Err(error) => return Err(StopError::Connect(error)),
    };
    stop_connected_endpoint(endpoint, conn)
}

/// Stops a connected server, terminating it if shutdown is not acknowledged.
fn stop_connected_endpoint(endpoint: &OsStr, conn: IpcStream) -> Result<Stopped, StopError> {
    /// How long a server has to acknowledge shutdown before it is terminated.
    const ACK_TIMEOUT: Duration = Duration::from_secs(1);

    let pid = peer_pid(&conn);

    let response = match set_recv_timeout(&conn, Some(ACK_TIMEOUT)) {
        Ok(()) => request_shutdown(conn),
        Err(e) => Err(e.into()),
    };
    if matches!(&response, Ok(ServerMessage::ShutdownAck)) {
        return Ok(Stopped::ShutDown);
    }
    log::warn!(
        "Shutdown request to {} was not acknowledged: {response:?}",
        endpoint.display()
    );
    let pid = match pid {
        Ok(Some(pid)) => pid,
        Ok(None) => return Err(StopError::PeerPidUnavailable),
        Err(error) => return Err(StopError::PeerPid(error)),
    };
    if let Err(error) = terminate_process(pid) {
        return Err(StopError::Terminate { pid, error });
    }
    if uses_filesystem_sockets() {
        remove_socket(endpoint)?;
    }
    Ok(Stopped::Terminated { pid })
}

/// Removes the socket file at `endpoint`, returning whether it existed.
fn remove_socket(endpoint: &OsStr) -> Result<bool, StopError> {
    match std::fs::remove_file(endpoint) {
        Ok(()) => Ok(true),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(StopError::RemoveSocket(error)),
    }
}
