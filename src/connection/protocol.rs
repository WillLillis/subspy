//! IPC message types exchanged between the client and the watch server, plus
//! the wire-format stability tests that pin their byte layout.

use thiserror::Error;

use crate::{StatusSummary, connection::IPC_VERSION, git::path::GitPath};

use super::wire::{Malformed, Sink, Wire};

/// A client's request. Its encoding leads with the client's protocol version.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClientMessage {
    Reindex { pid: u32 },
    Shutdown,
    Status(u32),
    Debug,
}

/// The watch server's internal state snapshot, sent as the
/// `ServerMessage::DebugInfo` payload in response to a debug request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DebugState {
    pub server_pid: u32,
    pub rayon_threads: u32,
    /// Progress subscribers and the update each has not read yet:
    /// `(pid, Some((curr, total)))`.
    #[expect(clippy::type_complexity)]
    pub progress_subscribers: Option<Vec<(u32, Option<(u32, u32)>)>>,
    /// Pending event count on the git-side watcher, `None` while parked.
    pub git_watch_pending: Option<u32>,
    /// Pending event count on the tree-side watcher, `None` while parked.
    pub tree_watch_pending: Option<u32>,
    /// Watched submodules: `(relative_path, workdir_path)`.
    pub submodules: Vec<(String, String)>,
    pub root_path: String,
    pub socket_name: String,
    pub submodule_statuses: Option<Vec<(String, StatusSummary)>>,
    /// In-flight rayon tasks: `(relative_path, state)`, where state is
    /// "active", "active (cancelling)", "dirty", or "dirty (cancelling)".
    pub in_flight: Option<Vec<(String, String)>>,
    /// The last watcher error that triggered a reindex, if any.
    pub last_watcher_error: Option<String>,
    /// Root-relative submodule ancestor directories watched as non-recursive
    /// tripwires.
    pub tripwires: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ServerMessage {
    /// Answers a request from another protocol version. Its encoding
    /// (`[0][server_version]`) never changes, so every client can read it.
    VersionMismatch {
        server_version: u8,
    },
    Status {
        statuses: Vec<(GitPath, StatusSummary)>,
        total: u32,
    },
    Indexing {
        curr: u32,
        total: u32,
    },
    ShutdownAck,
    DebugInfo(Box<DebugState>),
    /// Ends a reindex request whose indexing pass failed, or answers a status
    /// request when no indexing pass has completed.
    IndexingFailed,
}

/// Why the bytes could not be decoded as a request.
#[derive(Debug, Error, PartialEq, Eq)]
pub enum RequestError {
    #[error(transparent)]
    Malformed(#[from] Malformed),
    #[error("unknown IPC request {0}")]
    UnknownMessage(u8),
    #[error("request from protocol version {0}")]
    OtherVersion(u8),
}

/// Why the bytes could not be decoded as a response.
#[derive(Debug, Error)]
pub enum ResponseError {
    #[error(transparent)]
    Malformed(#[from] Malformed),
    #[error("unknown IPC response {0}")]
    UnknownMessage(u8),
}

impl Wire for ClientMessage {
    type Error = RequestError;

    fn encode(&self, out: &mut impl Sink) {
        IPC_VERSION.encode(out);
        match self {
            Self::Reindex { pid } => {
                0u8.encode(out);
                pid.encode(out);
            }
            Self::Shutdown => 1u8.encode(out),
            Self::Status(pid) => {
                2u8.encode(out);
                pid.encode(out);
            }
            Self::Debug => 3u8.encode(out),
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, RequestError> {
        // Checked first, so a client of any version can be told it mismatches.
        let version = u8::decode(input)?;
        if version != IPC_VERSION {
            return Err(RequestError::OtherVersion(version));
        }
        match u8::decode(input)? {
            0 => Ok(Self::Reindex {
                pid: Wire::decode(input)?,
            }),
            1 => Ok(Self::Shutdown),
            2 => Ok(Self::Status(Wire::decode(input)?)),
            3 => Ok(Self::Debug),
            tag => Err(RequestError::UnknownMessage(tag)),
        }
    }
}

impl Wire for DebugState {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        let Self {
            server_pid,
            rayon_threads,
            progress_subscribers,
            git_watch_pending,
            tree_watch_pending,
            submodules,
            root_path,
            socket_name,
            submodule_statuses,
            in_flight,
            last_watcher_error,
            tripwires,
        } = self;
        server_pid.encode(out);
        rayon_threads.encode(out);
        progress_subscribers.encode(out);
        git_watch_pending.encode(out);
        tree_watch_pending.encode(out);
        submodules.encode(out);
        root_path.encode(out);
        socket_name.encode(out);
        submodule_statuses.encode(out);
        in_flight.encode(out);
        last_watcher_error.encode(out);
        tripwires.encode(out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        Ok(Self {
            server_pid: Wire::decode(input)?,
            rayon_threads: Wire::decode(input)?,
            progress_subscribers: Wire::decode(input)?,
            git_watch_pending: Wire::decode(input)?,
            tree_watch_pending: Wire::decode(input)?,
            submodules: Wire::decode(input)?,
            root_path: Wire::decode(input)?,
            socket_name: Wire::decode(input)?,
            submodule_statuses: Wire::decode(input)?,
            in_flight: Wire::decode(input)?,
            last_watcher_error: Wire::decode(input)?,
            tripwires: Wire::decode(input)?,
        })
    }
}

impl Wire for ServerMessage {
    type Error = ResponseError;

    fn encode(&self, out: &mut impl Sink) {
        match self {
            Self::VersionMismatch { server_version } => {
                0u8.encode(out);
                server_version.encode(out);
            }
            Self::Status { statuses, total } => {
                1u8.encode(out);
                statuses.encode(out);
                total.encode(out);
            }
            Self::Indexing { curr, total } => {
                2u8.encode(out);
                curr.encode(out);
                total.encode(out);
            }
            Self::ShutdownAck => 3u8.encode(out),
            Self::DebugInfo(state) => {
                4u8.encode(out);
                state.encode(out);
            }
            Self::IndexingFailed => 5u8.encode(out),
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, ResponseError> {
        match u8::decode(input)? {
            0 => Ok(Self::VersionMismatch {
                server_version: Wire::decode(input)?,
            }),
            1 => Ok(Self::Status {
                statuses: Wire::decode(input)?,
                total: Wire::decode(input)?,
            }),
            2 => Ok(Self::Indexing {
                curr: Wire::decode(input)?,
                total: Wire::decode(input)?,
            }),
            3 => Ok(Self::ShutdownAck),
            4 => Ok(Self::DebugInfo(Box::new(Wire::decode(input)?))),
            5 => Ok(Self::IndexingFailed),
            tag => Err(ResponseError::UnknownMessage(tag)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use pretty_assertions::assert_eq;

    /// Asserts that every fixed-size IPC message fits in the stack frame that
    /// `write_full_message_fixed` encodes into.
    #[test]
    fn fixed_messages_fit_inline_write_buffer() {
        use crate::connection::transport::MAX_FIXED_MSG_LEN;

        let fixed_messages: &[(&str, Vec<u8>)] = &[
            (
                "ClientMessage::Reindex",
                ClientMessage::Reindex { pid: u32::MAX }.to_bytes(),
            ),
            (
                "ClientMessage::Shutdown",
                ClientMessage::Shutdown.to_bytes(),
            ),
            (
                "ClientMessage::Status",
                ClientMessage::Status(u32::MAX).to_bytes(),
            ),
            ("ClientMessage::Debug", ClientMessage::Debug.to_bytes()),
            (
                "ServerMessage::Indexing",
                ServerMessage::Indexing {
                    curr: u32::MAX,
                    total: u32::MAX,
                }
                .to_bytes(),
            ),
            (
                "ServerMessage::ShutdownAck",
                ServerMessage::ShutdownAck.to_bytes(),
            ),
            (
                "ServerMessage::IndexingFailed",
                ServerMessage::IndexingFailed.to_bytes(),
            ),
            (
                "ServerMessage::VersionMismatch",
                ServerMessage::VersionMismatch {
                    server_version: u8::MAX,
                }
                .to_bytes(),
            ),
        ];

        for (name, encoded) in fixed_messages {
            assert!(
                encoded.len() <= MAX_FIXED_MSG_LEN,
                "{name} encoded to {} bytes, exceeds MAX_FIXED_MSG_LEN ({MAX_FIXED_MSG_LEN})",
                encoded.len(),
            );
        }
    }

    #[test]
    fn client_message_round_trip() {
        let message = ClientMessage::Status(42);
        let encoded = message.to_bytes();
        let decoded = ClientMessage::from_bytes(&encoded).unwrap();
        assert_eq!(message, decoded);
    }

    /// Another version's request is recognized whatever follows its version.
    #[test]
    fn other_version_is_read_first() {
        let request = [IPC_VERSION + 1, 0xff, 0xff];
        assert_eq!(
            ClientMessage::from_bytes(&request),
            Err(RequestError::OtherVersion(IPC_VERSION + 1))
        );
    }

    #[test]
    fn version_mismatch_round_trip() {
        let msg = ServerMessage::VersionMismatch { server_version: 7 };
        let encoded = msg.to_bytes();
        let decoded = ServerMessage::from_bytes(&encoded).unwrap();
        assert_eq!(msg, decoded);
    }

    /// Every field holds a distinct value, so encoding the fields in a different
    /// order than they are decoded fails the round trip.
    #[test]
    fn debug_state_round_trip() {
        let msg = ServerMessage::DebugInfo(Box::new(DebugState {
            server_pid: 1,
            rayon_threads: 2,
            progress_subscribers: Some(vec![(3, None), (4, Some((5, 6)))]),
            git_watch_pending: Some(7),
            tree_watch_pending: Some(8),
            submodules: vec![("sub".into(), "/root/sub".into())],
            root_path: "/root".into(),
            socket_name: "subspy-9.sock".into(),
            submodule_statuses: Some(vec![("sub".into(), StatusSummary::NEW_COMMITS)]),
            in_flight: Some(vec![("sub".into(), "active".into())]),
            last_watcher_error: Some("error".into()),
            tripwires: vec!["dir".into()],
        }));
        assert_eq!(ServerMessage::from_bytes(&msg.to_bytes()).unwrap(), msg);
    }

    /// Hardcoded byte sequences for every IPC message variant. If any of these
    /// change, the wire format has broken: bump `IPC_VERSION` and update the
    /// expected byte slices to match the actual bytes shown in the failure output.
    /// `DebugState` is the exception: `subspy debug` is a developer utility, so
    /// its payload may change shape without a version bump. Update its bytes only.
    #[test]
    #[allow(clippy::too_many_lines)]
    fn wire_format_stability() {
        use crate::{StatusSummary, connection::DebugState};

        let cases: &[(&str, Vec<u8>, &[u8])] = &[
            (
                "ClientMessage::Reindex { pid: 1 }",
                ClientMessage::Reindex { pid: 1 }.to_bytes(),
                // version(2) | variant(0) | pid(1,0,0,0)
                &[2, 0, 1, 0, 0, 0],
            ),
            (
                "ClientMessage::Shutdown",
                ClientMessage::Shutdown.to_bytes(),
                // version(2) | variant(1)
                &[2, 1],
            ),
            (
                "ClientMessage::Status(42)",
                ClientMessage::Status(42).to_bytes(),
                // version(2) | variant(2) | pid(42,0,0,0)
                &[2, 2, 42, 0, 0, 0],
            ),
            (
                "ClientMessage::Debug",
                ClientMessage::Debug.to_bytes(),
                // version(2) | variant(3)
                &[2, 3],
            ),
            (
                "ServerMessage::Status(empty, total=0)",
                ServerMessage::Status {
                    statuses: vec![],
                    total: 0,
                }
                .to_bytes(),
                // variant(1) | vec_len(0,0,0,0) | total(0,0,0,0)
                &[1, 0, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                "ServerMessage::Status(one entry, total=3)",
                ServerMessage::Status {
                    statuses: vec![(GitPath::from("sub"), StatusSummary::MODIFIED_CONTENT)],
                    total: 3,
                }
                .to_bytes(),
                // variant(1) | vec_len(1,0,0,0) | path_len(3,0,0,0) | "sub" | flags(1)
                // | total(3,0,0,0)
                &[1, 1, 0, 0, 0, 3, 0, 0, 0, b's', b'u', b'b', 1, 3, 0, 0, 0],
            ),
            (
                "ServerMessage::Indexing { curr: 5, total: 10 }",
                ServerMessage::Indexing { curr: 5, total: 10 }.to_bytes(),
                // variant(2) | curr(5,0,0,0) | total(10,0,0,0)
                &[2, 5, 0, 0, 0, 10, 0, 0, 0],
            ),
            (
                "ServerMessage::ShutdownAck",
                ServerMessage::ShutdownAck.to_bytes(),
                // variant(3)
                &[3],
            ),
            (
                "ServerMessage::DebugInfo(empty)",
                ServerMessage::DebugInfo(Box::new(DebugState {
                    server_pid: 0,
                    rayon_threads: 0,
                    progress_subscribers: None,
                    git_watch_pending: None,
                    tree_watch_pending: None,
                    submodules: vec![],
                    root_path: String::new(),
                    socket_name: String::new(),
                    submodule_statuses: None,
                    in_flight: None,
                    last_watcher_error: None,
                    tripwires: vec![],
                }))
                .to_bytes(),
                // variant(4)
                // | server_pid(0,0,0,0) | rayon_threads(0,0,0,0)
                // | progress_subscribers:None(0)
                // | git_watch_pending:None(0)
                // | tree_watch_pending:None(0)
                // | submodules:empty(0,0,0,0)
                // | root_path:""(0,0,0,0)
                // | socket_name:""(0,0,0,0)
                // | submodule_statuses:None(0)
                // | in_flight:None(0)
                // | last_watcher_error:None(0)
                // | tripwires:empty(0,0,0,0)
                &[
                    4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0,
                ],
            ),
            (
                "ServerMessage::VersionMismatch { server_version: 1 }",
                ServerMessage::VersionMismatch { server_version: 1 }.to_bytes(),
                // variant(0) | version(1)
                &[0, 1],
            ),
            (
                "ServerMessage::IndexingFailed",
                ServerMessage::IndexingFailed.to_bytes(),
                // variant(5)
                &[5],
            ),
        ];

        for (name, actual, expected) in cases {
            assert_eq!(
                actual, expected,
                "Wire format changed for {name}! \
                 If this is intentional, bump IPC_VERSION and update the expected bytes."
            );
        }
    }
}
