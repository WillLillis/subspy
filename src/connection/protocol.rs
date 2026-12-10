//! IPC message types exchanged between the client and the watch server, plus
//! the wire-format stability tests that pin their byte layout.

use thiserror::Error;

use crate::{StatusSummary, git::path::GitPath};

use super::{
    IPC_VERSION,
    wire::{Malformed, Sink, Wire},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClientRequest {
    pub version: u8,
    pub message: ClientMessage,
}

impl ClientRequest {
    #[must_use]
    pub const fn new(message: ClientMessage) -> Self {
        Self {
            version: IPC_VERSION,
            message,
        }
    }
}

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
    VersionMismatch {
        server_version: u8,
    },
    /// Ends a reindex request whose indexing pass failed, or answers a status
    /// request when no indexing pass has completed.
    IndexingFailed,
}

/// Why the bytes could not be decoded as a message.
#[derive(Debug, Error)]
pub enum DecodeError {
    #[error(transparent)]
    Malformed(#[from] Malformed),
    #[error("unknown IPC message {0}")]
    UnknownMessage(u32),
}

impl Wire for ClientRequest {
    type Error = DecodeError;

    fn encode(&self, out: &mut impl Sink) {
        self.version.encode(out);
        self.message.encode(out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, DecodeError> {
        Ok(Self {
            version: Wire::decode(input)?,
            message: Wire::decode(input)?,
        })
    }
}

impl Wire for ClientMessage {
    type Error = DecodeError;

    fn encode(&self, out: &mut impl Sink) {
        match self {
            Self::Reindex { pid } => {
                0u32.encode(out);
                pid.encode(out);
            }
            Self::Shutdown => 1u32.encode(out),
            Self::Status(pid) => {
                2u32.encode(out);
                pid.encode(out);
            }
            Self::Debug => 3u32.encode(out),
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, DecodeError> {
        match u32::decode(input)? {
            0 => Ok(Self::Reindex {
                pid: Wire::decode(input)?,
            }),
            1 => Ok(Self::Shutdown),
            2 => Ok(Self::Status(Wire::decode(input)?)),
            3 => Ok(Self::Debug),
            tag => Err(DecodeError::UnknownMessage(tag)),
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
    type Error = DecodeError;

    fn encode(&self, out: &mut impl Sink) {
        match self {
            Self::Status { statuses, total } => {
                0u32.encode(out);
                statuses.encode(out);
                total.encode(out);
            }
            Self::Indexing { curr, total } => {
                1u32.encode(out);
                curr.encode(out);
                total.encode(out);
            }
            Self::ShutdownAck => 2u32.encode(out),
            Self::DebugInfo(state) => {
                3u32.encode(out);
                state.encode(out);
            }
            Self::VersionMismatch { server_version } => {
                4u32.encode(out);
                server_version.encode(out);
            }
            Self::IndexingFailed => 5u32.encode(out),
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, DecodeError> {
        match u32::decode(input)? {
            0 => Ok(Self::Status {
                statuses: Wire::decode(input)?,
                total: Wire::decode(input)?,
            }),
            1 => Ok(Self::Indexing {
                curr: Wire::decode(input)?,
                total: Wire::decode(input)?,
            }),
            2 => Ok(Self::ShutdownAck),
            3 => Ok(Self::DebugInfo(Box::new(Wire::decode(input)?))),
            4 => Ok(Self::VersionMismatch {
                server_version: Wire::decode(input)?,
            }),
            5 => Ok(Self::IndexingFailed),
            tag => Err(DecodeError::UnknownMessage(tag)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use pretty_assertions::assert_eq;

    #[test]
    fn unit_variant_sizes() {
        let cases: &[(&str, Vec<u8>)] = &[
            (
                "ServerMessage::ShutdownAck",
                ServerMessage::ShutdownAck.to_bytes(),
            ),
            (
                "ServerMessage::IndexingFailed",
                ServerMessage::IndexingFailed.to_bytes(),
            ),
            (
                "ClientMessage::Shutdown",
                ClientMessage::Shutdown.to_bytes(),
            ),
            ("ClientMessage::Debug", ClientMessage::Debug.to_bytes()),
        ];

        for (name, encoded) in cases {
            assert_eq!(
                encoded.len(),
                4,
                "Expected {name} to encode to 4 bytes, got {} bytes",
                encoded.len(),
            );
        }
    }

    /// Asserts that every fixed-size IPC message fits in the stack frame that
    /// `write_full_message_fixed` encodes into.
    #[test]
    fn fixed_messages_fit_inline_write_buffer() {
        use crate::connection::transport::MAX_FIXED_MSG_LEN;

        let fixed_messages: &[(&str, Vec<u8>)] = &[
            (
                "ClientRequest(Reindex)",
                ClientRequest::new(ClientMessage::Reindex { pid: u32::MAX }).to_bytes(),
            ),
            (
                "ClientRequest(Shutdown)",
                ClientRequest::new(ClientMessage::Shutdown).to_bytes(),
            ),
            (
                "ClientRequest(Status)",
                ClientRequest::new(ClientMessage::Status(u32::MAX)).to_bytes(),
            ),
            (
                "ClientRequest(Debug)",
                ClientRequest::new(ClientMessage::Debug).to_bytes(),
            ),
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
    fn client_request_round_trip() {
        let request = ClientRequest::new(ClientMessage::Status(42));
        let encoded = request.to_bytes();
        let decoded = ClientRequest::from_bytes(&encoded).unwrap();
        assert_eq!(request, decoded);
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
                "ClientRequest(Reindex { pid: 1 })",
                ClientRequest::new(ClientMessage::Reindex { pid: 1 }).to_bytes(),
                // version(1) | variant(0,0,0,0) | pid(1,0,0,0)
                &[1, 0, 0, 0, 0, 1, 0, 0, 0],
            ),
            (
                "ClientRequest(Shutdown)",
                ClientRequest::new(ClientMessage::Shutdown).to_bytes(),
                // version(1) | variant(1,0,0,0)
                &[1, 1, 0, 0, 0],
            ),
            (
                "ClientRequest(Status(42))",
                ClientRequest::new(ClientMessage::Status(42)).to_bytes(),
                // version(1) | variant(2,0,0,0) | pid(42,0,0,0)
                &[1, 2, 0, 0, 0, 42, 0, 0, 0],
            ),
            (
                "ClientRequest(Debug)",
                ClientRequest::new(ClientMessage::Debug).to_bytes(),
                // version(1) | variant(3,0,0,0)
                &[1, 3, 0, 0, 0],
            ),
            (
                "ServerMessage::Status(empty, total=0)",
                ServerMessage::Status {
                    statuses: vec![],
                    total: 0,
                }
                .to_bytes(),
                // variant(0,0,0,0) | vec_len(0,0,0,0,0,0,0,0) | total(0,0,0,0)
                &[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ),
            (
                "ServerMessage::Status(one entry, total=3)",
                ServerMessage::Status {
                    statuses: vec![(GitPath::from("sub"), StatusSummary::MODIFIED_CONTENT)],
                    total: 3,
                }
                .to_bytes(),
                // variant(0,0,0,0) | vec_len(1,0,0,0,0,0,0,0)
                // | path_len(3,0,0,0,0,0,0,0) | "sub" | flags(1)
                // | total(3,0,0,0)
                &[
                    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, b's', b'u', b'b',
                    1, 3, 0, 0, 0,
                ],
            ),
            (
                "ServerMessage::Indexing { curr: 5, total: 10 }",
                ServerMessage::Indexing { curr: 5, total: 10 }.to_bytes(),
                // variant(1,0,0,0) | curr(5,0,0,0) | total(10,0,0,0)
                &[1, 0, 0, 0, 5, 0, 0, 0, 10, 0, 0, 0],
            ),
            (
                "ServerMessage::ShutdownAck",
                ServerMessage::ShutdownAck.to_bytes(),
                // variant(2,0,0,0)
                &[2, 0, 0, 0],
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
                // variant(3,0,0,0)
                // | server_pid(0,0,0,0) | rayon_threads(0,0,0,0)
                // | progress_subscribers:None(0)
                // | git_watch_pending:None(0)
                // | tree_watch_pending:None(0)
                // | submodules:empty(0,0,0,0,0,0,0,0)
                // | root_path:""(0,0,0,0,0,0,0,0)
                // | socket_name:""(0,0,0,0,0,0,0,0)
                // | submodule_statuses:None(0)
                // | in_flight:None(0)
                // | last_watcher_error:None(0)
                // | tripwires:empty(0,0,0,0,0,0,0,0)
                &[
                    3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                ],
            ),
            (
                "ServerMessage::VersionMismatch { server_version: 1 }",
                ServerMessage::VersionMismatch { server_version: 1 }.to_bytes(),
                // variant(4,0,0,0) | version(0)
                &[4, 0, 0, 0, 1],
            ),
            (
                "ServerMessage::IndexingFailed",
                ServerMessage::IndexingFailed.to_bytes(),
                // variant(5,0,0,0)
                &[5, 0, 0, 0],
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
