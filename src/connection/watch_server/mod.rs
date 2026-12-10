//! The watch server: monitors filesystem events on submodule working trees,
//! maintains a cached status map, and serves status queries over IPC.

mod classify;
mod debounce;
mod debug;
mod event_loop;
mod indexing;
mod layout;
mod placement;
mod update;

// Expose trace capture to the external test harness when enabled.
#[cfg(trace_events)]
pub mod trace;
#[cfg(not(trace_events))]
mod trace;

use std::{
    collections::BTreeMap,
    io::BufReader,
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex, MutexGuard,
        atomic::{AtomicBool, Ordering},
    },
    thread::JoinHandle,
    time::Duration,
};

use rustc_hash::FxHashMap;

#[cfg(not(target_os = "windows"))]
use interprocess::local_socket::traits::ListenerExt as _;
use log::error;

#[cfg(target_os = "windows")]
use crate::connection::cleanup_socket;
use crate::{
    DOT_GITMODULES, StatusSummary,
    bitset::BitSet,
    connection::{
        IpcStream, ServerMessage, create_listener, ipc_connect, ipc_socket_path,
        watch_server::trace::wtrace, write_full_message_fixed,
    },
    git::{path::GitPath, substatus},
    watch::WatchResult,
};

use classify::EventType;
use event_loop::HandleEventsExit;
use layout::GitLayout;
use update::InFlightTracker;

use super::client_handler::handle_client_connection;
use super::progress::{ProgressSubscribers, broadcast_indexing_failed};

const IDLE_SERVER_TIMEOUT: Duration = Duration::from_secs(60);

/// The submodule status map, `None` until an indexing pass installs one.
pub(super) type StatusMap = Mutex<Option<BTreeMap<GitPath, StatusSummary>>>;

/// Message receiver type for a watcher
type WatchReceiver = crossbeam_channel::Receiver<Result<notify::Event, notify::Error>>;

/// Filesystem watcher type
pub type ServerWatcher = notify::RecommendedWatcher;

/// A shared filesystem watcher instance and the receiver its events arrive on.
/// One instance hosts many watch roots; events are routed by path.
#[derive(Debug)]
struct SharedWatch {
    receiver: WatchReceiver,
    watcher: ServerWatcher,
}

/// The shared watcher instance an event or error came from.
#[derive(Clone, Copy, Debug)]
pub(super) enum WatchSource {
    /// The git-side instance: the git directory, plus shared refs for linked
    /// worktrees.
    Git,
    /// The tree-side instance: the repository root, submodule workdirs, and
    /// tripwires.
    Tree,
}

/// The state necessary to maintain a status watch for the working tree at `root_path`
struct WatchServer {
    /// The git-side watcher instance: a recursive watch on the git directory,
    /// plus the shared refs directory when a linked worktree keeps it outside.
    /// `None` while parked.
    git_watch: Option<SharedWatch>,
    /// The tree-side watcher instance, hosting the always-on non-recursive
    /// repository-root watch (which covers `.gitmodules` and doubles as the
    /// root-level tripwire), one recursive watch root per submodule workdir,
    /// and the non-recursive ancestor tripwires. `None` while parked.
    tree_watch: Option<SharedWatch>,
    /// Root-relative submodule paths by slot index. Slot `i` corresponds to entry
    /// `i` in every index-keyed structure (`pending_rescan`, in-flight tasks, and
    /// the values of the `*_to_index` maps).
    submodules: Vec<GitPath>,
    /// Root-relative ancestor directories of every submodule, watched
    /// non-recursively on the tree watcher. A submodule's own watch root dies
    /// silently when its directory is deleted, so these surviving parent
    /// watches are what detect a submodule workdir being deleted or restored.
    /// Rebuilt alongside the tree watcher whenever submodule watch roots are
    /// (re)placed.
    tripwires: Vec<PathBuf>,
    /// Maps each submodule's **root-relative** working-directory path to its
    /// slot index, sorted so a structural event on a directory `P` can find
    /// every submodule at or under `P` via a prefix range, and an event path
    /// inside a workdir can find its slot via the greatest key at or before
    /// it. Keys are relative so these comparisons start at the distinguishing
    /// component instead of re-walking the identical repo-root prefix.
    workdir_to_index: BTreeMap<PathBuf, usize>,
    /// Submodule watcher indices needing a re-read, drained by the event loop
    /// ([`Self::handle_events`]) on its next turn.
    ///
    /// [`Self::populate_status_map`] marks each submodule whose status read
    /// failed.
    pending_rescan: BitSet,

    // Cache paths used in hot loops to avoid repeated `PathBuf` allocations.
    /// Root path to the working tree being watched
    root_path: PathBuf,
    /// Shared handle to `root_path` for rayon tasks. Duplicated as an `Arc`
    /// so that `try_spawn_submod_update` can move a cheap refcount bump into
    /// `'static` closures instead of cloning the `PathBuf` on every spawn.
    root_path_shared: Arc<Path>,
    /// `<git_dir>/index`
    root_index_path: PathBuf,
    /// `<git_dir>/HEAD`
    root_head_path: PathBuf,
    /// `<root_path>/.gitmodules` (a tracked file in the working tree)
    root_gitmodules_path: PathBuf,
    /// `<root_path>/.gitmodules.lock`, the staging file git renames over
    /// `.gitmodules`
    root_gitmodules_lock_path: PathBuf,
    /// `<git_dir>`, the per-worktree git directory and recursive watch target
    root_git_path: PathBuf,
    /// `<git_dir>/modules`, containing this working tree's submodule gitdirs
    root_modules_path: PathBuf,
    /// `<git_dir>/index.lock`
    root_lock_path: PathBuf,
    /// `<git_dir>/HEAD.lock`
    root_head_lock_path: PathBuf,
    /// `<common_dir>/refs/heads`, containing branch refs shared by linked worktrees
    root_refs_heads_path: PathBuf,
    /// `<git_dir>/reftable`, a reftable repository's ref stack for this working tree
    root_reftable_path: PathBuf,
    /// `<common_dir>/reftable`, the reftable stack holding branches shared by linked
    /// worktrees
    root_common_reftable_path: PathBuf,

    /// Receiver for control messages from the listener thread
    control_rx: crossbeam_channel::Receiver<ControlMessage>,
    /// Maps root-relative submodule paths to cached statuses.
    submod_statuses: Arc<StatusMap>,
    /// Client PIDs that should receive progress updates during indexing, each
    /// holding the update it has not read yet.
    progress_subscribers: Arc<ProgressSubscribers>,
    /// The last watcher error that triggered a reindex, if any.
    last_watcher_error: Option<String>,
    /// Maps a submodule's `.git/modules/<name>` path to its watcher index.
    /// Used by `submod_for_event` to avoid a linear scan over all watchers.
    modules_path_to_index: FxHashMap<PathBuf, usize>,
}

/// Control messages sent from the listener thread to the main event loop
pub(super) enum ControlMessage {
    Reindex,
    Shutdown { conn: BufReader<IpcStream> },
    Debug { conn: BufReader<IpcStream> },
}

impl WatchServer {
    /// Builds a server for the working tree at `root_path` with its already
    /// resolved [`GitLayout`].
    pub fn new(
        root_path: &Path,
        layout: &GitLayout,
        control_rx: crossbeam_channel::Receiver<ControlMessage>,
    ) -> Self {
        let root_git_path = layout.git_dir().to_path_buf();
        let root_index_path = layout.index();
        let root_head_path = layout.head();
        let root_gitmodules_path = root_path.join(DOT_GITMODULES);
        let root_gitmodules_lock_path = root_path.join(".gitmodules.lock");
        let root_modules_path = layout.modules();
        let root_lock_path = layout.index_lock();
        let root_head_lock_path = layout.head_lock();
        let root_refs_heads_path = layout.refs_heads();
        let root_reftable_path = layout.reftable();
        let root_common_reftable_path = layout.common_reftable();

        Self {
            git_watch: None,
            tree_watch: None,
            submodules: Vec::new(),
            tripwires: Vec::new(),
            workdir_to_index: BTreeMap::new(),
            pending_rescan: BitSet::with_capacity(0),
            root_path: root_path.to_path_buf(),
            root_path_shared: Arc::from(root_path),
            root_index_path,
            root_head_path,
            root_gitmodules_path,
            root_gitmodules_lock_path,
            root_git_path,
            root_modules_path,
            root_lock_path,
            root_head_lock_path,
            root_refs_heads_path,
            root_reftable_path,
            root_common_reftable_path,
            control_rx,
            submod_statuses: Arc::new(Mutex::new(None)),
            progress_subscribers: Arc::new(Mutex::new(FxHashMap::default())),
            last_watcher_error: None,
            modules_path_to_index: FxHashMap::default(),
        }
    }

    /// Spawns the listener thread that accepts incoming client connections.
    ///
    /// Returns a shutdown flag and the thread's `JoinHandle`. To stop the listener,
    /// [`Self::watch`] sets the flag and connects once to the socket. The flag is
    /// checked after each `accept`, so the thread sees the flag and returns, ready
    /// to be joined.
    ///
    /// # Errors
    ///
    /// Returns `Err` if the listener or its thread cannot be created.
    fn spawn_listener(
        &self,
        control_tx: crossbeam_channel::Sender<ControlMessage>,
    ) -> WatchResult<(Arc<AtomicBool>, JoinHandle<()>)> {
        let listener = create_listener(&self.root_path)?;
        let statuses = Arc::clone(&self.submod_statuses);
        let subscribers = Arc::clone(&self.progress_subscribers);
        let shutdown = Arc::new(AtomicBool::new(false));
        let listener_shutdown = Arc::clone(&shutdown);

        let handle = std::thread::Builder::new()
            .name("subspy_listener".to_string())
            .spawn(move || {
                for conn in listener.incoming().filter_map(|c| match c {
                    Ok(c) => Some(c),
                    Err(e) => {
                        error!("Incoming connection failed: {e}");
                        None
                    }
                }) {
                    // When set, this is the shutdown self-connection from `WatchServer::watch`.
                    if listener_shutdown.load(Ordering::Acquire) {
                        break;
                    }
                    let control_tx = control_tx.clone();
                    let statuses = Arc::clone(&statuses);
                    let subscribers = Arc::clone(&subscribers);
                    // Client handlers must NOT run on rayon's global thread pool. The
                    // main thread enters rayon's work-stealing loop during
                    // `par_iter().collect()` in `populate_status_map` while holding
                    // the status map lock. If the main thread picks up a spawned
                    // handler that spins waiting for that same lock, we deadlock.
                    std::thread::spawn(move || {
                        handle_client_connection(conn, control_tx, statuses, subscribers);
                    });
                }
            })?;

        Ok((shutdown, handle))
    }

    /// Tries to send a shutdown acknowledgment to the client over the IPC connection.
    /// Failures are logged but not propagated.
    fn signal_shutdown(mut conn: BufReader<IpcStream>) {
        if let Err(e) = write_full_message_fixed(&mut conn, &ServerMessage::ShutdownAck) {
            error!("Failed to send shutdown ack: {e}");
        }
    }

    /// The submodule paths currently recorded as index gitlinks.
    ///
    /// Git publishes the index by atomic rename, so failures are rare, but Windows
    /// can surface sharing violations for several milliseconds around a publication.
    ///
    /// # Errors
    ///
    /// Returns `git2::Error` when the read still fails at the end of the
    /// budget.
    fn read_gitlink_paths(&self) -> Result<Vec<GitPath>, git2::Error> {
        const YIELD_RETRIES: usize = 16;
        const SLEEP_RETRIES: usize = 50;
        const SLEEP_STEP: Duration = Duration::from_millis(1);

        // fast path for short, transient errors
        let mut last_err = None;
        for _ in 0..YIELD_RETRIES {
            match git2::Repository::open(&self.root_path)
                .and_then(|repo| substatus::gitlink_paths(&repo))
            {
                Ok(paths) => return Ok(paths),
                Err(e) => last_err = Some(e),
            }
            std::thread::yield_now();
        }

        // longer tail backoff for the windows fs
        for _ in 0..SLEEP_RETRIES {
            match git2::Repository::open(&self.root_path)
                .and_then(|repo| substatus::gitlink_paths(&repo))
            {
                Ok(paths) => return Ok(paths),
                Err(e) => last_err = Some(e),
            }
            std::thread::sleep(SLEEP_STEP);
        }
        let e = last_err.unwrap();
        wtrace!(|s| GitlinkReadFailed {
            error: s.intern_str(&e.to_string())
        });
        Err(e)
    }

    /// The main watch loop for the server. Will loop until a client shutdown request is received
    /// or an error is encountered.
    ///
    /// `status_guard` is a pre-acquired lock on the status map, ensuring clients
    /// block until initial indexing completes.
    fn watch(
        &mut self,
        display_progress: bool,
        status_guard: MutexGuard<'_, Option<BTreeMap<GitPath, StatusSummary>>>,
    ) -> WatchResult<()> {
        const READ_RETRY_LIMIT: u32 = 16;

        // Place the two shared watcher instances. The git watch lives for the
        // entirety of the server's hot execution unless a watcher error requires
        // replacement. The tree watch is rebuilt by every reindex that re-places
        // submodule watch roots.
        self.place_git_watch()?;
        self.place_tree_watch()?;
        let submodule_paths = self.read_gitlink_paths()?;

        self.populate_status_map(submodule_paths, display_progress, status_guard)?;
        let mut exit_reason = self.handle_events(false)?;

        // Subsequent reindex iterations
        let mut failed_reads: u32 = 0;
        let status_lock = Arc::clone(&self.submod_statuses);
        loop {
            let read = match exit_reason {
                HandleEventsExit::Park => {
                    let idle_watch = self.place_idle_watch()?;

                    // The hot watchers are still armed here. If either has queued
                    // activity, keep them instead of parking across that change.
                    let hot_activity = [&self.git_watch, &self.tree_watch]
                        .into_iter()
                        .flatten()
                        .any(|watch| watch.receiver.try_iter().next().is_some());

                    if hot_activity {
                        // The timeout raced with filesystem activity. Keep the
                        // git watch and arm the new tree watch before reading.
                        self.place_tree_watch()?;
                        self.read_gitlink_paths()
                    } else {
                        self.tear_down_hot_watchers();
                        self.submodules.clear();
                        self.tripwires.clear();
                        self.pending_rescan.clear_and_resize(0);
                        self.workdir_to_index.clear();
                        self.modules_path_to_index.clear();
                        // Indexing spreads allocations across glibc's per-thread
                        // arenas, and `free` returns blocks to the arena rather
                        // than to the OS. Dropping the watchers doesn't release
                        // that, so without this a parked server measures larger
                        // than a hot one.
                        // SAFETY: `malloc_trim` takes glibc's arena locks itself
                        // and is safe to call from any thread.
                        #[cfg(all(target_os = "linux", target_env = "gnu"))]
                        unsafe {
                            libc::malloc_trim(0);
                        }
                        // The Windows heap decides on its own whether to decommit
                        // freed blocks, and after a pass it often keeps them
                        // committed, so without this a parked server can measure
                        // as large as a hot one.
                        #[cfg(target_os = "windows")]
                        decommit_free_heap_memory();
                        exit_reason = self.handle_parked(&idle_watch)?;
                        continue;
                    }
                }
                HandleEventsExit::Wake => {
                    // A parked server holds no watches. Rebuild both instances
                    // before reading so later topology changes are queued.
                    self.place_git_watch()?;
                    self.place_tree_watch()?;
                    self.read_gitlink_paths()
                }
                HandleEventsExit::IdleWatcherError => {
                    let idle_watch = self.place_idle_watch()?;
                    exit_reason = self.handle_parked(&idle_watch)?;
                    continue;
                }
                HandleEventsExit::ReindexEvent => {
                    self.place_tree_watch()?;
                    self.read_gitlink_paths()
                }
                HandleEventsExit::Shutdown { .. } => break,
                HandleEventsExit::ReindexRequest => {
                    self.place_git_watch()?;
                    self.place_tree_watch()?;
                    self.read_gitlink_paths()
                }
                HandleEventsExit::WatcherError { source } => {
                    // Watches may have died with the failing instance, and the
                    // submodule set may have changed while coverage was degraded,
                    // so rebuild and reindex. A tree-side failure keeps the
                    // healthy git watch.
                    if matches!(source, WatchSource::Git) {
                        self.place_git_watch()?;
                    }
                    self.place_tree_watch()?;
                    self.read_gitlink_paths()
                }
            };

            let submodule_paths = match read {
                Ok(paths) => {
                    failed_reads = 0;
                    paths
                }
                Err(e) => {
                    failed_reads += 1;
                    let retry_scheduled = failed_reads < READ_RETRY_LIMIT;
                    error!(
                        "Failed to read index gitlinks (attempt {failed_reads}), keeping the last indexed state: {e}"
                    );
                    if !retry_scheduled {
                        error!(
                            "Scheduled reindex retries exhausted, statuses refresh on the next git operation"
                        );
                    }
                    // A reindex request waits for this pass to finish, which it
                    // never will.
                    broadcast_indexing_failed(&self.progress_subscribers);
                    exit_reason = self.handle_events(retry_scheduled)?;
                    continue;
                }
            };

            self.populate_status_map(
                submodule_paths,
                false,
                status_lock.lock().expect("Mutex poisoned"),
            )?;

            exit_reason = self.handle_events(false)?;
        }

        if let HandleEventsExit::Shutdown { conn } = exit_reason {
            Self::signal_shutdown(conn);
        }

        Ok(())
    }
}

/// Decommits the free memory of the process heap, which Rust's allocator and the
/// C runtime's `malloc` both use.
#[cfg(target_os = "windows")]
fn decommit_free_heap_memory() {
    use windows_sys::Win32::System::{
        Memory::{GetProcessHeap, HeapLock, HeapOptimizeResources, HeapSetInformation, HeapUnlock},
        SystemServices::{
            HEAP_OPTIMIZE_RESOURCES_CURRENT_VERSION, HEAP_OPTIMIZE_RESOURCES_INFORMATION,
        },
    };

    let info = HEAP_OPTIMIZE_RESOURCES_INFORMATION {
        Version: HEAP_OPTIMIZE_RESOURCES_CURRENT_VERSION,
        Flags: 0,
    };
    // SAFETY: `GetProcessHeap` has no memory-safety preconditions.
    let heap = unsafe { GetProcessHeap() };
    // HeapOptimizeResources does nothing when another thread holds the heap lock.
    // Holding the lock here makes other threads wait instead.
    // SAFETY: `heap` is the process heap.
    assert!(
        unsafe { HeapLock(heap) } != 0,
        "HeapLock failed: {}",
        std::io::Error::last_os_error()
    );
    // SAFETY: `info` is initialized as the docs require and outlives the call.
    let ok = unsafe {
        HeapSetInformation(
            heap,
            HeapOptimizeResources,
            (&raw const info).cast(),
            size_of::<HEAP_OPTIMIZE_RESOURCES_INFORMATION>(),
        )
    };
    let error = std::io::Error::last_os_error();
    // SAFETY: this thread locked `heap` above.
    assert!(
        unsafe { HeapUnlock(heap) } != 0,
        "HeapUnlock failed: {}",
        std::io::Error::last_os_error()
    );
    assert!(ok != 0, "HeapOptimizeResources failed: {error}");
}

/// Runs the watch server for the working tree at `root_dir`.
///
/// `root_dir` must be canonicalized.
///
/// # Errors
///
/// Returns `Err` if resolving or reading the repository, setting up IPC or filesystem
/// watchers, receiving watcher events, or spawning the listener thread fails.
///
/// # Panics
///
/// Panics if the submodule status map mutex is poisoned.
#[expect(clippy::significant_drop_tightening)]
pub fn watch(root_dir: &Path, display_progress: bool) -> WatchResult<()> {
    let (control_tx, control_rx) = crossbeam_channel::unbounded();
    // Resolve the git-dir layout once up front. Linked worktree keeps their
    // index, HEAD, and modules in `.git/worktrees/<name>/`.
    let layout = GitLayout::resolve(root_dir)?;
    let mut server = WatchServer::new(root_dir, &layout, control_rx);

    // Lock the status map before accepting connections so clients wait (with
    // progress updates) until initial indexing completes.
    let status_lock = Arc::clone(&server.submod_statuses);
    let status_guard = status_lock.lock().expect("Mutex poisoned");

    let (listener_shutdown, listener_handle) = server.spawn_listener(control_tx)?;
    let result = server.watch(display_progress, status_guard);

    // Stop the listener thread: set the flag, then connect once to wake its
    // parked `accept` so it observes the flag and returns, and join it.
    listener_shutdown.store(true, Ordering::Release);
    match ipc_connect(&ipc_socket_path(root_dir)) {
        Ok(_) => {
            let _ = listener_handle.join();
            // Unix listeners remove their socket file, if any, when dropped.
            #[cfg(target_os = "windows")]
            cleanup_socket(root_dir);
        }
        // The listener may still be parked in `accept`, where joining would
        // hang. Leave the socket file alone too.
        Err(e) => error!("Failed to wake listener thread for shutdown: {e}"),
    }

    result
}
