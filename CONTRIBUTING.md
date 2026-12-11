# Contributing to SubSpy

This document covers the project's architecture, conventions, and testing approach.
For what SubSpy does and how to use it, see the [README](README.md).

## Architecture

SubSpy is a client/server system. A background **watch server** (daemon) monitors a git
repository's filesystem and caches submodule status. CLI commands connect to the server
over IPC to retrieve or manipulate that cache.

```
  CLI (subspy status, prompt, list, ...)
      |
      | IPC (Unix domain socket / AF_UNIX on Windows)
      |
  Watch Server (background process)
      |
      +-- two shared notify watchers (git dir | working tree), routed by path
      +-- git2/libgit2 (index/HEAD gitlinks + sub-repository state)
      +-- BTreeMap<String, StatusSummary> (cached state)
```

### Lifecycle

1. `subspy status` (or `prompt`) connects to the server. If none is running, it spawns
   one via `spawn_daemon` and retries.
2. The server places two shared watcher instances. The **git watch** covers the git
   directory recursively (plus shared refs for linked worktrees). The **tree watch**
   hosts a non-recursive watch on the repository root (delivering `.gitmodules`
   changes and doubling as the root tripwire), one recursive watch root per submodule
   workdir, and non-recursive tripwires on submodule ancestor directories. An initial
   indexing pass reads the root index's gitlinks to establish the submodule slots,
   then computes each status from the superproject index and HEAD plus the sub-repository
   state. Events are routed to submodules by path, not by watcher identity.
3. On filesystem events, the server re-computes status for affected submodules (debounced,
   with cancellation of in-flight tasks via `AtomicBool`).
4. Client requests are handled on the server's main thread. Status responses are
   serialized from the cached `BTreeMap`.
5. `subspy stop` sends a shutdown message; the server cleans up watchers and the socket file.

## Module Map

### Core (`src/`)

| File | Purpose |
|---|---|
| `main.rs` | Thin process entry point: dispatches to `entry::subspy_entry` |
| `entry.rs` | Shared CLI run loop, logging setup, error display; consumed by `main.rs`, and by the `subspy-git` shim and `subspy-mcp` server when they forward `--subspy-internal` to subspy's CLI |
| `cli.rs` | Clap argument structs, subcommand definitions, `RunError`, `ProjectPath` + `get_project_path` |
| `lib.rs` | `StatusSummary` bitflags, progress bar, module declarations |
| `paint.rs` | ANSI styling primitives (`Paint<T>` zero-alloc Display wrapper, `paint_into` streaming form, `NO_COLOR` handling) |
| `proc.rs` | Cross-platform `Command` flag helpers (`configure_detached_daemon`, `configure_hidden_console`); no-ops on non-Windows |
| `bitset.rs` | Inline bitset for dense integer sets (watcher indices) |
| `git/` | Lightweight Git helpers, `.gitmodules` parsing, and global libgit2 configuration |
| `git/path.rs` | `GitPath`, a root-relative path as git records it: bytes, converted to a filesystem path only where one is opened |
| `git/substatus.rs` | Manual submodule status engine and index-gitlink enumeration. Avoids libgit2's `.gitmodules`-dependent submodule API |
| `watch.rs` | `spawn_daemon`, `build_daemon_command` |
| `status/` | Status output (see below) |
| `prompt.rs` | Shell prompt integration -- fast, silent on all errors (experimental; exposed primitives may change) |
| `list.rs` | `subspy list` -- submodule metadata with format templates |
| `template.rs` | Template parsing, validation, placeholder expansion |
| `shutdown.rs` | `subspy stop` command |
| `reindex.rs` | `subspy reindex` command |
| `debug.rs` | `subspy debug` -- dumps server internal state |

### Status (`src/status/`)

The `status` subcommand has four output modes (long, short, porcelain v1, porcelain v2),
each with its own renderer. Long stands alone; short + porcelain v1 share an
`XY PATH` line writer; porcelain v2 has its own `1`/`2`/`u`/`?`/`!` format.

| File | Purpose |
|---|---|
| `mod.rs` | Status entry points for the CLI, shim, and MCP server; `StatusFlags` (explicit flags resolved against config), status scopes/outcomes and warnings, output options, status assembly, cwd resolution |
| `display.rs` | Long-format output (`display_status`), section formatting, submodule predicates |
| `header.rs` | Branch / upstream / operation-state header (`HeaderState`, `HeaderBody`, `print_header`, `print_unmerged_paths`) |
| `short.rs` | `git status -s` / `--short` (`display_short`): thin wrapper around `xy_line` with `Standard` quoting + `SHORT_PALETTE` colors |
| `porcelain_v1.rs` | `git status --porcelain[=1]`: thin wrapper around `xy_line` with `QuoteSpace` quoting and no palette |
| `porcelain_v2.rs` | `git status --porcelain=2` output: `1`/`2`/`u`/`?`/`!` lines, `Standard` quoting |
| `xy_line.rs` | Shared `XY PATH` writer used by short + porcelain v1; `LineStyle`, `Palette`, `SubmoduleFormat`, branch-header logic |
| `interleave.rs` | Path-ordered merging of tracked-file and submodule rows within status sections |
| `relativize.rs` | `Relativizer`: streams repo-root-relative paths as cwd-relative, applies C-style quoting via `QuoteMode` |
| `quote.rs` | Path quoting primitives (`needs_quoting`, `write_escaped`, `QuoteMode::{Standard, QuoteSpace}`) consumed by `Relativizer::write_quoted` |
| `conflict.rs` | Shared conflict-index parsing for XY-line and porcelain v2 entries |
| `tracked.rs` | Rename reconciliation: `normalized_tracked_rows` builds the shared `TrackedRow` stream (exact + inexact rename pairing in git's order) that all four renderers consume |
| `rename_score.rs` | Clean-room git rename-similarity scoring (`Signature`, `Similarity`, `score_sigs`, inverted-index `overlapping_pairs`) |
| `config.rs` | `ConfigDefaults`: the git config keys that supply output defaults when no flag sets them (applied by `StatusFlags::resolve` in `mod.rs`), plus detection of settings subspy cannot honor |
| `effective_status/` | Where libgit2's `Status` disagrees with git's, one divergence per file (case collisions, skip-worktree, intent-to-add) behind a single `effective_status` entry point |
| `case.rs` | Shared `core.ignorecase` comparison policy, resolved once per request and handed to every consumer |
| `pathspec.rs` | Cwd-subtree status filtering plus detection of collapsed untracked scans that must fall back to Git |
| `submodule.rs` | `compute_local_statuses`, `deleted_submodule_paths`, `apply_ignore_submodules` |
| `source.rs` | `StatusSource`: whether submodule statuses come from the watch server or are computed locally, plus a one-call read for `list` and `prompt` |
| `tests/` | Output-format verification tests (see [Snapshot tests](#snapshot-tests)). Submodules: `long.rs` + `short.rs` (snapshot-based), `porcelain.rs` (live `git status` oracle), `config.rs` (config resolution), `fixtures.rs` (shared `setup_*` helpers) |
| `snapshots/{long,short}/*.snapshot` | Committed snapshot fixtures for the long- and short-format tests |

### Connection (`src/connection/`)

| File | Purpose |
|---|---|
| `mod.rs` | Spine: `IpcError`, `IPC_VERSION`, `VersionMismatchError`, the `try_lock` helpers, and grouped re-exports of `protocol` / `wire` / `transport` so callers keep stable `connection::X` paths |
| `protocol.rs` | IPC message types (`ClientMessage`, `ServerMessage`, `DebugState`), their `Wire` impls and decode errors (`RequestError`, `ResponseError`), and the wire-format stability tests |
| `wire.rs` | The wire format: the `Wire` trait, its `Sink` destinations, the `Malformed` error, and the encodings of plain values (integers, strings, `GitPath`, `StatusSummary`, `Option`, `Vec`, pairs) |
| `transport.rs` | Platform-specific sockets (`IpcStream` / `IpcListener`, connect/listen/cleanup) and length-prefixed framing (`read_full_message`, `write_full_message_fixed`, `encode_and_write`) |
| `discovery.rs` | Enumerates watch-server sockets for `subspy stop --all` (`/proc/net/unix` on Linux, temp-dir scan elsewhere) |
| `progress.rs` | Progress-update vocabulary shared by the server and client handler (`ProgressUpdate`, `ProgressMap`, `ProgressSubscribers`, `broadcast_progress`) |
| `client.rs` | Client-side IPC (connect, send request, receive response) |
| `client_handler.rs` | Server-side IPC message dispatch and progress delivery to subscribed clients |
| `watch_server/` | The watch server (filesystem watching, status computation); see below |

### Watch server (`src/connection/watch_server/`)

| File | Purpose |
|---|---|
| `mod.rs` | The `WatchServer` struct, shared vocabulary (consts, type aliases, `ControlMessage`, `StatusMap`, `SharedWatch`, `SubmoduleSlot`), the `watch()` entry, and the run-loop spine |
| `classify.rs` | Event classification and path routing: `classify_git_event`, `classify_tree_path`, the `EventType`/`TreeAction` enums, and the path predicates |
| `placement.rs` | Watcher and tripwire setup (`place_git_watch`, `place_tree_watch`, `watch_submodule`, `place_tripwires`) |
| `indexing.rs` | Full status-map population (`populate_status_map`) and submodule gitdir resolution (`get_modules_path`) |
| `update.rs` | The in-flight rayon update engine (`try_spawn_submod_update`, `InFlightTask`/`InFlightTracker`) |
| `event_loop.rs` | The `crossbeam` select loop, dispatch, tripwire handling, and reindex-deferral wiring |
| `debounce.rs` | Debounced reindex deadlines (`ReindexDebounce`, `DebounceKind`, `earliest_deadline`) shared by the `.gitmodules` and structural-tripwire reindex paths |
| `debug.rs` | The debug-state dump (`gather_debug_state`, `handle_debug_request`) |
| `trace.rs` | Opt-in (`--cfg trace_events`) structured event tracing: the `wtrace!` macro, `TraceEvent`, the per-thread interning sink, and the per-test capture/dump API |

### Testing

| Path | Purpose |
|---|---|
| `testutil/` | Shared test harness crate (`HarnessBuilder`, `TestHarness`, git helpers) |
| `tests/common/mod.rs` | Re-exports testutil, defines the `formats` template (runs each test once per ref format) and `repeat` (once per ref format, 10x each) |
| `src/test_support.rs` | The `formats` template for unit tests |
| `tests/*.rs` | Integration tests organized by git operation (basic, rebase, merge, etc.) |
| `xtask/` | Maintenance tasks: `rename-score-corpus` generates the clean-room Git rename-score observation corpus |

## IPC Protocol

Messages are length-prefixed. Payloads use little-endian integers, `u32` lengths, and a
0 or 1 byte before an `Option`'s value (`src/connection/wire.rs`). Message enums write a
`u8` variant tag before their fields (`src/connection/protocol.rs`).

```
[4-byte LE length][payload]
```

Every request starts with the client's `IPC_VERSION`. The server reads it before the rest
of the request and answers a mismatch with `ServerMessage::VersionMismatch`, keeping the
server alive for other clients. That leading byte and `VersionMismatch`'s encoding
(`[0][server version]`) never change, so any two versions can tell that they mismatch.

A reindex request receives `Indexing` progress until `curr == total`, or
`IndexingFailed` when the pass fails. The count has a step for every status read,
every submodule watch, and the final install, so it reaches `total` only once the
pass is installed. After a failed index read the server keeps serving its last
indexed state, and after any other failure it exits. A status request receives
`IndexingFailed` when there is no indexed state, because the
server's initial pass failed.

Small fixed-size messages (status requests, shutdown ack, etc.) use stack buffers and
`write_full_message_fixed` for single-syscall writes. Large variable-size messages
(status responses, debug dumps) use `encode_and_write`, which prepends the length prefix
into a `Vec` and writes in a single `write_all`.

**Wire format stability**: The `wire_format_stability` test encodes every message variant
and asserts the exact byte sequence. If you change any IPC type, this test will fail --
bump `IPC_VERSION` and update the expected bytes.

## Design Decisions

**`StatusSummary` bitflags over structured types.** Submodule status is a compact `u8`
bitmask (`MODIFIED_CONTENT`, `UNTRACKED_CONTENT`, `NEW_COMMITS`, `STAGED`, `STAGED_NEW`,
`DELETED_WORKDIR`, `UNREADABLE`). This keeps IPC payloads small and comparisons cheap.
`UNREADABLE` is the one pseudo-status: it means the server could not read that submodule.
The long format lists these submodules in a section of their own. Short and porcelain
output have no way to mark one, so `subspy status` refuses those formats while any
submodule is unreadable, and the shim forwards the request to git.

**Rename detection runs in SubSpy, not libgit2.** `build_status_options` leaves
libgit2's rename detection off; `status/tracked.rs` reconciles renames from the raw
add/delete set instead. libgit2's detection is both slower (it has no separate
exact-rename pass, so even a pure `git mv` goes through an O(targets x sources)
similarity loop) and divergent from git: it ignores git's global `diff.renameLimit`
skip and breaks ties differently. We mirror git's pipeline:

- Exact (same-blob) renames first, with no rename limit. git takes the
  destinations in path order and gives each the best source still free,
  preferring one that shares its basename and settling for the first otherwise,
  so a destination it reaches first keeps the source it took even when a later
  destination would have scored higher on it. A non-regular side (symlink,
  gitlink) pairs only with an identical mode, which is why a symlink never
  pairs with a regular blob holding the same bytes.
- Then inexact (similarity) renames, only if the post-exact matrix fits under
  `diff.renameLimit`. Over the limit, edited renames collapse to add+delete (git
  skips inexact detection wholesale there but still finds exact renames).
  Candidates are ordered as git's `diffcore-rename` does (`assign_renames`): higher
  similarity, then matching basename (git's name-score tie-break), then lowest
  source path, then lowest destination path. git scores regular files only, so
  a symlink reaches this pass with no signature and never pairs here.

**The similarity score is clean-room.** `status/rename_score.rs` reproduces git's
score - `floor(copied_bytes * 100 / max(len))`, with "copied" counted over content
spans (newline-terminated records, long records split every 64 bytes) - inferred
purely from black-box `git diff --raw -M` observations (`cargo xtask
rename-score-corpus`), never from git's or libgit2's GPLv2 source. `Similarity` keeps
the exact `copied/max` ratio rather than the rounded percent, so candidates order the
way git's finer internal score does (two pairs that both display `R83` still order
against each other); the percent is display-only. git quantizes that finer score to
1/60000, so pairs closer together than that tie for git and order here. Bisecting the
threshold `git diff -M<n>%` accepts measures the quantum without reading git's source:
every cutoff lands on a multiple of 1/60000. Matching it changed nothing across 1600
adversarial near-tie trials, so the ratio is kept exact.

**Inexact pairing uses an inverted index.** git walks the full deletions x additions
matrix; `rename_score::overlapping_pairs` indexes the additions by span and only
scores pairs that actually share content (most pairs share none). On 1000 inexact
renames this is ~8ms versus git's ~51ms.

**Equal-similarity ties can differ from git (accepted).** When several *inexact*
candidates score identically (several near-duplicate files edited from a common
trunk), git's pick is driven by its internal `rename_src` array order through an
unstable `qsort`: undocumented, dependent on unrelated diff entries, and not portable
across git's platforms. SubSpy uses a deterministic basename-then-path tie-break, so
it can differ from a given git build on these adversarial cases (~6% of a
near-duplicate ambiguity fuzz, 104 of 1600 trials). Both pairings are valid renames;
matching git here would mean reimplementing glibc's `qsort`, so we don't. Ties in the
exact pass are not affected: git resolves those by destination order, which
`pair_exact_renames` reproduces exactly.

**Unstaged (index->workdir) rename detection stays off.** git never pairs a tracked
deletion with an untracked file - a plain `mv` shows `D old` + `?? new`, not a rename.
libgit2's `renames_index_to_workdir` would pair them and emit a worktree rename whose
old path lands in a record with no valid `XY ` prefix, which consumers can't parse.

**Submodule status comes from git primitives instead of libgit2's submodule API.**
`git::substatus` reads the superproject index and `HEAD` gitlinks plus the
sub-repository's `HEAD` and status walk. It deliberately avoids
`Repository::submodule_status`, which resolves `.gitmodules` configuration on
every call and therefore fails when that file is conflicted or unparsable.

**Index gitlinks define watch-server topology.** The server's submodule slots
come from the unique mode-`160000` paths in the root index, including unmerged
index stages. A gitlink without a corresponding `.gitmodules` entry still receives
a status slot and watcher coverage.

**Submodule paths are bytes.** Git records paths as bytes, so `git::path::GitPath`
carries a submodule's path unchanged from the index through the server, the IPC
status message, and every renderer, which quote it the way git does. It becomes a
filesystem path only where a file is opened or watched: verbatim on Unix, and as
UTF-8 elsewhere, where a path that is not UTF-8 cannot exist and its submodule
reports `UNREADABLE`.

**Every reindex replaces the watcher slots.** Each pass re-reads the index
gitlinks, clears the previous submodule watches and routing maps, and rebuilds
them in index order. `.gitmodules` changes still schedule reconciliation, while
the root-git-operation path also compares the current gitlink set with the live
slots so index-only topology changes converge without a `.gitmodules` event.

**Two shared watcher instances, routed by path.** The server once created one
`notify::RecommendedWatcher` per submodule (plus tripwires and the root watchers). Each
instance costs an OS thread and, on Linux, an inotify instance plus two more file
descriptors, so a repository like boost (172 submodules) consumed ~178 inotify
instances and ~197 threads against a kernel *default* cap of 128 instances per user.
Instead, two instances host every watch root: the **git watch** (git dir, plus common
refs for worktrees) and the **tree watch** (repo root non-recursive, submodule
workdirs recursive, ancestor tripwires non-recursive). Watch-descriptor consumption is
unchanged, but instances, threads, and fds are O(1). Events carry full paths, so
routing looks the path up instead of keying on which channel fired: gitdir events via
`modules_path_to_index`, workdir events via a longest-prefix probe of
`workdir_to_index`, structural events via a prefix range over the same map. The git
dir stays on its own instance because it is the noisiest event source: each instance
has its own kernel event queue (`fs.inotify.max_queued_events`), so a workdir event
storm cannot overflow git-op events, and vice versa. An overflow (`Flag::Rescan`,
which notify reports as an `EventKind::Other` event) arms the structural debounce so a
replacing reindex reconciles from disk after the burst settles. One consequence of
shared instances: inotify pairs the two halves of a rename by cookie within an
instance, so a `mv` between two submodules arrives as a single event whose paths span
both. Every path of an event routes independently for this reason.

**Sequential watcher creation.** Creating `notify::RecommendedWatcher` instances
concurrently on rayon threads causes them to silently miss filesystem events. All
instance creation happens on the server thread. Registering watch roots on an
existing instance takes `&mut`, so placement is sequential by construction.

**`.gitmodules` is watched through its parent directory.** git rewrites `.gitmodules`
by writing `.gitmodules.lock` and renaming it over the file. An inotify watch on the
file itself is bound to the inode, which the rename replaces: the watch dies after the
first rewrite and later edits go unseen. The tree watch's non-recursive root watch
reports events for direct children by name, so it survives any number of rewrites (and
also covers a repository whose `.gitmodules` does not exist yet). The lock file's
rename routes as a `.gitmodules` change too, because the watcher may deliver only the
source half of the rename. The event schedules reconciliation; the reindex derives
the actual slot set from index gitlinks rather than from the file's parsed entries.

**`FxHashMap`/`FxHashSet` for internal maps.** We use rustc-hash for non-cryptographic
hashing where key distribution is predictable (submodule paths, watcher indices).
`BTreeMap` is used for the status map to ensure ordered output.

**`thread_local::ThreadLocal` for git2 `Repository`.** `git2::Repository` is `!Sync`,
so we cache one per rayon thread for parallel submodule status computation.

**`deleted_submodule_paths` is separate from `StatusSummary`.** When a submodule
is staged for deletion (`git rm <submodule>`), its gitlink is removed from the index
but remains in the `HEAD` tree. The watch server intentionally tracks the index-gitlink
set, so that path no longer has a server slot. Instead, `deleted_submodule_paths`
compares `HEAD` gitlinks with the index at display time and emits staged deletions
client-side. This avoids caching stale deletion state or adding extra work to the
root-git-operation path.

**`--no-server` fallback.** The `status`, `prompt`, and `list` commands support
a `--no-server` flag that computes submodule status locally instead of connecting
to the watch server. The direct path enumerates the same index gitlinks as the
server and computes each path through the same manual `git::substatus` engine
rather than `Repository::submodule_status`. It is slower than the cached server
path but useful when no server is desired (e.g. CI or one-off checks).

**No nested submodule support.** SubSpy must be run from the top-level repository.
Submodules that contain submodules of their own are not recursed into.

**`stop --all` handles servers that do not acknowledge shutdown.** A server from
another release may reject the request or fail to respond. SubSpy reads the peer
PID from the connected socket and attempts to terminate that process. On platforms
with filesystem sockets, it also removes stale sockets and sockets left after
termination. `stop` uses the same fallback for the selected repository. The
version-mismatch error suggests `stop` because a daemon spawned by the shim may
run under the shim's name.

## Testing

SubSpy's correctness depends on the watch server tracking every filesystem and git state
change across arbitrarily many submodules. The testing strategy uses four layers:

### Unit tests

These cover pure logic that doesn't require a running server: `StatusSummary` flag predicates,
template parsing and expansion, `.gitmodules` parsing, display formatting, `HeaderState`
detection, IPC wire format stability, and IPC message round-trips.

### Snapshot tests (`src/status/tests/`)

Each renderer (long, porcelain v1, porcelain v2, short) has its own submodule under
`src/status/tests/`, sharing fixture setups via `fixtures.rs`.

**Porcelain v1 / v2** (`porcelain.rs`): each case sets up a fixture repo, runs real
`git status --porcelain=v1` (or v2, with/without `-z`/`--branch`), and asserts byte-equality
against subspy's in-process output. Porcelain is a documented stable interface, so live
comparison against whatever `git` is on `PATH` is safe - and if git ever drifts, the
suite tells us immediately rather than silently masking it with a stale snapshot.

**Long and short formats** (`long.rs`, `short.rs`): the default `git status` output (and
its `-s` variant). Git's long-format wording shifts between releases (hint phrasings,
header text), so live comparison would tie the suite to a specific git version. Instead,
each case has a committed `.snapshot` file at `src/status/snapshots/{long,short}/<case>.snapshot`
that captures the expected bytes. Snapshots are seeded from real `git status` output
(manually verified at the time of creation) and frozen thereafter.

To regenerate after a deliberate change:

```sh
UPDATE_LONG_SNAPSHOTS=1 cargo test status::tests::long
UPDATE_SHORT_SNAPSHOTS=1 cargo test status::tests::short
```

Each rewrites every `.snapshot` file on disk with subspy's current output and passes.
Always inspect `git diff src/status/snapshots/` before committing so you don't silently
rubber-stamp a regression.

**A snapshot mismatch can be a git-version difference rather than a regression.** Some
cases include text git emits and rewords between releases, so a local git that differs
from the one the snapshots were seeded with may fail them on an unmodified tree -- check
`git --version` before assuming your change is at fault.

**Adding a new case:**
1. If the fixture is reusable, add a `setup_*` function to `fixtures.rs`. Otherwise,
   inline a local helper in the per-renderer file. The `testutil::Repo` builder pattern
   handles most setups; for in-progress operations (rebase, merge, cherry-pick), use
   `repo.try_git(&["merge", "feature"])` to allow non-zero exits.
2. Add a `Case` entry to that renderer's `CASES`. Long and short cases support three
   `Setup` variants: `Plain`, `Subdir { setup, subdir }`, and `WithSubmodules { names,
   setup }`. Short additionally carries a `branch: bool` toggling the `-b` header.
3. For snapshot-based tests, run the matching `UPDATE_*_SNAPSHOTS=1 cargo test ...` to
   seed the file, then cross-check against real `git -C <fixture> status` before
   committing.

**Determinism plumbing:**
- `paint::force_disable()` stores the disabled state directly, so `color_enabled()`
  caches `false` for the whole test binary regardless of TTY detection or `NO_COLOR`.
- `testutil::FIXTURE_NAME` / `FIXTURE_EMAIL` / `FIXTURE_TIME` constants pin the author /
  committer identity and date, both on the CLI path (`git_may_fail` sets `GIT_AUTHOR_*`
  / `GIT_COMMITTER_*` env vars) and the libgit2 path (`fixture_signature()` builds a
  `git2::Signature` with a fixed `Time`). This is required because operation-state
  headers leak short OIDs (rebase `onto`, cherry-pick / revert `short_oid`, detached
  `HEAD`).

The `subdir` variant exists specifically to exercise the `Relativizer`: it sets
`effective_cwd` to a subdirectory inside the repo so paths are emitted cwd-relative
(e.g. `file.txt` instead of `sub/file.txt`). Use it for any case that's sensitive to
path relativization (renames, conflicts, untracked files).

### Integration tests (`tests/`)

Each test file exercises a specific category of git operation against a real watch server:

| File | Coverage |
|---|---|
| `basic.rs` | Core status detection: modified/untracked content, new commits, staging, nested paths |
| `checkout.rs` | Branch switches, `--recurse-submodules`, submodule update after checkout |
| `rebase.rs` | Rebase with/without conflicts, reindex during rebase |
| `merge.rs` | Merge with/without conflicts, both in root and submodules |
| `cherry_pick.rs` | Cherry-pick with/without conflicts, both in root and submodules |
| `reset.rs` | Soft, mixed, and hard resets; unstaging gitlinks in the parent |
| `stash.rs` | Stash save/restore for modified and untracked content |
| `amend.rs` | Commit amend detection |
| `clean.rs` | `git clean -fd` in submodules |
| `submodule_management.rs` | Adding/removing submodules at runtime (committed and uncommitted) |
| `lifecycle.rs` | Server shutdown, reindex, IPC version mismatch, stale socket recovery |
| `worktree.rs` | Linked worktrees, whose `.git` is a file pointing at `<main>/.git/worktrees/<name>/`: status, external ref updates, reindex, and gitlink-moving checkouts |
| `shim.rs` | End-to-end `subspy-git` interception, forwarding, and byte-for-byte status parity against real Git |
| `mcp.rs` | Smoke tests for `subspy-mcp` over stdio: a full session through a clean exit, a failed call that leaves the server running, and the hand-off to subspy's CLI |
| `mixed_ref_formats.rs` | Trees whose root and submodules use different ref formats, in both directions |

Tests aim to be deterministic: each test sets up a specific git state, performs an
operation, and asserts the expected `StatusSummary` flags. The watch server runs
in-process on a background thread (not as a spawned daemon), communicating over real
IPC sockets to a temp directory.

**Live Git oracle configuration**: `tests/shim.rs` removes `GIT_ADVICE` from the
oracle and shim processes so neither inherits it from the environment. Advice is
deliberately not pinned beyond that: Subspy reads `advice.statusHints` itself, so
forcing a value on the oracle alone would compare the two under different config.
Both sides resolve it the same way instead.

**Repeat macro**: Every integration test runs 10x via `#[apply(common::repeat)]` to
surface race conditions between filesystem events, watcher notifications, and status
computation. This is important because the server processes events asynchronously --
a test that passes once might fail on the 8th run due to timing.

**Ref formats**: Tests that build repositories take a `ref_format` case from the
`formats` or `repeat` template and pass it to `HarnessBuilder::ref_format`, or to
`Repo::migrate_refs` for a repository they build by hand, so each runs once with
files refs and once with reftable.
The reftable case converts each fixture with `git refs migrate`, which needs Git 2.46
or newer. It is ignored until git2 can read reftable repositories (git2-rs#1259), and
`cargo test -- --ignored` runs it anyway. `.cargo/config.toml` pins Git's default ref
format and hash for test runs, so fixtures don't follow the machine's defaults. Mixed
trees, a files root with reftable submodules or the reverse, come from
`HarnessBuilder::submodule_ref_format` and have hand-written tests that carry the same
ignore reason.

**Test harness** (`testutil/`): `HarnessBuilder` creates a temp directory, initializes
a root repo with submodules (using local source repos, no network), and optionally starts
the watch server. `TestHarness` provides helpers for file operations, git commands, and
polling assertions (`assert_submodule_status`, `assert_all_clean`). The server is shut
down and the temp dir cleaned up on drop.

```rust
let harness = HarnessBuilder::new()
    .submodule("sub_a")
    .submodule("sub_b")
    .build(); // creates temp repo, starts watch server, waits for indexing

harness.write_file("sub_a", "new.txt", "content\n");
harness.assert_submodule_status("sub_a", StatusSummary::UNTRACKED_CONTENT);
harness.assert_submodule_status("sub_b", StatusSummary::clean());
// server is shut down and temp dir cleaned up on drop
```

### Tracing watch-server failures (`--cfg trace_events`)

The hardest failures are rare, load-dependent races in the watch server that don't
reproduce locally (e.g. a dropped inotify event under CI load). To make those
debuggable, the watch server records a structured trace of every event it processes
(`wtrace!` -> `TraceEvent`), gated behind `--cfg trace_events` so a normal build pays
nothing -- the macro drops its argument unevaluated.

Capture is per-test: the harness installs a sink on each server thread and, on test
teardown, dumps the buffered timeline to stderr **only if the test failed** (passing
tests discard theirs). The dump runs on the test thread, so `libtest` attributes it to
the failing test. Events are timestamped and labeled by thread (`[test_watch_server]`
for the event loop, `[ThreadId(N)]` for rayon workers) and merged into one sorted
timeline:

```text
+    50347us [test_watch_server] tree watcher Access(Close(Write)) .../sub_a/README.md -> Submodule(0)
+    50697us [ThreadId(7)] re-read sub_a -> MODIFIED_CONTENT
```

**CI runs every test with it armed** (the `test` job sets `RUSTFLAGS=... --cfg
trace_events`), so a flake that only surfaces under load still leaves a full trace.
The clippy and build steps stay on the normal config, so the shipping binary is still
compiled and linted.

To arm it locally (e.g. when reproducing a CI failure):

```sh
RUSTFLAGS='--cfg trace_events' cargo test <test_name>
```

It is deliberately not always-on locally: the races rarely reproduce on a fast dev
box, and it must stay out of `.cargo/config.toml`, which would also apply `--cfg
trace_events` to `cargo build --release` and compile the tracing into production.

## Development

### Build and test

```sh
cargo build
cargo test          # unit + integration tests
cargo clippy        # lints (pedantic + nursery enabled)

# Re-run tests with watch-server event tracing (dumped on failure; armed in CI).
# See "Tracing watch-server failures".
RUSTFLAGS='--cfg trace_events' cargo test
```

## Platform Notes

- **Linux**: Each watch server uses inotify. It consumes watch descriptors
  (`fs.inotify.max_user_watches`) for its recursive watches, one per directory in the
  watched tree. Instances are not a concern: a hot server holds exactly two
  (`fs.inotify.max_user_instances` defaults to 128 per user), a parked one holds one.
  A very large repository may need the watch limit raised via
  `sudo sysctl fs.inotify.max_user_watches=<value>`.
- **Windows**: Uses `uds_windows` for AF_UNIX sockets (requires Windows 10 1809+).
  When `std::os::windows::net::UnixStream` stabilizes in std, the `uds_windows`
  dependency can be dropped.
- **macOS**: Uses Apple's FSEvents API via the `notify` crate. Note that local sockets
  are *files* in `$TMPDIR`. A crashed server leaves a socket file behind.

## Common Pitfalls

### `index.lock` discipline

Git publishes a new index by writing it to `index.lock` and renaming that file over
`index`. The rename is atomic and *is* the unlock -- there is no separate delete or
unlock step, so a reader always sees a complete old-or-new index.

**The server never holds an `index.lock`** -- not the root's, not a submodule's:

- **Root topology and status inputs**: read **lock-free** from the index.
  `read_gitlink_paths` adds bounded retries for transient publication-time failures,
  including Windows sharing violations.
- **Submodule status, on every path**: no lock. `git::substatus::submodule_status` is
  read-only and never writes an index, so the reindex (`populate_status_map`) and
  incremental path (`try_spawn_submod_update`) use the same locking discipline.

Holding a lock is worse than unnecessary: it makes the user's own git command fail with
`Unable to create '<path>/index.lock': File exists`. The reindex used to take each
submodule's `index.lock` in order to surface a `LOCK_FAILURE` pseudo-status, and did
exactly that to a concurrent `git submodule update` on Windows CI. A lock-free read can
fail transiently instead (see below); that is handled by re-reading, not by locking git
out of its own repository.

### Reindex deferral (debouncing)

Some events call for a full reindex, but not *immediately*. A `.gitmodules` change, or a
structural change to a submodule workdir (a `rm -rf` and re-checkout), arrives as a burst
of events from the git operation that caused it; reindexing mid-burst reads a transient
state rather than the operation's result.

Both use a shared `ReindexDebounce` (`debounce.rs`): the triggering event *arms* a short
deadline that the in-flight git operation's subsequent root-`.git` activity keeps
*bumping*, so the reindex fires only once that operation has settled. `event_loop.rs`
holds two -- one for `.gitmodules` changes, one for a submodule workdir appearing -- and
reindexes when the earlier deadline elapses. Submodule working-tree watchers don't extend
the structural window: a submodule can't witness its own workdir reappearing (its watch
is dead until the reindex re-arms it).

The debounce is a freshness heuristic, not mutual exclusion. It cannot bound how long a
git operation runs, so nothing may depend on it to keep the server and a git command
apart: a `git submodule update` that outlived the 200ms window on Windows CI is what
exposed the reindex's `index.lock` acquisition.

### Transient read failures in rayon tasks

A `git::substatus::submodule_status` call can fail while git is publishing a new index:
the read is lock-free by design, so it races the operation rather than excluding it.
Three retry paths cover this (documented in detail in `try_spawn_submod_update`): dirty
retry (event loop marks the in-flight task), new task spawn (event loop creates a fresh
task after the rename), and `SubmoduleLockRelease` safety net (for aborted git
operations).

The reindex has no such retries. It places every tripwire and submodule watch before its
first read, so a change during the reads still reaches the event loop, and a workdir that
appears after its own watch found nothing trips a tripwire that schedules another reindex.
A failed read still needs another try, so the reindex marks its slot in `pending_rescan`,
and the event loop drains the set through the incremental path before it starts
selecting. A failed read also publishes `UNREADABLE` rather than leaving the entry absent,
which a client would render as clean.

### Event ordering across platforms

`notify` delivers events differently per platform. On Linux (inotify), a `git add`
inside a submodule may produce only a `MOVED_TO index` rename event, not a write event.
The server's `classify_git_event` has platform-specific carve-outs for these cases. When
adding new event handling, test on both Linux and Windows -- an event pattern that works
on one platform may be invisible on the other.

## Debugging

### Log files

Each watch server writes a new log file, `<binary>_<UTC start time>_<pid>.log`, to:
- **Linux and macOS**: `$XDG_CACHE_HOME/subspy/`, by default `~/.cache/subspy/`
- **Windows**: `%LocalAppData%\subspy\` (typically `C:\Users\<user>\AppData\Local\subspy\`)

The default log level is `info`. For more detail, start the server with
`--log-level trace` (or `debug`). Client commands log to stderr at `warn`.

To watch logs in real time while reproducing an issue:

```sh
subspy start /path/to/repo --foreground --log-level trace 2>&1
# In another terminal, perform the operation that triggers the bug
```

### `subspy debug`

Dumps the server's live internal state: pending event counts for the git and tree
watcher queues, the watched submodules and tripwires, in-flight rayon tasks, progress
subscribers, cached submodule statuses, and the last watcher error. This is the first
thing to check when the server reports incorrect status.

```sh
subspy debug
```

### Isolating a status mismatch

When `subspy status` shows wrong output, the first step is figuring out *where* the
mismatch is: the server's cached state, the event pipeline, or the display logic.

1. **Compare against git ground truth**: Run `subspy status --no-server` (uses the same
   manual status engine without the server cache) and `git status` side by side. If
   `--no-server` matches git but the server doesn't, the bug is in the server's event
   handling or status caching.
2. **Check the server's cached state**: Run `subspy debug` and look at the "Submodule
   statuses" section. If the cached flags are correct but `subspy status` displays them
   wrong, the bug is in `status.rs` display logic.
3. **Try a reindex**: `subspy reindex` rebuilds the status map from scratch without
   restarting the server. If this fixes the issue, the server missed or misclassified a
   filesystem event. Check the log file for watcher errors.
4. **Full restart**: `subspy stop` followed by a fresh `subspy status` (which auto-spawns
   a new server). If even this doesn't fix it, the bug is likely in the initial
   `populate_status_map` or `git::substatus::submodule_status` itself.
5. **Check for pending events**: In `subspy debug` output, a watcher queue with a high
   pending event count suggests the server is falling behind on processing, which can
   cause temporarily stale status.

### Tracing watcher events (`--cfg trace_events`)

When a bug comes down to *which* filesystem event the watch server received and how
it classified it (step 3 above), build with the internal `trace_events` cfg. The
`wtrace!` macro then prints, to stderr (prefixed `[subspy]`), every received event
with its classification, the reindex-debounce and gitlink-read decisions, watcher
placement, and each submodule status re-read:

```sh
# <file>:   an integration test under tests/ (e.g. amend, basic, ...)
# <filter>: a libtest name filter -- a function or a single rstest case
#           (e.g. some_test::case_1_files::_run_01_1) keeps the
#           single-process trace readable, which is also why
#           RUST_TEST_THREADS=1.
RUSTFLAGS='--cfg trace_events' RUST_TEST_THREADS=1 \
  cargo test --test <file> -- --nocapture <filter>
```
