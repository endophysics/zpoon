//! Bounded Unix child-process lifecycle primitives shared by validation hosts.
//!
//! A [`BoundedChild`] gives an operation one absolute deadline, then gives cancellation a
//! separate [`CLEANUP_ALLOWANCE`]. All descriptor I/O stays nonblocking. If cleanup is still
//! incomplete at that bound, ownership moves to the process-wide nonblocking cleanup reaper and
//! is exposed through [`CleanupHandoff`]. On Linux with readable procfs, the reaper marks,
//! signals, and `WNOHANG`-reaps adopted descendants that retain this instance's opaque ownership
//! marker. Darwin cannot contain session-escaped owners; callers receive a bounded operational
//! failure stating that limitation.

use sha2::{Digest, Sha256};
use std::{
    fmt,
    fs::File,
    io::{self, Read, Write},
    os::{
        fd::AsRawFd,
        unix::process::{CommandExt, ExitStatusExt},
    },
    process::{Child, ChildStderr, ChildStdin, ChildStdout, Command, ExitStatus, Stdio},
    sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        mpsc::{self, Receiver, RecvTimeoutError, Sender},
        Arc, LazyLock, Mutex,
    },
    thread,
    time::{Duration, Instant},
};

#[cfg(target_os = "linux")]
use std::fs;

/// Independent and combined byte caps for captured child output.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CaptureLimits {
    /// Maximum retained stdout bytes.
    pub stdout: usize,
    /// Maximum retained stderr bytes.
    pub stderr: usize,
    /// Maximum retained bytes across stdout and stderr.
    pub combined: usize,
}

impl CaptureLimits {
    /// Uses one cap for each stream and their combined retained output.
    pub const fn combined(cap: usize) -> Self {
        Self {
            stdout: cap,
            stderr: cap,
            combined: cap,
        }
    }

    /// Uses separate stream caps with their checked sum as the combined cap.
    pub const fn separate(stdout: usize, stderr: usize) -> Self {
        Self {
            stdout,
            stderr,
            combined: stdout.saturating_add(stderr),
        }
    }
}

/// Which bounded capture stream exceeded its limit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaptureStream {
    Stdout,
    Stderr,
    Combined,
}

/// A bounded lifecycle failure. No variant claims a protocol or consensus result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LifecycleError {
    /// Creating the child or configuring its descriptors failed.
    Start(String),
    /// A descriptor operation failed.
    Io(String),
    /// Captured output exceeded its declared retention limit.
    OutputLimit(CaptureStream),
    /// The absolute lifecycle deadline passed.
    Timeout(String),
    /// Querying the direct child's status failed.
    Wait(String),
}

impl LifecycleError {
    /// Whether this error represents expiry of the declared absolute deadline.
    pub fn is_timeout(&self) -> bool {
        matches!(self, Self::Timeout(_))
    }

    /// Human-readable detail suitable for an operational observation.
    pub fn detail(&self) -> String {
        match self {
            Self::Start(detail) | Self::Io(detail) | Self::Timeout(detail) | Self::Wait(detail) => {
                detail.clone()
            }
            Self::OutputLimit(CaptureStream::Stdout) => {
                "worker stdout exceeded its capture limit".to_owned()
            }
            Self::OutputLimit(CaptureStream::Stderr) => {
                "worker stderr exceeded its capture limit".to_owned()
            }
            Self::OutputLimit(CaptureStream::Combined) => {
                "combined worker stdout/stderr exceeded capture limit".to_owned()
            }
        }
    }
}

impl fmt::Display for LifecycleError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.detail())
    }
}

impl std::error::Error for LifecycleError {}

/// Raw child-process observations, optionally with streaming identities.
#[derive(Debug)]
pub struct ProcessObservation {
    /// Retained stdout bytes; only the unconsumed window when `spooled` is present.
    pub stdout: Vec<u8>,
    /// Retained stderr bytes; only the current window when `spooled` is present.
    pub stderr: Vec<u8>,
    /// Direct-child normal exit code, if observed and reaped.
    pub exit_code: Option<i32>,
    /// Direct-child terminating signal, if observed and reaped.
    pub signal: Option<i32>,
    /// Whether stdout reached EOF before ownership left this object.
    pub stdout_closed: bool,
    /// Whether stderr reached EOF before ownership left this object.
    pub stderr_closed: bool,
    /// Byte counts and hashes of the streamed output, retained on disk only if requested.
    pub spooled: Option<SpooledObservation>,
    /// A nonblocking reaper that still owns incomplete cleanup, if one was required.
    pub cleanup_handoff: Option<CleanupHandoff>,
}

/// Observed streaming bytes and hashes; in file mode exactly the bytes written to disk.
#[derive(Debug)]
pub struct SpooledObservation {
    pub stdout_bytes: u64,
    pub stdout_sha256: [u8; 32],
    pub stderr_bytes: u64,
    pub stderr_sha256: [u8; 32],
}

struct SpooledStream {
    file: Option<File>,
    digest: Sha256,
    bytes: u64,
}

impl SpooledStream {
    fn new(file: Option<File>) -> Self {
        Self {
            file,
            digest: Sha256::new(),
            bytes: 0,
        }
    }

    fn account(&mut self, bytes: &[u8]) -> Result<(), LifecycleError> {
        self.bytes = self.bytes.checked_add(bytes.len() as u64).ok_or_else(|| {
            LifecycleError::Io("streaming capture byte count overflow".to_owned())
        })?;
        self.digest.update(bytes);
        Ok(())
    }

    fn append(&mut self, mut bytes: &[u8]) -> Result<(), LifecycleError> {
        if self.file.is_none() {
            return self.account(bytes);
        }
        while !bytes.is_empty() {
            match self.file.as_mut().unwrap().write(bytes) {
                Ok(0) => return Err(LifecycleError::Io("streaming capture file stopped accepting bytes".to_owned())),
                Ok(written) => {
                    self.account(&bytes[..written])?;
                    bytes = &bytes[written..];
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) => return Err(LifecycleError::Io(format!("spooling worker output: {error}"))),
            }
        }
        Ok(())
    }
}

struct SpooledCapture {
    stdout: SpooledStream,
    stderr: SpooledStream,
}

impl SpooledCapture {
    fn into_observation(self) -> SpooledObservation {
        SpooledObservation {
            stdout_bytes: self.stdout.bytes,
            stdout_sha256: self.stdout.digest.finalize().into(),
            stderr_bytes: self.stderr.bytes,
            stderr_sha256: self.stderr.digest.finalize().into(),
        }
    }
}

/// Observable ownership of cleanup that outlived an operation and its cleanup allowance.
///
/// `is_complete` only becomes true after the direct child and every tracked Linux adopted
/// descendant have been reaped. It does not make a Darwin session-escaped owner containable.
#[derive(Clone, Debug)]
pub struct CleanupHandoff {
    complete: Arc<AtomicBool>,
}

impl CleanupHandoff {
    /// Whether the dedicated nonblocking reaper has completed its owned cleanup.
    pub fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

/// Extra time granted after an operation stops for SIGKILL, nonblocking observation, and reaping.
pub const CLEANUP_ALLOWANCE: Duration = Duration::from_secs(1);

const REAPER_TICK: Duration = Duration::from_millis(2);

static CLEANUP_REAPER: LazyLock<Result<Sender<DetachedCleanup>, String>> =
    LazyLock::new(start_cleanup_reaper);
static DISCONNECTED_CLEANUPS: LazyLock<Mutex<Vec<DetachedCleanup>>> =
    LazyLock::new(|| Mutex::new(Vec::new()));

#[derive(Default)]
struct CapturedBytes {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    spooled: Option<SpooledCapture>,
}

struct DetachedCleanup {
    child: Child,
    status: Option<ExitStatus>,
    capture_owner: String,
    linux_subreaper: bool,
    escaped_owners: Vec<libc::pid_t>,
    complete: Arc<AtomicBool>,
}

impl DetachedCleanup {
    fn new(
        mut child: Child,
        status: Option<ExitStatus>,
        capture_owner: String,
        linux_subreaper: bool,
        escaped_owners: Vec<libc::pid_t>,
        complete: Arc<AtomicBool>,
    ) -> Self {
        child.stdin.take();
        child.stdout.take();
        child.stderr.take();
        Self {
            child,
            status,
            capture_owner,
            linux_subreaper,
            escaped_owners,
            complete,
        }
    }

    fn reap_once(&mut self) -> bool {
        // The group was signalled before ownership transfer. Never signal a reaped PID's
        // former process group again: its identifier can be reused while descendants remain.
        if self.status.is_none() {
            match self.child.try_wait() {
                Ok(Some(status)) => self.status = Some(status),
                Ok(None) | Err(_) => return false,
            }
        }
        if self.linux_subreaper {
            self.escaped_owners
                .extend(escaped_capture_owners(&self.capture_owner));
            self.escaped_owners.sort_unstable();
            self.escaped_owners.dedup();
            for pid in &self.escaped_owners {
                kill_process(*pid);
            }
        }
        reap_pids(&mut self.escaped_owners);
        if self.escaped_owners.is_empty() {
            self.complete.store(true, Ordering::Release);
            true
        } else {
            false
        }
    }
}

static NEXT_CAPTURE_OWNER: AtomicU64 = AtomicU64::new(1);

/// A child process, its nonblocking pipes, and its declared wall-time boundary.
///
/// The child starts in its own process group. On Linux with readable procfs, each child receives
/// an opaque environment ownership marker. After direct-child reaping, the Linux subreaper kills
/// and `WNOHANG`-reaps adopted descendants that retain that marker, including ones that used
/// `setsid`. A descendant that removes the marker is not identifiable by this containment
/// mechanism; Darwin provides no session-escape containment guarantee.
pub struct BoundedChild {
    child: Option<Child>,
    pid: u32,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
    stderr: Option<ChildStderr>,
    stdout_closed: bool,
    stderr_closed: bool,
    status: Option<ExitStatus>,
    deadline: Instant,
    capture_owner: String,
    linux_subreaper: bool,
    escaped_owners: Vec<libc::pid_t>,
    group_killed: bool,
    cleanup_sender: Sender<DetachedCleanup>,
    cleanup_handoff: Option<CleanupHandoff>,
    limits: CaptureLimits,
    captured: CapturedBytes,
    disarmed: bool,
}

impl BoundedChild {
    /// Spawns a fully contained child whose operation ends at `deadline`.
    ///
    /// Cancellation gets a separate [`CLEANUP_ALLOWANCE`]; incomplete ownership is transferred
    /// to the observable dedicated reaper rather than being dropped.
    pub fn spawn(
        command: &mut Command,
        deadline: Instant,
        limits: CaptureLimits,
    ) -> Result<Self, LifecycleError> {
        if Instant::now() >= deadline {
            return Err(LifecycleError::Timeout(
                "worker deadline expired before process start".to_owned(),
            ));
        }
        let cleanup_sender = cleanup_reaper_sender()?;
        let capture_owner = format!(
            "{}:{}",
            std::process::id(),
            NEXT_CAPTURE_OWNER.fetch_add(1, Ordering::Relaxed)
        );
        let linux_subreaper = enable_subreaper();
        command
            .env("ZPOON_CAPTURE_OWNER", &capture_owner)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .process_group(0);
        let mut child = command
            .spawn()
            .map_err(|error| LifecycleError::Start(format!("cannot start worker: {error}")))?;
        let pid = child.id();
        let stdin = match child.stdin.take() {
            Some(stdin) => stdin,
            None => {
                return Err(spawn_cleanup_error(
                    child,
                    pid,
                    capture_owner,
                    linux_subreaper,
                    cleanup_sender,
                    "worker did not provide stdin".to_owned(),
                ));
            }
        };
        let stdout = match child.stdout.take() {
            Some(stdout) => stdout,
            None => {
                drop(stdin);
                return Err(spawn_cleanup_error(
                    child,
                    pid,
                    capture_owner,
                    linux_subreaper,
                    cleanup_sender,
                    "worker did not provide stdout".to_owned(),
                ));
            }
        };
        let stderr = match child.stderr.take() {
            Some(stderr) => stderr,
            None => {
                drop(stdin);
                drop(stdout);
                return Err(spawn_cleanup_error(
                    child,
                    pid,
                    capture_owner,
                    linux_subreaper,
                    cleanup_sender,
                    "worker did not provide stderr".to_owned(),
                ));
            }
        };
        if let Err(error) = set_nonblocking(&stdin)
            .and_then(|_| set_nonblocking(&stdout))
            .and_then(|_| set_nonblocking(&stderr))
        {
            drop(stdin);
            drop(stdout);
            drop(stderr);
            return Err(spawn_cleanup_error(
                child,
                pid,
                capture_owner,
                linux_subreaper,
                cleanup_sender,
                format!("cannot make worker pipes nonblocking: {error}"),
            ));
        }
        Ok(Self {
            child: Some(child),
            pid,
            stdin: Some(stdin),
            stdout: Some(stdout),
            stderr: Some(stderr),
            stdout_closed: false,
            stderr_closed: false,
            status: None,
            deadline,
            capture_owner,
            linux_subreaper,
            escaped_owners: Vec::new(),
            group_killed: false,
            cleanup_sender,
            cleanup_handoff: None,
            limits,
            captured: CapturedBytes::default(),
            disarmed: false,
        })
    }

    /// Counts and hashes every observed byte while bounding the unconsumed memory window.
    ///
    /// Supply two fresh caller-owned files to also retain the raw streams. Pipe deadlines,
    /// output-window limits, cancellation, and reaping are identical to `spawn`.
    pub fn spawn_streaming(
        command: &mut Command,
        deadline: Instant,
        limits: CaptureLimits,
        files: Option<(File, File)>,
    ) -> Result<Self, LifecycleError> {
        let mut child = Self::spawn(command, deadline, limits)?;
        let (stdout, stderr) = files.map_or((None, None), |(out, err)| (Some(out), Some(err)));
        child.captured.spooled = Some(SpooledCapture {
            stdout: SpooledStream::new(stdout),
            stderr: SpooledStream::new(stderr),
        });
        Ok(child)
    }

    pub fn streamed_output_bytes(&self) -> Option<[u64; 2]> {
        self.captured.spooled.as_ref().map(|streams| [streams.stdout.bytes, streams.stderr.bytes])
    }

    /// Closes the input stream, communicating EOF without waiting for a child response.
    pub fn close_stdin(&mut self) {
        self.stdin.take();
    }

    /// The immutable absolute deadline used by every operation on this child.
    pub fn deadline(&self) -> Instant {
        self.deadline
    }

    /// The direct child PID.
    pub fn id(&self) -> u32 {
        self.pid
    }

    pub fn status(&self) -> Option<ExitStatus> {
        self.status
    }

    /// Whether both captured output streams reached EOF.
    pub fn capture_closed(&self) -> bool {
        self.stdout.is_none() && self.stderr.is_none()
    }

    /// Whether this session can identify adopted session-escaped descendants.
    pub fn linux_subreaper_enabled(&self) -> bool {
        self.linux_subreaper
    }

    /// Retained raw stdout seen so far.
    pub fn stdout(&self) -> &[u8] {
        &self.captured.stdout
    }

    /// Retained raw stderr seen so far.
    pub fn stderr(&self) -> &[u8] {
        &self.captured.stderr
    }

    /// Releases an already-journaled stdout prefix and the current stderr window.
    ///
    /// Streaming callers retain output identities, and optionally complete output files.
    /// In-memory-only callers and callers with an invalid prefix cannot discard observations.
    pub fn consume_streamed_output(&mut self, stdout_prefix: usize) -> Result<(), LifecycleError> {
        if self.captured.spooled.is_none() || stdout_prefix > self.captured.stdout.len() {
            return Err(LifecycleError::Io("invalid streaming capture consumption".to_owned()));
        }
        self.captured.stdout.drain(..stdout_prefix);
        self.captured.stderr.clear();
        Ok(())
    }

    /// Drains currently available output and observes direct-child exit without blocking.
    pub fn observe(&mut self) -> Result<(), LifecycleError> {
        self.drain_stdout()?;
        self.drain_stderr()?;
        if self.status.is_none() {
            let child = self.child.as_mut().ok_or_else(|| {
                LifecycleError::Wait(
                    "worker ownership was transferred to the dedicated cleanup reaper".to_owned(),
                )
            })?;
            match child.try_wait() {
                Ok(Some(status)) => self.status = Some(status),
                Ok(None) => {}
                Err(error) => {
                    return Err(LifecycleError::Wait(format!("waiting for child: {error}")))
                }
            }
        }
        if self.status.is_some() {
            self.reap_escaped_owners();
        }
        Ok(())
    }

    /// Writes all bytes before the shared absolute deadline without a writer thread.
    pub fn write_all(&mut self, mut bytes: &[u8]) -> Result<(), LifecycleError> {
        while !bytes.is_empty() {
            self.remaining("worker request write timed out")?;
            self.observe()?;
            let write = {
                let stdin = self.stdin.as_mut().ok_or_else(|| {
                    LifecycleError::Io("worker stdin is already closed".to_owned())
                })?;
                stdin.write(bytes)
            };
            match write {
                Ok(0) => {
                    return Err(LifecycleError::Io(
                        "worker stdin closed while writing request".to_owned(),
                    ));
                }
                Ok(written) => bytes = &bytes[written..],
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    self.wait_for_activity(true, "worker request write timed out")?;
                }
                Err(error) => {
                    return Err(LifecycleError::Io(format!(
                        "writing worker request: {error}"
                    )));
                }
            }
        }
        Ok(())
    }

    /// Polls owned descriptors for a short interval, never beyond the operation deadline.
    pub fn wait_for_activity(
        &mut self,
        watch_stdin: bool,
        timeout_detail: &str,
    ) -> Result<(), LifecycleError> {
        self.wait_for_activity_until(watch_stdin, self.deadline, timeout_detail)
    }

    /// Kills the child process group once, without waiting for it.
    pub fn terminate_group(&mut self) {
        if !self.group_killed {
            kill_group(self.pid);
            self.group_killed = true;
        }
    }

    /// Finds and kills Linux adopted marker-bearing descendants that escaped the process group.
    ///
    /// This is a no-op away from Linux. It signals discovered descendants and only uses
    /// `WNOHANG` when reaping, so a successful signal never stands in for a reaping observation.
    pub fn contain_escaped_descendants(&mut self) {
        if self.status.is_some() && self.linux_subreaper {
            self.escaped_owners
                .extend(escaped_capture_owners(&self.capture_owner));
            self.escaped_owners.sort_unstable();
            self.escaped_owners.dedup();
            for pid in &self.escaped_owners {
                kill_process(*pid);
            }
        }
        self.reap_escaped_owners();
    }

    /// Whether all Linux session-escaped descendants found for this session have been reaped.
    pub fn escaped_descendants_reaped(&self) -> bool {
        self.escaped_owners.is_empty()
    }

    /// Returns the precise bounded-capture deadline detail for the current observation state.
    pub fn capture_timeout_detail(&self) -> String {
        if self.status.is_none() {
            return "worker exceeded wall-time deadline".to_owned();
        }
        if cfg!(target_os = "linux") && !self.linux_subreaper {
            return "worker exited but stdout or stderr remained open; Linux subreaper containment is unavailable"
                .to_owned();
        }
        if cfg!(target_os = "macos") {
            return "worker exited but stdout or stderr remained open; Darwin does not contain session-escaped descriptor owners"
                .to_owned();
        }
        "worker exited but stdout or stderr remained open past the deadline".to_owned()
    }

    /// Waits for direct exit, capture EOF, and Linux escaped-descendant cleanup.
    ///
    /// Any terminal operation failure runs the separate bounded cleanup phase before this returns.
    pub fn finish(&mut self) -> Result<ExitStatus, LifecycleError> {
        self.close_stdin();
        loop {
            if let Err(error) = self.observe() {
                return Err(self.finish_error(error));
            }
            if self.status.is_some() {
                self.contain_escaped_descendants();
                if self.cleanup_complete() {
                    return Ok(self.status.expect("status checked above"));
                }
            }
            if Instant::now() >= self.deadline {
                return Err(
                    self.finish_error(LifecycleError::Timeout(self.capture_timeout_detail()))
                );
            }
            if let Err(error) =
                self.wait_without_output_limit(false, "worker exit or output close timed out")
            {
                return Err(self.finish_error(error));
            }
        }
    }

    /// Kills the controlled process group, then bounds nonblocking cleanup by
    /// [`CLEANUP_ALLOWANCE`] independently of the completed operation deadline.
    ///
    /// Linux cleanup tracks adopted marker-bearing descendants. Darwin reports a bounded timeout
    /// when a session-escaped descriptor owner prevents EOF, and never claims it was contained.
    /// If the cleanup allowance expires, callers obtain a [`CleanupHandoff`] from
    /// [`Self::into_observation`] rather than losing process ownership.
    pub fn abort(&mut self) -> Result<(), LifecycleError> {
        self.close_stdin();
        self.terminate_group();
        let cleanup_deadline = Instant::now()
            .checked_add(CLEANUP_ALLOWANCE)
            .expect("cleanup allowance must fit Instant");
        loop {
            if let Err(error) = self.observe_without_output_limit() {
                return Err(self.handoff_after(error));
            }
            self.contain_escaped_descendants();
            if self.cleanup_complete() {
                return Ok(());
            }
            if Instant::now() >= cleanup_deadline {
                return Err(self.handoff_after(LifecycleError::Timeout(format!(
                    "{}; cleanup did not complete within {} ms",
                    self.capture_timeout_detail(),
                    CLEANUP_ALLOWANCE.as_millis()
                ))));
            }
            if let Err(error) = self.wait_without_output_limit_until(
                false,
                cleanup_deadline,
                "worker cleanup timed out",
            ) {
                // An expired poll still needs a final observation so that a
                // retained pipe is distinguished from a live direct child.
                if !error.is_timeout() {
                    return Err(self.handoff_after(error));
                }
            }
        }
    }

    /// Moves exact retained observations out after the caller has finished or aborted the child.
    ///
    /// Calling this early terminates the group and transfers unfinished ownership to the
    /// dedicated reaper; inspect `cleanup_handoff` instead of assuming a `Child` drop reaped it.
    pub fn into_observation(mut self) -> ProcessObservation {
        if !self.cleanup_complete() && self.child.is_some() {
            self.close_stdin();
            self.terminate_group();
            self.handoff_to_reaper();
        }
        self.disarmed = self.cleanup_complete() || self.child.is_none();
        ProcessObservation {
            stdout: std::mem::take(&mut self.captured.stdout),
            stderr: std::mem::take(&mut self.captured.stderr),
            exit_code: self.status.and_then(|status| status.code()),
            signal: self.status.and_then(|status| status.signal()),
            stdout_closed: self.stdout_closed,
            stderr_closed: self.stderr_closed,
            spooled: self.captured.spooled.take().map(SpooledCapture::into_observation),
            cleanup_handoff: self.cleanup_handoff.take(),
        }
    }

    fn remaining(&self, detail: &str) -> Result<Duration, LifecycleError> {
        self.remaining_until(self.deadline, detail)
    }

    fn remaining_until(&self, deadline: Instant, detail: &str) -> Result<Duration, LifecycleError> {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(LifecycleError::Timeout(detail.to_owned()));
        }
        Ok(remaining)
    }

    fn wait_for_activity_until(
        &mut self,
        watch_stdin: bool,
        deadline: Instant,
        timeout_detail: &str,
    ) -> Result<(), LifecycleError> {
        let remaining = self.remaining_until(deadline, timeout_detail)?;
        let milliseconds: libc::c_int = remaining
            .as_millis()
            .clamp(1, 2)
            .try_into()
            .expect("bounded poll interval fits c_int");
        let mut descriptors = [
            poll_descriptor(self.stdin.as_ref(), watch_stdin, libc::POLLOUT),
            poll_descriptor(self.stdout.as_ref(), true, libc::POLLIN),
            poll_descriptor(self.stderr.as_ref(), true, libc::POLLIN),
        ];
        // `poll` merely sleeps until a descriptor changes state; all reads and writes remain
        // nonblocking and the next observation decides how to classify that state.
        unsafe {
            libc::poll(
                descriptors.as_mut_ptr(),
                descriptors
                    .len()
                    .try_into()
                    .expect("three descriptors fit nfds_t"),
                milliseconds,
            );
        }
        self.observe()
    }

    fn cleanup_complete(&self) -> bool {
        self.status.is_some() && self.capture_closed() && self.escaped_descendants_reaped()
    }

    fn handoff_after(&mut self, error: LifecycleError) -> LifecycleError {
        if self.handoff_to_reaper() {
            append_lifecycle_detail(
                error,
                "; cleanup ownership was handed to the dedicated nonblocking reaper",
            )
        } else {
            append_lifecycle_detail(
                error,
                "; cleanup ownership remains retained after dedicated reaper handoff failed",
            )
        }
    }

    fn finish_error(&mut self, error: LifecycleError) -> LifecycleError {
        match self.abort() {
            Ok(()) => error,
            Err(cleanup_error) => append_lifecycle_detail(
                error,
                &format!("; bounded cleanup: {}", cleanup_error.detail()),
            ),
        }
    }

    fn handoff_to_reaper(&mut self) -> bool {
        let Some(child) = self.child.take() else {
            return self.cleanup_handoff.is_some();
        };
        self.close_stdin();
        self.stdout.take();
        self.stderr.take();
        let complete = Arc::new(AtomicBool::new(false));
        let handoff = CleanupHandoff {
            complete: Arc::clone(&complete),
        };
        let cleanup = DetachedCleanup::new(
            child,
            self.status,
            self.capture_owner.clone(),
            self.linux_subreaper,
            std::mem::take(&mut self.escaped_owners),
            complete,
        );
        match self.cleanup_sender.send(cleanup) {
            Ok(()) => {
                self.cleanup_handoff = Some(handoff);
                true
            }
            Err(error) => {
                let recovered = recover_disconnected_cleanup(error.0);
                self.cleanup_handoff = Some(handoff);
                recovered
            }
        }
    }

    fn drain_stdout(&mut self) -> Result<(), LifecycleError> {
        let mut reader = match self.stdout.take() {
            Some(reader) => reader,
            None => return Ok(()),
        };
        let closed = drain(
            &mut reader,
            &mut self.captured,
            self.limits,
            CaptureStream::Stdout,
        )?;
        if closed {
            self.stdout_closed = true;
        } else {
            self.stdout = Some(reader);
        }
        Ok(())
    }

    fn drain_stderr(&mut self) -> Result<(), LifecycleError> {
        let mut reader = match self.stderr.take() {
            Some(reader) => reader,
            None => return Ok(()),
        };
        let closed = drain(
            &mut reader,
            &mut self.captured,
            self.limits,
            CaptureStream::Stderr,
        )?;
        if closed {
            self.stderr_closed = true;
        } else {
            self.stderr = Some(reader);
        }
        Ok(())
    }

    fn reap_escaped_owners(&mut self) {
        reap_pids(&mut self.escaped_owners);
    }

    fn observe_without_output_limit(&mut self) -> Result<(), LifecycleError> {
        match self.observe() {
            Err(LifecycleError::OutputLimit(_)) => Ok(()),
            result => result,
        }
    }

    fn wait_without_output_limit(
        &mut self,
        watch_stdin: bool,
        timeout_detail: &str,
    ) -> Result<(), LifecycleError> {
        self.wait_without_output_limit_until(watch_stdin, self.deadline, timeout_detail)
    }

    fn wait_without_output_limit_until(
        &mut self,
        watch_stdin: bool,
        deadline: Instant,
        timeout_detail: &str,
    ) -> Result<(), LifecycleError> {
        match self.wait_for_activity_until(watch_stdin, deadline, timeout_detail) {
            Err(LifecycleError::OutputLimit(_)) => Ok(()),
            result => result,
        }
    }
}

impl Drop for BoundedChild {
    fn drop(&mut self) {
        if !self.disarmed && !self.cleanup_complete() && self.child.is_some() {
            self.close_stdin();
            self.terminate_group();
            self.handoff_to_reaper();
        }
    }
}

fn drain(
    reader: &mut impl Read,
    captured: &mut CapturedBytes,
    limits: CaptureLimits,
    stream: CaptureStream,
) -> Result<bool, LifecycleError> {
    let mut buffer = [0u8; 8192];
    loop {
        match reader.read(&mut buffer) {
            Ok(0) => return Ok(true),
            Ok(read) => {
                if let Some(spooled) = captured.spooled.as_mut() {
                    match stream {
                        CaptureStream::Stdout => spooled.stdout.append(&buffer[..read])?,
                        CaptureStream::Stderr => spooled.stderr.append(&buffer[..read])?,
                        CaptureStream::Combined => unreachable!("combined is not a descriptor"),
                    }
                }
                let stream_limit = match stream {
                    CaptureStream::Stdout => limits.stdout,
                    CaptureStream::Stderr => limits.stderr,
                    CaptureStream::Combined => unreachable!("combined is not a descriptor"),
                };
                let stream_len = match stream {
                    CaptureStream::Stdout => captured.stdout.len(),
                    CaptureStream::Stderr => captured.stderr.len(),
                    CaptureStream::Combined => unreachable!("combined is not a descriptor"),
                };
                let stream_room = stream_limit.saturating_sub(stream_len);
                let combined_room = limits
                    .combined
                    .saturating_sub(captured.stdout.len().saturating_add(captured.stderr.len()));
                let keep = read.min(stream_room).min(combined_room);
                match stream {
                    CaptureStream::Stdout => captured.stdout.extend_from_slice(&buffer[..keep]),
                    CaptureStream::Stderr => captured.stderr.extend_from_slice(&buffer[..keep]),
                    CaptureStream::Combined => unreachable!("combined is not a descriptor"),
                }
                if keep != read {
                    let exhausted = if stream_room < read {
                        stream
                    } else {
                        CaptureStream::Combined
                    };
                    return Err(LifecycleError::OutputLimit(exhausted));
                }
                if captured.spooled.is_some() {
                    return Ok(false);
                }
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => return Ok(false),
            Err(error) => {
                return Err(LifecycleError::Io(format!(
                    "reading worker {}: {error}",
                    match stream {
                        CaptureStream::Stdout => "stdout",
                        CaptureStream::Stderr => "stderr",
                        CaptureStream::Combined => unreachable!("combined is not a descriptor"),
                    }
                )));
            }
        }
    }
}

fn set_nonblocking(descriptor: &impl AsRawFd) -> io::Result<()> {
    let descriptor = descriptor.as_raw_fd();
    let flags = unsafe { libc::fcntl(descriptor, libc::F_GETFL) };
    if flags == -1 {
        return Err(io::Error::last_os_error());
    }
    if unsafe { libc::fcntl(descriptor, libc::F_SETFL, flags | libc::O_NONBLOCK) } == -1 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn poll_descriptor<T: AsRawFd>(
    reader: Option<&T>,
    enabled: bool,
    events: libc::c_short,
) -> libc::pollfd {
    libc::pollfd {
        fd: if enabled {
            reader.map_or(-1, |stream| stream.as_raw_fd())
        } else {
            -1
        },
        events,
        revents: 0,
    }
}

fn kill_group(pid: u32) {
    if let Ok(pid) = i32::try_from(pid) {
        unsafe {
            libc::kill(-pid, libc::SIGKILL);
        }
    }
}

fn kill_process(pid: libc::pid_t) {
    if pid > 0 {
        unsafe {
            libc::kill(pid, libc::SIGKILL);
        }
    }
}

fn reap_pids(pids: &mut Vec<libc::pid_t>) {
    pids.retain(|pid| {
        let mut status = 0;
        let waited = unsafe { libc::waitpid(*pid, &mut status, libc::WNOHANG) };
        waited == 0
            || (waited == -1 && io::Error::last_os_error().kind() == io::ErrorKind::Interrupted)
    });
}

fn start_cleanup_reaper() -> Result<Sender<DetachedCleanup>, String> {
    let (sender, receiver) = mpsc::channel();
    thread::Builder::new()
        .name("zpoon-child-reaper".to_owned())
        .spawn(move || cleanup_reaper_loop(receiver))
        .map_err(|error| format!("cannot start dedicated cleanup reaper: {error}"))?;
    Ok(sender)
}

fn cleanup_reaper_loop(receiver: Receiver<DetachedCleanup>) {
    let mut owned = Vec::new();
    loop {
        match receiver.recv_timeout(REAPER_TICK) {
            Ok(cleanup) => owned.push(cleanup),
            Err(RecvTimeoutError::Timeout) => {}
            // The process-wide sender is retained for the process lifetime.
            Err(RecvTimeoutError::Disconnected) => return,
        }
        let mut index = 0;
        while index < owned.len() {
            if owned[index].reap_once() {
                owned.swap_remove(index);
            } else {
                index += 1;
            }
        }
    }
}

fn cleanup_reaper_sender() -> Result<Sender<DetachedCleanup>, LifecycleError> {
    match &*CLEANUP_REAPER {
        Ok(sender) => Ok(sender.clone()),
        Err(detail) => Err(LifecycleError::Start(detail.clone())),
    }
}

fn spawn_cleanup_error(
    child: Child,
    pid: u32,
    capture_owner: String,
    linux_subreaper: bool,
    cleanup_sender: Sender<DetachedCleanup>,
    detail: String,
) -> LifecycleError {
    kill_group(pid);
    let cleanup = DetachedCleanup::new(
        child,
        None,
        capture_owner,
        linux_subreaper,
        Vec::new(),
        Arc::new(AtomicBool::new(false)),
    );
    // `cleanup_sender` comes from a process-lifetime receiver initialized before this child
    // spawned. A disconnect can only follow a fatal reaper thread failure; retaining the child
    // in that impossible branch is safer than silently dropping a possibly unreaped `Child`.
    match cleanup_sender.send(cleanup) {
        Ok(()) => LifecycleError::Start(format!(
            "{detail}; child ownership was transferred to the dedicated cleanup reaper"
        )),
        Err(error) => {
            if recover_disconnected_cleanup(error.0) {
                LifecycleError::Start(format!(
                    "{detail}; child ownership was transferred to a recovery cleanup reaper"
                ))
            } else {
                LifecycleError::Start(format!(
                    "{detail}; cleanup reaper startup failed and child ownership remains retained by this process"
                ))
            }
        }
    }
}

fn recover_disconnected_cleanup(cleanup: DetachedCleanup) -> bool {
    let pending = Arc::new(Mutex::new(Some(cleanup)));
    let worker_pending = Arc::clone(&pending);
    match thread::Builder::new()
        .name("zpoon-child-reaper-recovery".to_owned())
        .spawn(move || {
            let cleanup = worker_pending
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .take();
            if let Some(mut cleanup) = cleanup {
                while !cleanup.reap_once() {
                    thread::sleep(REAPER_TICK);
                }
            }
        }) {
        Ok(_) => true,
        Err(_) => {
            let cleanup = pending
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .take();
            if let Some(cleanup) = cleanup {
                let mut retained = DISCONNECTED_CLEANUPS
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                retained.push(cleanup);
            }
            false
        }
    }
}

fn append_lifecycle_detail(error: LifecycleError, suffix: &str) -> LifecycleError {
    match error {
        LifecycleError::Start(detail) => LifecycleError::Start(format!("{detail}{suffix}")),
        LifecycleError::Io(detail) => LifecycleError::Io(format!("{detail}{suffix}")),
        LifecycleError::Timeout(detail) => LifecycleError::Timeout(format!("{detail}{suffix}")),
        LifecycleError::Wait(detail) => LifecycleError::Wait(format!("{detail}{suffix}")),
        LifecycleError::OutputLimit(stream) => LifecycleError::OutputLimit(stream),
    }
}

#[cfg(target_os = "linux")]
fn enable_subreaper() -> bool {
    static ENABLED: LazyLock<bool> =
        LazyLock::new(|| unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1) == 0 });
    *ENABLED
}

#[cfg(not(target_os = "linux"))]
fn enable_subreaper() -> bool {
    false
}

#[cfg(target_os = "linux")]
fn escaped_capture_owners(owner: &str) -> Vec<libc::pid_t> {
    let task_root = format!("/proc/{}/task", std::process::id());
    let ownership_marker = format!("ZPOON_CAPTURE_OWNER={owner}");
    let mut children = Vec::new();
    if let Ok(tasks) = fs::read_dir(task_root) {
        for task in tasks.filter_map(Result::ok) {
            let task = task.file_name();
            let Some(task) = task.to_str() else {
                continue;
            };
            let Ok(task_children) =
                fs::read_to_string(format!("/proc/{}/task/{task}/children", std::process::id()))
            else {
                continue;
            };
            children.extend(
                task_children
                    .split_whitespace()
                    .filter_map(|pid| pid.parse::<libc::pid_t>().ok()),
            );
        }
    }
    children
        .into_iter()
        .filter(|pid| {
            fs::read(format!("/proc/{pid}/environ"))
                .ok()
                .is_some_and(|environment| {
                    environment
                        .split(|byte| *byte == 0)
                        .any(|entry| entry == ownership_marker.as_bytes())
                })
        })
        .collect()
}

#[cfg(not(target_os = "linux"))]
fn escaped_capture_owners(_: &str) -> Vec<libc::pid_t> {
    Vec::new()
}

#[cfg(test)]
mod streaming_capture_tests {
    use super::*;

    #[test]
    fn consumed_frames_keep_complete_raw_output_beyond_the_memory_cap() {
        let directory = tempfile::tempdir().expect("temporary capture directory");
        let stdout_path = directory.path().join("stdout");
        let stderr_path = directory.path().join("stderr");
        let mut command = Command::new("/bin/sh");
        command.args([
            "-c",
            "while IFS= read -r line; do printf '%s\\n' \"$line\"; printf 'diagnostic\\n' >&2; done",
        ]);
        let mut child = BoundedChild::spawn_streaming(
            &mut command,
            Instant::now() + Duration::from_secs(10),
            CaptureLimits::combined(1024),
            Some((
                File::create_new(&stdout_path).expect("fresh stdout"),
                File::create_new(&stderr_path).expect("fresh stderr"),
            )),
        )
        .expect("start streaming child");
        let mut expected_stdout = Vec::new();
        let payload = "x".repeat(256);
        for index in 0..128 {
            let frame = format!("{index:04}:{payload}\n");
            expected_stdout.extend_from_slice(frame.as_bytes());
            child.write_all(frame.as_bytes()).expect("write frame");
            let end = loop {
                child.observe().expect("observe frame");
                if let Some(end) = child.stdout().iter().position(|byte| *byte == b'\n') {
                    break end + 1;
                }
                child.wait_for_activity(false, "frame deadline").expect("wait for frame");
            };
            assert_eq!(&child.stdout()[..end], frame.as_bytes());
            assert!(child.consume_streamed_output(child.stdout().len() + 1).is_err());
            assert_eq!(&child.stdout()[..end], frame.as_bytes());
            child.consume_streamed_output(end).expect("release complete frame");
        }
        assert!(child.finish().expect("complete child").success());
        let observation = child.into_observation();
        assert!(observation.stdout_closed && observation.stderr_closed);
        assert!(observation.stdout.is_empty());
        let spooled = observation.spooled.expect("stream identities");
        let actual_stdout = std::fs::read(stdout_path).expect("retained stdout");
        let actual_stderr = std::fs::read(stderr_path).expect("retained stderr");
        assert_eq!(actual_stdout, expected_stdout);
        assert_eq!(actual_stderr, b"diagnostic\n".repeat(128));
        assert_eq!(spooled.stdout_bytes, actual_stdout.len() as u64);
        assert_eq!(spooled.stderr_bytes, actual_stderr.len() as u64);
        assert_eq!(spooled.stdout_sha256, <[u8; 32]>::from(Sha256::digest(&actual_stdout)));
        assert_eq!(spooled.stderr_sha256, <[u8; 32]>::from(Sha256::digest(&actual_stderr)));
    }

    #[test]
    fn streaming_does_not_remove_the_unconsumed_output_limit() {
        let directory = tempfile::tempdir().expect("temporary capture directory");
        let stdout_path = directory.path().join("stdout");
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "printf '%02048d' 0"]);
        let mut child = BoundedChild::spawn_streaming(
            &mut command,
            Instant::now() + Duration::from_secs(10),
            CaptureLimits::combined(1024),
            Some((
                File::create_new(&stdout_path).expect("fresh stdout"),
                File::create_new(directory.path().join("stderr")).expect("fresh stderr"),
            )),
        )
        .expect("start overflowing child");
        loop {
            match child.observe().and_then(|()| child.wait_for_activity(false, "capture deadline")) {
                Err(LifecycleError::OutputLimit(CaptureStream::Stdout)) => break,
                Err(error) => panic!("unexpected capture failure: {error}"),
                Ok(()) => {}
            }
        }
        assert_eq!(child.stdout().len(), 1024);
        let _ = child.abort();
        let observation = child.into_observation();
        let spooled = observation.spooled.expect("overflow stream identity");
        let actual = std::fs::read(stdout_path).expect("retained overflow bytes");
        assert!(actual.len() > 1024 && actual.len() <= 2048);
        assert!(actual.iter().all(|byte| *byte == b'0'));
        assert_eq!(spooled.stdout_bytes, actual.len() as u64);
        assert_eq!(spooled.stdout_sha256, <[u8; 32]>::from(Sha256::digest(&actual)));
    }
}
