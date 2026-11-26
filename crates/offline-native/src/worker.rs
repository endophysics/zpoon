//! Bounded offline worker transport shared by production validation and qualification driving.
//!
//! Every operation uses the absolute deadline established at start. The shared lifecycle performs
//! nonblocking I/O, process-group containment, and Linux subreaper cleanup. Darwin reports its
//! session-escape limitation as a bounded operational failure.

use std::{
    fmt,
    io::{self, Write},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

use serde::Serialize;
use validation_core::lifecycle::{
    BoundedChild, CaptureLimits, CleanupHandoff, LifecycleError, ProcessObservation,
};

/// Active offline Lean worker transport schema.
pub const WORKER_SCHEMA_VERSION: u32 = 2;
/// Maximum JSON body size; the LF transport terminator is excluded.
pub const MAX_FRAME_BYTES: usize = 256 * 1024 * 1024;
/// Two protocol response bodies plus their LF delimiters.
pub const MAX_CAPTURED_STDOUT_BYTES: usize = MAX_FRAME_BYTES * 2 + 2;
/// Bounded diagnostic evidence.
pub const MAX_CAPTURED_STDERR_BYTES: usize = 1024 * 1024;

/// A non-consensus offline worker transport failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WorkerSessionError {
    Lifecycle(LifecycleError),
    Frame(String),
    Request(String),
}

impl WorkerSessionError {
    pub fn is_timeout(&self) -> bool {
        matches!(self, Self::Lifecycle(error) if error.is_timeout())
    }

    pub fn detail(&self) -> String {
        match self {
            Self::Lifecycle(error) => error.detail(),
            Self::Frame(detail) | Self::Request(detail) => detail.clone(),
        }
    }
}

impl fmt::Display for WorkerSessionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.detail())
    }
}

impl std::error::Error for WorkerSessionError {}

impl From<LifecycleError> for WorkerSessionError {
    fn from(error: LifecycleError) -> Self {
        Self::Lifecycle(error)
    }
}

/// Exact raw observations from one bounded worker process.
#[derive(Debug)]
pub struct WorkerObservation {
    /// Complete LF-delimited response bodies in order, with delimiters removed.
    pub frames: Vec<Vec<u8>>,
    /// Exact retained stdout bytes, including LF delimiters.
    pub stdout: Vec<u8>,
    /// Exact retained stderr bytes.
    pub stderr: Vec<u8>,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub stdout_closed: bool,
    pub stderr_closed: bool,
    /// Observable ownership if terminal cleanup moved to the lifecycle reaper.
    pub cleanup_handoff: Option<CleanupHandoff>,
}

impl WorkerObservation {
    pub fn exited_successfully(&self) -> bool {
        self.exit_code == Some(0) && self.signal.is_none()
    }
}

/// Terminal transport observation. A transport failure never implies semantic acceptance.
#[derive(Debug)]
pub struct WorkerFinish {
    pub observation: WorkerObservation,
    pub transport_error: Option<WorkerSessionError>,
    pub aborted: bool,
}

impl WorkerFinish {
    pub fn succeeded(&self) -> bool {
        !self.aborted
            && self.transport_error.is_none()
            && self.observation.exited_successfully()
            && self.observation.stdout_closed
            && self.observation.stderr_closed
    }
}

/// Persistent offline worker transport with bounded nonblocking I/O.
///
/// `send_frame` accepts an LF-free JSON body and appends exactly one LF. Qualification controls
/// that intentionally send malformed wire data use `write_raw`.
pub struct WorkerSession {
    child: BoundedChild,
    parsed_stdout: usize,
    next_frame: usize,
    frames: Vec<Vec<u8>>,
}

impl WorkerSession {
    /// Starts a worker under one nonzero absolute deadline.
    pub fn start(worker: &Path, timeout: Duration) -> Result<Self, WorkerSessionError> {
        if timeout.is_zero() {
            return Err(WorkerSessionError::Request(
                "worker timeout must be nonzero".to_owned(),
            ));
        }
        let deadline = Instant::now()
            .checked_add(timeout)
            .ok_or_else(|| WorkerSessionError::Request("worker timeout overflowed".to_owned()))?;
        let mut command = Command::new(worker);
        let child = BoundedChild::spawn(
            &mut command,
            deadline,
            CaptureLimits::separate(MAX_CAPTURED_STDOUT_BYTES, MAX_CAPTURED_STDERR_BYTES),
        )?;
        Ok(Self {
            child,
            parsed_stdout: 0,
            next_frame: 0,
            frames: Vec::new(),
        })
    }

    /// Writes one validated LF-free body followed by exactly one LF delimiter.
    pub fn send_frame(&mut self, body: &[u8]) -> Result<(), WorkerSessionError> {
        if body.is_empty() || body.len() > MAX_FRAME_BYTES {
            return Err(WorkerSessionError::Request(format!(
                "worker request must be nonempty and at most {MAX_FRAME_BYTES} bytes"
            )));
        }
        if body.contains(&b'\n') || body.contains(&b'\r') {
            return Err(WorkerSessionError::Request(
                "worker request body contains a transport line terminator".to_owned(),
            ));
        }
        self.child.write_all(body)?;
        self.child.write_all(b"\n")?;
        Ok(())
    }

    /// Serializes and sends a bounded JSON request body.
    pub fn send_json<T: Serialize>(&mut self, request: &T) -> Result<(), WorkerSessionError> {
        self.send_frame(&encode_json_frame(request)?)
    }

    /// Writes arbitrary bytes for hostile qualification transport controls.
    pub fn write_raw(&mut self, bytes: &[u8]) -> Result<(), WorkerSessionError> {
        self.child.write_all(bytes)?;
        Ok(())
    }

    /// Returns the next complete response body, without its LF terminator.
    pub fn receive_frame(&mut self) -> Result<&[u8], WorkerSessionError> {
        loop {
            self.parse_available()?;
            if self.next_frame < self.frames.len() {
                let index = self.next_frame;
                self.next_frame += 1;
                return Ok(&self.frames[index]);
            }
            self.child.observe()?;
            if self.child.status().is_some() {
                self.child.contain_escaped_descendants();
            }
            self.parse_available()?;
            if self.next_frame < self.frames.len() {
                continue;
            }
            if self.child.status().is_some() && self.child.capture_closed() {
                return Err(WorkerSessionError::Frame(
                    "worker closed stdout before its required response".to_owned(),
                ));
            }
            if Instant::now() >= self.child.deadline() {
                return Err(WorkerSessionError::Lifecycle(LifecycleError::Timeout(
                    self.child.capture_timeout_detail(),
                )));
            }
            if let Err(error) = self
                .child
                .wait_for_activity(false, "worker response timed out")
            {
                if error.is_timeout() {
                    return Err(WorkerSessionError::Lifecycle(LifecycleError::Timeout(
                        self.child.capture_timeout_detail(),
                    )));
                }
                return Err(error.into());
            }
        }
    }

    /// Closes input and returns all bounded terminal observations.
    pub fn finish(mut self) -> WorkerFinish {
        let lifecycle_error = self.child.finish().err().map(WorkerSessionError::Lifecycle);
        let transport_error = lifecycle_error.or_else(|| self.parse_terminal_output());
        self.into_finish(transport_error, false)
    }

    /// Terminates the controlled process group and returns bounded observations.
    pub fn abort(mut self) -> WorkerFinish {
        let lifecycle_error = self.child.abort().err().map(WorkerSessionError::Lifecycle);
        let transport_error = lifecycle_error.or_else(|| self.parse_terminal_output());
        self.into_finish(transport_error, true)
    }

    fn parse_available(&mut self) -> Result<(), WorkerSessionError> {
        loop {
            let bytes = self.child.stdout();
            let unread = &bytes[self.parsed_stdout..];
            let Some(newline) = unread.iter().position(|byte| *byte == b'\n') else {
                if unread.len() > MAX_FRAME_BYTES {
                    return Err(WorkerSessionError::Frame(format!(
                        "worker response exceeds {MAX_FRAME_BYTES}-byte body bound"
                    )));
                }
                return Ok(());
            };
            let body_end = self.parsed_stdout + newline;
            let body = &bytes[self.parsed_stdout..body_end];
            if body.is_empty() || body.last() == Some(&b'\r') || body.len() > MAX_FRAME_BYTES {
                return Err(WorkerSessionError::Frame(
                    "worker wrote an empty, CR-terminated, or oversized JSON frame".to_owned(),
                ));
            }
            self.frames.push(body.to_vec());
            self.parsed_stdout = body_end + 1;
        }
    }

    fn parse_terminal_output(&mut self) -> Option<WorkerSessionError> {
        if let Err(error) = self.parse_available() {
            return Some(error);
        }
        if self.parsed_stdout != self.child.stdout().len() {
            return Some(WorkerSessionError::Frame(
                "worker stdout ended in a truncated frame".to_owned(),
            ));
        }
        None
    }

    fn into_finish(
        self,
        transport_error: Option<WorkerSessionError>,
        aborted: bool,
    ) -> WorkerFinish {
        let ProcessObservation {
            stdout,
            stderr,
            exit_code,
            signal,
            stdout_closed,
            stderr_closed,
            spooled: _,
            cleanup_handoff,
        } = self.child.into_observation();
        WorkerFinish {
            observation: WorkerObservation {
                frames: self.frames,
                stdout,
                stderr,
                exit_code,
                signal,
                stdout_closed,
                stderr_closed,
                cleanup_handoff,
            },
            transport_error,
            aborted,
        }
    }
}

fn encode_json_frame<T: Serialize>(request: &T) -> Result<Vec<u8>, WorkerSessionError> {
    let mut frame = BoundedJsonFrame { bytes: Vec::new() };
    serde_json::to_writer(&mut frame, request).map_err(|error| {
        WorkerSessionError::Request(format!("encoding bounded worker request: {error}"))
    })?;
    Ok(frame.bytes)
}

struct BoundedJsonFrame {
    bytes: Vec<u8>,
}

impl Write for BoundedJsonFrame {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let new_len = self.bytes.len().checked_add(bytes.len()).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "worker frame length overflowed")
        })?;
        if new_len > MAX_FRAME_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "worker request exceeds frame bound",
            ));
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::validator::OfflineValidator;
    use std::{
        fs,
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
        time::{SystemTime, UNIX_EPOCH},
    };
    use validation_core::lifecycle::CLEANUP_ALLOWANCE;

    #[cfg(target_os = "macos")]
    use std::process::Command;

    static NEXT_HELPER: AtomicU64 = AtomicU64::new(1);

    #[test]
    fn validator_session_bounds_retained_pipe_descendant() {
        let directory = helper_directory("exited-retained-pipe");
        let pid_path = directory.join("escaped.pid");
        let worker = write_worker(
            &directory,
            "exited-retained-pipe.py",
            &format!(
                "#!/usr/bin/env python3\nimport os,time\nr,w=os.pipe()\npid=os.fork()\nif pid == 0:\n os.close(r)\n os.setsid()\n with open({:?},'w') as record:\n  record.write(str(os.getpid()))\n os.write(w,b'1')\n os.close(w)\n time.sleep(30)\n os._exit(0)\nos.close(w)\nassert os.read(r,1) == b'1'\nos.close(r)\nos._exit(0)\n",
                pid_path.display().to_string()
            ),
        );
        let timeout = Duration::from_millis(250);
        let validator = OfflineValidator::with_timeout(&worker, timeout);
        let started = Instant::now();
        let mut session = validator
            .start_worker_session()
            .expect("retained-pipe helper starts");
        session
            .receive_frame()
            .expect_err("helper never supplies a protocol frame");
        let finish = session.abort();
        assert!(started.elapsed() <= timeout + CLEANUP_ALLOWANCE);
        let pid = read_pid(&pid_path);
        #[cfg(target_os = "linux")]
        {
            assert_eq!(finish.observation.exit_code, Some(0));
            assert!(finish.observation.cleanup_handoff.is_none());
            assert_reaped(pid, "exited-worker descendant");
        }
        #[cfg(target_os = "macos")]
        kill_process(pid);
        let _ = fs::remove_dir_all(directory);
    }

    #[test]
    fn validator_session_reaps_live_retained_pipe_descendant_after_timeout() {
        for _ in 0..3 {
            let directory = helper_directory("retained-pipe");
            let pid_path = directory.join("escaped.pid");
            let worker = write_worker(
                &directory,
                "retained-pipe.py",
                &format!(
                    "#!/usr/bin/env python3\nimport os,time\nready_read,ready_write=os.pipe()\npid=os.fork()\nif pid == 0:\n os.close(ready_read)\n os.setsid()\n with open({:?},'w') as record:\n  record.write(str(os.getpid()))\n os.write(ready_write,b'1')\n os.close(ready_write)\n time.sleep(30)\n os._exit(0)\nos.close(ready_write)\nassert os.read(ready_read,1) == b'1'\nos.close(ready_read)\ntime.sleep(30)\n",
                    pid_path.display().to_string()
                ),
            );
            let timeout = Duration::from_millis(250);
            let validator = OfflineValidator::with_timeout(&worker, timeout);
            let started = Instant::now();
            let mut session = validator
                .start_worker_session()
                .expect("helper starts through OfflineValidator");
            let error = session
                .receive_frame()
                .expect_err("live retained-pipe worker cannot provide a response");
            assert!(error.is_timeout(), "{error}");
            let finish = session.abort();
            assert!(
                started.elapsed() <= timeout + CLEANUP_ALLOWANCE,
                "offline worker exceeded operation plus cleanup bound"
            );
            assert!(finish.aborted);
            let pid = read_pid(&pid_path);
            #[cfg(target_os = "linux")]
            {
                assert_eq!(
                    finish.observation.signal,
                    Some(9), // Linux SIGKILL; no additional fixture dependency.
                    "direct offline worker was not reaped after cancellation"
                );
                assert!(
                    finish.observation.cleanup_handoff.is_none(),
                    "completed offline cleanup must not leave an opaque reaper handoff"
                );
                assert_reaped(pid, "escaped offline worker");
            }
            #[cfg(target_os = "macos")]
            {
                assert!(
                    finish
                        .transport_error
                        .as_ref()
                        .is_some_and(|error| error.detail().contains("Darwin")),
                    "Darwin limitation was not explicit: {:?}",
                    finish.transport_error
                );
                assert!(
                    finish.observation.cleanup_handoff.is_some(),
                    "Darwin retained-pipe cleanup must be observable"
                );
                kill_process(pid);
            }
            let _ = fs::remove_dir_all(directory);
        }
    }

    #[test]
    fn validator_session_bounds_blocked_write() {
        let directory = helper_directory("blocked-write");
        let worker = write_worker(
            &directory,
            "blocked-write.py",
            "#!/usr/bin/env python3\nimport time\ntime.sleep(30)\n",
        );
        let timeout = Duration::from_millis(250);
        let validator = OfflineValidator::with_timeout(&worker, timeout);
        let started = Instant::now();
        let mut session = validator
            .start_worker_session()
            .expect("helper starts through OfflineValidator");
        let error = session
            .write_raw(&vec![0_u8; 1024 * 1024])
            .expect_err("non-reading worker blocks stdin");
        let finish = session.abort();
        assert!(error.is_timeout(), "{error}");
        assert!(started.elapsed() <= timeout + CLEANUP_ALLOWANCE);
        assert!(finish.aborted);
        assert!(
            finish.observation.cleanup_handoff.is_none(),
            "blocked-write cleanup must complete before returning"
        );
        let _ = fs::remove_dir_all(directory);
    }

    fn helper_directory(name: &str) -> PathBuf {
        let unique = NEXT_HELPER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock after epoch")
            .as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "zpoon-offline-worker-{name}-{}-{nanos}-{unique}",
            std::process::id()
        ));
        fs::create_dir(&directory).expect("create helper directory");
        directory
    }

    fn write_worker(directory: &Path, name: &str, source: &str) -> PathBuf {
        let worker = directory.join(name);
        fs::write(&worker, source).expect("write helper worker");
        let mut permissions = fs::metadata(&worker)
            .expect("worker metadata")
            .permissions();
        permissions.set_mode(0o700);
        fs::set_permissions(&worker, permissions).expect("make helper executable");
        worker
    }

    fn read_pid(path: &Path) -> i32 {
        fs::read_to_string(path)
            .expect("ready helper records escaped PID")
            .trim()
            .parse()
            .expect("numeric helper PID")
    }

    #[cfg(target_os = "linux")]
    fn assert_reaped(pid: i32, role: &str) {
        let path = format!("/proc/{pid}/stat");
        match fs::read_to_string(&path) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Ok(stat) => {
                let state = stat.rsplit_once(") ").map(|(_, fields)| fields);
                panic!("{role} {pid} was not reaped (state: {state:?})");
            }
            Err(error) => panic!("cannot inspect {role} {pid} reaping state: {error}"),
        }
    }

    #[cfg(target_os = "macos")]
    fn kill_process(pid: i32) {
        let _ = Command::new("kill")
            .args(["-KILL", &pid.to_string()])
            .status();
    }
}
