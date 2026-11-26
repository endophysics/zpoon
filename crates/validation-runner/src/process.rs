use serde::{Deserialize, Serialize};
use std::os::unix::{fs::OpenOptionsExt, process::ExitStatusExt};
use std::{
    fs::OpenOptions,
    io::{self, Read},
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
    time::{Duration, Instant},
};
use validation_core::{
    lifecycle::{BoundedChild, CaptureLimits, CleanupHandoff, LifecycleError},
    Limits,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FailureClass {
    AgreementAccept,
    AgreementReject,
    ResultMismatch,
    ReferenceFailure,
    CandidateFailure,
    WorkerTimeout,
    ProtocolFailure,
    OutputLimitExceeded,
    UnsupportedCase,
    BuildFailure,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Invocation {
    pub executable: String,
    pub executable_sha256: Option<String>,
    pub arguments: Vec<String>,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub elapsed_ms: f64,
    pub spawned: bool,
    pub spawn_ms: f64,
    pub timeout: Duration,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub response: Option<Vec<u8>>,
    pub failure: Option<FailureClass>,
    pub detail: Option<String>,
    /// Unserialized observable ownership if bounded cleanup needed a dedicated reaper.
    #[serde(skip)]
    pub cleanup_handoff: Option<CleanupHandoff>,
}

impl Invocation {
    pub fn success(&self) -> bool {
        self.failure.is_none() && self.exit_code == Some(0)
    }
}

#[derive(Default, Serialize)]
pub struct WorkerCount {
    pub attempts: u64,
    pub invocations: u64,
    pub executable: Option<String>,
    pub executable_sha256: Option<String>,
    pub changed_identity: bool,
    pub successful_exit_with_response: u64,
}

#[derive(Clone)]
pub struct Config {
    pub root: PathBuf,
    pub candidate: PathBuf,
    pub target: PathBuf,
    pub oracle: PathBuf,
    /// Per-check fresh observation directory. Build caches remain under `target/`.
    pub output: Option<PathBuf>,
    pub limits: Limits,
    pub candidate_timeout: Duration,
    pub oracle_timeout: Duration,
    pub deadline: Option<Instant>,
    pub max_logs: usize,
    pub worker_counts: Arc<std::sync::Mutex<std::collections::BTreeMap<String, WorkerCount>>>,
}

impl Config {
    pub fn new(root: PathBuf) -> Self {
        let target = std::env::var_os("CARGO_TARGET_DIR").map_or_else(|| root.join("target"), |dir| root.join(dir));
        Self {
            candidate: root.join("lean/.lake/build/bin/layout_worker"),
            oracle: target.join("release/zebra-oracle"),
            target,
            output: None,
            root,
            limits: Limits::default(),
            candidate_timeout: Duration::from_secs(10),
            oracle_timeout: Duration::from_secs(10),
            deadline: None,
            max_logs: 65536,
            worker_counts: Arc::new(std::sync::Mutex::new(std::collections::BTreeMap::new())),
        }
    }

    pub fn output_dir(&self, default: &str) -> PathBuf {
        self.output
            .clone()
            .unwrap_or_else(|| self.root.join("artifacts").join(default))
    }

    pub fn worker_timeout(&self, executable: &Path) -> Duration {
        if executable == self.oracle {
            self.oracle_timeout
        } else {
            self.candidate_timeout
        }
    }
}

pub fn worker_invocations(config: &Config) -> anyhow::Result<u64> {
    let counts = config
        .worker_counts
        .lock()
        .map_err(|_| anyhow::anyhow!("worker accounting lock poisoned"))?;
    Ok(counts.values().map(|count| count.invocations).sum())
}

pub fn supervise(
    config: &Config,
    executable: &Path,
    arguments: &[String],
    output: Option<&Path>,
    output_cap: usize,
    timeout: Duration,
) -> Invocation {
    supervise_at(
        config,
        &config.root,
        executable,
        arguments,
        output,
        output_cap,
        timeout,
    )
}

pub fn supervise_at(
    config: &Config,
    working_directory: &Path,
    executable: &Path,
    arguments: &[String],
    output: Option<&Path>,
    output_cap: usize,
    timeout: Duration,
) -> Invocation {
    let result = supervise_inner(
        config,
        working_directory,
        executable,
        arguments,
        output,
        output_cap,
        timeout,
    );
    let role = if executable.starts_with(config.target.join("harness")) {
        Some("fault-control")
    } else if executable.starts_with(config.root.join("artifacts/replay-workers")) {
        Some("retained-replay")
    } else if executable == config.target.join("release/zebra-oracle") {
        Some("zebra")
    } else if executable.starts_with(config.target.join("mutants")) {
        Some("lean-mutant")
    } else if executable.starts_with(config.root.join("lean/.lake/build/bin/")) {
        if executable
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_control"))
        {
            Some("lean-control")
        } else {
            Some("lean-native")
        }
    } else if executable == config.candidate || executable == config.oracle {
        Some("configured-worker")
    } else {
        None
    };
    if let Some(role) = role {
        let mode = if arguments.first().is_some_and(|arg| arg == "upstream") {
            "fixture-export"
        } else {
            "wire"
        };
        let key = format!("{role}:{}:{mode}", executable.display());
        let mut counts = config
            .worker_counts
            .lock()
            .expect("worker accounting lock poisoned");
        let count = counts.entry(key).or_default();
        count.attempts += 1;
        if result.spawned {
            if count.invocations == 0 {
                count.executable = Some(result.executable.clone());
                count.executable_sha256 = result.executable_sha256.clone();
            } else if count.executable_sha256 != result.executable_sha256 {
                count.changed_identity = true;
            }
            count.invocations += 1;
        }
        if result.success() && result.response.is_some() {
            count.successful_exit_with_response += 1;
        }
    }
    result
}

fn supervise_inner(
    config: &Config,
    working_directory: &Path,
    executable: &Path,
    arguments: &[String],
    output: Option<&Path>,
    output_cap: usize,
    timeout: Duration,
) -> Invocation {
    // Identity I/O is preflight, not part of a saved short process allowance.
    let executable_sha256 = crate::tools::binary_hash(executable);
    let started = Instant::now();
    let requested_deadline = started
        .checked_add(timeout)
        .expect("worker timeout must be representable as an Instant");
    let deadline = config
        .deadline
        .map_or(requested_deadline, |outer| outer.min(requested_deadline));
    let timeout = deadline.saturating_duration_since(started);
    let mut result = Invocation {
        executable: executable.to_string_lossy().into_owned(),
        executable_sha256,
        arguments: arguments.to_vec(),
        exit_code: None,
        signal: None,
        elapsed_ms: 0.0,
        spawned: false,
        spawn_ms: 0.0,
        timeout,
        stdout: Vec::new(),
        stderr: Vec::new(),
        response: None,
        failure: None,
        detail: None,
        cleanup_handoff: None,
    };
    if timeout.is_zero() || Instant::now() >= deadline {
        result.failure = Some(FailureClass::WorkerTimeout);
        result.detail = Some("worker deadline expired before process start".into());
        return result;
    }
    let mut command = Command::new(executable);
    command
        .args(arguments)
        .current_dir(working_directory)
        .env("CARGO_NET_OFFLINE", "true");
    let spawning = Instant::now();
    let mut child = match BoundedChild::spawn(
        &mut command,
        deadline,
        CaptureLimits::combined(config.max_logs),
    ) {
        Ok(child) => child,
        Err(error) => {
            result.failure = Some(if error.is_timeout() {
                FailureClass::WorkerTimeout
            } else {
                FailureClass::CandidateFailure
            });
            result.detail = Some(error.detail());
            result.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
            return result;
        }
    };
    result.spawned = true;
    result.spawn_ms = spawning.elapsed().as_secs_f64() * 1000.0;
    child.close_stdin();
    loop {
        match child.observe() {
            Ok(()) => {}
            Err(LifecycleError::OutputLimit(_)) if result.failure.is_none() => {
                result.failure = Some(FailureClass::OutputLimitExceeded);
                result.detail = Some("combined stdout/stderr exceeded capture cap".into());
            }
            Err(error) if result.failure.is_none() => {
                result.failure = Some(if error.is_timeout() {
                    FailureClass::WorkerTimeout
                } else {
                    FailureClass::CandidateFailure
                });
                result.detail = Some(error.detail());
            }
            Err(_) => {}
        }
        if output
            .and_then(|path| path.metadata().ok())
            .is_some_and(|metadata| metadata.len() > output_cap as u64)
            && result.failure.is_none()
        {
            result.failure = Some(FailureClass::ProtocolFailure);
            result.detail = Some("output file exceeded file cap".into());
        }
        if let Some(status) = child.status() {
            result.exit_code = status.code();
            result.signal = status.signal();
            if !status.success() && result.failure.is_none() {
                result.failure = Some(FailureClass::CandidateFailure);
                result.detail = Some(format!("worker exited {status}"));
            }
        }
        if result.failure.is_some() {
            break;
        }
        if child.status().is_some() {
            child.terminate_group();
        }
        if child.status().is_some() {
            child.contain_escaped_descendants();
            if child.capture_closed() && child.escaped_descendants_reaped() {
                break;
            }
        }
        if Instant::now() >= deadline {
            if result.failure.is_none() {
                result.failure = Some(FailureClass::WorkerTimeout);
                result.detail = Some(child.capture_timeout_detail());
            }
            break;
        }
        match child.wait_for_activity(false, "worker capture timed out") {
            Ok(()) => {}
            Err(LifecycleError::OutputLimit(_)) if result.failure.is_none() => {
                result.failure = Some(FailureClass::OutputLimitExceeded);
                result.detail = Some("combined stdout/stderr exceeded capture cap".into());
            }
            Err(error) if error.is_timeout() => {
                if result.failure.is_none() {
                    result.failure = Some(FailureClass::WorkerTimeout);
                    result.detail = Some(child.capture_timeout_detail());
                }
                break;
            }
            Err(error) if result.failure.is_none() => {
                result.failure = Some(FailureClass::CandidateFailure);
                result.detail = Some(error.detail());
            }
            Err(_) => {}
        }
    }
    if result.failure.is_some() {
        if let Err(error) = child.abort() {
            let detail = result.detail.get_or_insert_with(String::new);
            if !detail.is_empty() {
                detail.push_str("; ");
            }
            detail.push_str("bounded cleanup: ");
            detail.push_str(&error.detail());
        }
    }
    let captured = child.into_observation();
    result.stdout = captured.stdout;
    result.stderr = captured.stderr;
    result.exit_code = captured.exit_code.or(result.exit_code);
    result.signal = captured.signal.or(result.signal);
    result.cleanup_handoff = captured.cleanup_handoff;
    if let Some(path) = output {
        if Instant::now() >= deadline {
            if result.failure.is_none() {
                result.failure = Some(FailureClass::WorkerTimeout);
                result.detail = Some("worker deadline expired before response read".into());
            }
        } else if let Ok(mut file) = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW)
            .open(path)
        {
            if !file.metadata().is_ok_and(|metadata| metadata.is_file()) {
                if result.failure.is_none() {
                    result.failure = Some(FailureClass::ProtocolFailure);
                    result.detail = Some(
                        "response must be a regular file, not a FIFO, device or directory".into(),
                    );
                }
            } else {
                let mut bytes = Vec::new();
                let mut buffer = [0u8; 8192];
                let mut timed_out = false;
                let mut read_error = None;
                loop {
                    if Instant::now() >= deadline {
                        timed_out = true;
                        break;
                    }
                    let remaining = output_cap.saturating_add(1).saturating_sub(bytes.len());
                    if remaining == 0 {
                        break;
                    }
                    let chunk = remaining.min(buffer.len());
                    match file.read(&mut buffer[..chunk]) {
                        Ok(0) => break,
                        Ok(read) => bytes.extend_from_slice(&buffer[..read]),
                        Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                        Err(error) => {
                            read_error = Some(error);
                            break;
                        }
                    }
                }
                if timed_out {
                    if result.failure.is_none() {
                        result.failure = Some(FailureClass::WorkerTimeout);
                        result.detail =
                            Some("worker deadline expired while reading response".into());
                    }
                } else if bytes.len() <= output_cap && read_error.is_none() {
                    result.response = Some(bytes);
                } else if let Some(error) = read_error {
                    if result.failure.is_none() {
                        result.failure = Some(FailureClass::ProtocolFailure);
                        result.detail = Some(format!("cannot read output: {error}"));
                    }
                } else if result.failure.is_none() {
                    result.failure = Some(FailureClass::ProtocolFailure);
                    result.detail = Some("output file exceeded file cap".into());
                }
            }
        } else if result.success() {
            result.failure = Some(FailureClass::ProtocolFailure);
            result.detail = Some("successful worker did not create its fresh output".into());
        }
    }
    result.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    result
}

pub fn worker(config: &Config, executable: &Path, request: &[u8]) -> anyhow::Result<Invocation> {
    let temporary = tempfile::Builder::new().prefix("zpoon-worker-").tempdir()?;
    let input = temporary.path().join("request.bin");
    let output = temporary.path().join("response.bin");
    std::fs::write(&input, request)?;
    let args = vec![
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let got = supervise(
        config,
        executable,
        &args,
        Some(&output),
        config.limits.max_file_bytes,
        config.worker_timeout(executable),
    );
    Ok(got)
}

#[cfg(test)]
mod tests {
    use super::*;
    use validation_core::lifecycle::CLEANUP_ALLOWANCE;
    #[cfg(target_os = "linux")]
    use std::thread;
    use std::{
        fs::{self, File},
        io::Read,
        os::{fd::FromRawFd, unix::process::CommandExt},
        process::{Command, Stdio},
        sync::atomic::{AtomicU64, Ordering},
        time::{SystemTime, UNIX_EPOCH},
    };

    static NEXT_HELPER: AtomicU64 = AtomicU64::new(1);

    #[cfg(target_os = "linux")]
    #[test]
    fn early_observation_handoff_reaps_owned_processes() {
        let directory = helper_directory();
        let pid_path = directory.join("escaped.pid");
        let executable = std::env::current_exe().expect("compiled helper");
        let mut command = Command::new(executable);
        command
            .args([
                "--ignored",
                "--exact",
                "process::tests::live_session_escaped_pipe_helper",
                "--nocapture",
            ])
            .current_dir(&directory);
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut child =
            BoundedChild::spawn(&mut command, deadline, CaptureLimits::combined(65_536))
                .expect("start owned helper");
        let direct_pid = child.id();
        let escaped_pid: i32 = loop {
            if let Some(pid) = fs::read_to_string(&pid_path)
                .ok()
                .and_then(|record| record.parse().ok())
            {
                break pid;
            }
            child
                .wait_for_activity(false, "helper readiness timed out")
                .expect("descendant completes its readiness handshake");
        };
        let observation = child.into_observation();
        let handoff = observation
            .cleanup_handoff
            .expect("unfinished ownership transfers");
        let completion_deadline = Instant::now() + Duration::from_secs(2);
        while !handoff.is_complete() && Instant::now() < completion_deadline {
            thread::yield_now();
        }
        assert!(
            handoff.is_complete(),
            "dedicated reaper never completed ownership"
        );
        assert_reaped(direct_pid as i32, "handed-off direct worker");
        assert_reaped(escaped_pid, "handed-off escaped descendant");
        fs::remove_dir_all(directory).expect("remove isolated helper directory");
    }

    #[test]
    fn generic_supervision_reaps_live_session_escape_after_timeout() {
        for _ in 0..3 {
            let directory = helper_directory();
            let pid_path = directory.join("escaped.pid");
            let worker = std::env::current_exe().expect("resolve compiled helper executable");
            let arguments = [
                "--ignored",
                "--exact",
                "process::tests::live_session_escaped_pipe_helper",
                "--nocapture",
            ]
            .map(str::to_owned);
            let timeout = Duration::from_millis(250);
            let config = Config::new(directory.clone());
            let invocation = supervise(&config, &worker, &arguments, None, 0, timeout);
            let pid = read_pid(&pid_path, &invocation);
            #[cfg(target_os = "macos")]
            kill_process(pid);
            fs::remove_dir_all(directory).expect("remove isolated helper directory");

            // The poll and cleanup deadlines do not bound scheduler wakeup
            // or recording the final observation. Still reject a second allowance.
            let observation_slack = Duration::from_millis(100);
            let elapsed = Duration::from_secs_f64(invocation.elapsed_ms / 1000.0);
            assert!(
                elapsed <= timeout + CLEANUP_ALLOWANCE + observation_slack,
                "generic supervisor exceeded operation plus cleanup bound: {elapsed:?}"
            );
            #[cfg(target_os = "linux")]
            {
                assert_eq!(
                    invocation.failure,
                    Some(FailureClass::WorkerTimeout),
                    "live direct worker must time out: {:?}",
                    invocation.detail
                );
                assert_eq!(
                    invocation.signal,
                    Some(libc::SIGKILL),
                    "direct worker was not reaped after cancellation"
                );
                assert!(
                    invocation.cleanup_handoff.is_none(),
                    "completed generic cleanup must not leave an opaque reaper handoff"
                );
                assert_reaped(pid, "escaped generic worker");
            }
            #[cfg(target_os = "macos")]
            {
                assert_eq!(invocation.failure, Some(FailureClass::WorkerTimeout));
                assert!(
                    invocation
                        .detail
                        .as_deref()
                        .is_some_and(|detail| detail.contains(concat!(
                            "bounded cleanup: worker exited but stdout or stderr remained open; ",
                            "Darwin does not contain session-escaped descriptor owners"
                        ))),
                    "Darwin limitation was not explicit: {:?}",
                    invocation.detail
                );
                assert!(
                    invocation.cleanup_handoff.is_some(),
                    "Darwin retained-pipe cleanup must be observable"
                );
            }
        }
    }

    #[test]
    #[ignore = "compiled subprocess fixture, executed by the containment regression"]
    fn live_session_escaped_pipe_helper() {
        let directory = std::env::current_dir().expect("helper working directory");
        assert!(
            directory
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("zpoon-generic-supervisor-")),
            "helper must run only in its isolated containment fixture directory"
        );
        let mut ready = [-1; 2];
        assert_eq!(
            unsafe { libc::pipe(ready.as_mut_ptr()) },
            0,
            "create descendant readiness pipe"
        );
        let mut command = Command::new("sleep");
        command
            .arg("30")
            .stdin(Stdio::null())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit());
        // Only async-signal-safe setup runs between fork and exec.
        unsafe {
            command.pre_exec(move || {
                libc::close(ready[0]);
                if libc::setsid() == -1 {
                    return Err(io::Error::last_os_error());
                }
                let byte = [1_u8];
                let written = libc::write(ready[1], byte.as_ptr().cast(), byte.len());
                libc::close(ready[1]);
                if written == 1 {
                    Ok(())
                } else {
                    Err(io::Error::last_os_error())
                }
            });
        }
        let mut child = command.spawn().expect("spawn session-escaped pipe owner");
        assert_eq!(
            unsafe { libc::close(ready[1]) },
            0,
            "close parent readiness writer"
        );
        let mut ready_reader = unsafe { File::from_raw_fd(ready[0]) };
        let mut byte = [0_u8];
        ready_reader
            .read_exact(&mut byte)
            .expect("session-escaped descendant readiness handshake");
        assert_eq!(byte, [1]);
        fs::write(directory.join("escaped.pid"), child.id().to_string())
            .expect("record ready escaped helper PID");
        child
            .wait()
            .expect("wait for escaped helper if not cancelled");
    }

    fn helper_directory() -> PathBuf {
        let unique = NEXT_HELPER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock is after Unix epoch")
            .as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "zpoon-generic-supervisor-{}-{nanos}-{unique}",
            std::process::id()
        ));
        fs::create_dir(&directory).expect("create helper directory");
        directory
    }

    fn read_pid(path: &Path, invocation: &Invocation) -> i32 {
        fs::read_to_string(path)
            .unwrap_or_else(|error| {
                panic!("ready escaped helper did not record its PID ({error}): {invocation:?}")
            })
            .trim()
            .parse()
            .expect("helper PID is numeric")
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
