use std::{
    fs::File,
    io::Read,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

use offline_native::{
    factory::ContextArithmeticObservation,
    profile::{ConfigurationResponse, RuntimeConfiguration, CONFIGURATION_REQUEST, TARGET_COMPACT},
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use validation_core::lifecycle::{BoundedChild, CaptureLimits};

use super::{file_link, write_new_bytes, write_new_json, Result};

pub(super) fn observe_arithmetic(
    output: &Path,
    executable: &Path,
    observation: &ContextArithmeticObservation,
) -> Result<Value> {
    let source = serde_json::to_value(observation)?;
    let operation = source["operation"]
        .as_str()
        .ok_or("arithmetic operation is absent")?;
    let parent_count = match source["parent_plan"].as_str() {
        Some("empty") => 0,
        Some("newest_only") => 1,
        Some("uniform_median11") => 11,
        _ => return Err("unknown arithmetic parent materialization plan".into()),
    };
    let mut parents = Vec::with_capacity(parent_count);
    for index in 0..parent_count {
        let height = observation
            .candidate_height
            .checked_sub(u32::try_from(index)? + 1)
            .ok_or("arithmetic parent height underflow")?;
        let mut hash = [0_u8; 32];
        hash[..4].copy_from_slice(&height.to_le_bytes());
        let previous_hash = [0_u8; 32];
        parents.push(json!({
            "height": height,
            "time": observation.previous_time,
            "difficulty_bits": TARGET_COMPACT,
            "block_hash": hash,
            "previous_block_hash": previous_hash,
            "nsm_value_balance_zat": observation.parent_nsm_value_balance_zat,
        }));
    }
    let request = json!({
        "schema_version": 1,
        "command": "offline_context_arithmetic",
        "operation": operation,
        "case": observation.name,
        "header": {"time": observation.candidate_time, "difficulty_bits": TARGET_COMPACT},
        "context": {
            "height": observation.candidate_height,
            "received_at": observation.received_at,
            "parents": parents,
            "parent_nsm_value_balance_zat": observation.parent_nsm_value_balance_zat,
            "miner_fees_zat": observation.miner_fees_zat,
        },
    });
    let (expected_value, relation) = expected_arithmetic_value(&source)?;
    let directory = output.join("context-arithmetic").join(observation.name);
    std::fs::create_dir_all(&directory)?;
    let request_path = directory.join("request.json");
    let source_path = directory.join("source.json");
    let stdout_path = directory.join("stdout.bin");
    let stderr_path = directory.join("stderr.bin");
    let process_path = directory.join("process.json");
    write_new_json(&request_path, &request)?;
    write_new_json(&source_path, &source)?;
    let arguments = [request_path.canonicalize()?.to_string_lossy().into_owned()];
    let invocation = supervise(executable, &arguments, &directory, Duration::from_secs(10));
    write_new_bytes(&stdout_path, &invocation.stdout)?;
    write_new_bytes(&stderr_path, &invocation.stderr)?;
    let process = json!({
        "executable": invocation.executable,
        "executable_sha256": invocation.executable_sha256,
        "arguments": invocation.arguments,
        "exit_code": invocation.exit_code,
        "signal": invocation.signal,
        "spawned": invocation.spawned,
        "elapsed_ms": invocation.elapsed_ms,
        "failure": invocation.failure,
        "detail": invocation.detail,
    });
    write_new_json(&process_path, &process)?;
    let response = serde_json::from_slice::<Value>(&invocation.stdout).ok();
    let envelope_matches = response.as_ref().is_some_and(|response| {
        response.as_object().is_some_and(|object| object.len() == 5)
            && response["schema_version"] == 1
            && response["case"] == observation.name
            && response["operation"] == operation
            && response["outcome"] == "ok"
    });
    let value_matches = response
        .as_ref()
        .is_some_and(|response| response["value"] == expected_value);
    let passed = invocation.success() && envelope_matches && value_matches;
    Ok(json!({
        "scope": "direct_arithmetic_not_admission",
        "name": observation.name,
        "operation": operation,
        "source": source,
        "request": request,
        "response": response,
        "relation": relation,
        "expected_value": expected_value,
        "executed": invocation.spawned,
        "passed": passed,
        "checks": {
            "process_completed": invocation.success(),
            "response_envelope_matches": envelope_matches,
            "source_lean_relation_holds": value_matches,
        },
        "files": {
            "source": file_link(output, &source_path)?,
            "request": file_link(output, &request_path)?,
            "stdout": file_link(output, &stdout_path)?,
            "stderr": file_link(output, &stderr_path)?,
            "process": file_link(output, &process_path)?,
        },
    }))
}

pub(super) struct RuntimeConfigurationObservation {
    pub configuration: RuntimeConfiguration,
    pub receipt: Value,
}

/// Executes the protected Lean configuration export before fixture generation.
/// The request and process receipts remain in the runtime output so agreement
/// is independently inspectable from the eventual candidate observations.
pub(super) fn observe_runtime_configuration(
    output: &Path,
    executable: &Path,
) -> Result<RuntimeConfigurationObservation> {
    let directory = output.join("configuration");
    std::fs::create_dir(&directory)?;
    let request = serde_json::to_vec(&CONFIGURATION_REQUEST)?;
    let request_path = directory.join("request.json");
    let stdout_path = directory.join("stdout.bin");
    let stderr_path = directory.join("stderr.bin");
    let process_path = directory.join("process.json");
    let response_path = directory.join("response.json");
    write_new_bytes(&request_path, &request)?;
    let arguments = [request_path.canonicalize()?.to_string_lossy().into_owned()];
    let invocation = supervise(executable, &arguments, &directory, Duration::from_secs(10));
    write_new_bytes(&stdout_path, &invocation.stdout)?;
    write_new_bytes(&stderr_path, &invocation.stderr)?;
    write_new_json(
        &process_path,
        &json!({
            "executable": invocation.executable,
            "executable_sha256": invocation.executable_sha256,
            "arguments": invocation.arguments,
            "exit_code": invocation.exit_code,
            "signal": invocation.signal,
            "spawned": invocation.spawned,
            "elapsed_ms": invocation.elapsed_ms,
            "failure": invocation.failure,
            "detail": invocation.detail,
        }),
    )?;
    if !invocation.success() {
        return Err(format!("offline runtime configuration probe failed: {:?}", invocation.detail).into());
    }
    let response: ConfigurationResponse = serde_json::from_slice(&invocation.stdout)
        .map_err(|error| format!("decoding offline runtime configuration probe: {error}"))?;
    if !response.matches_request() {
        return Err("offline runtime configuration probe returned an invalid envelope".into());
    }
    write_new_bytes(&response_path, &invocation.stdout)?;
    let receipt = json!({
        "executed": invocation.spawned,
        "passed": true,
        "request": CONFIGURATION_REQUEST,
        "response": response,
        "files": {
            "request": file_link(output, &request_path)?,
            "stdout": file_link(output, &stdout_path)?,
            "stderr": file_link(output, &stderr_path)?,
            "process": file_link(output, &process_path)?,
            "response": file_link(output, &response_path)?,
        },
    });
    Ok(RuntimeConfigurationObservation {
        configuration: response.configuration,
        receipt,
    })
}

fn expected_arithmetic_value(source: &Value) -> Result<(Value, &'static str)> {
    let scalar = &source["source_value"];
    match source["operation"].as_str() {
        Some("minimum_difficulty") => {
            let value = scalar["value"]
                .as_bool()
                .ok_or("source minimum-difficulty result is not Boolean")?;
            Ok((
                json!({"minimum_difficulty": value}),
                "actual_source_function_equality",
            ))
        }
        Some("time_accepted") => {
            let activated = scalar["value"]
                .as_bool()
                .ok_or("source MTP activation result is not Boolean")?;
            let time = source["candidate_time"]
                .as_u64()
                .ok_or("candidate time is absent")?;
            let median = source["previous_time"]
                .as_u64()
                .ok_or("source median is absent")?;
            let received = source["received_at"]
                .as_u64()
                .ok_or("received time is absent")?;
            let threshold = u64::try_from(
                source["source_threshold_seconds"]
                    .as_i64()
                    .ok_or("source maximum-MTP threshold is absent")?,
            )?;
            let expected = median < time
                && (!activated || u128::from(time) <= u128::from(median) + u128::from(threshold))
                && u128::from(time) <= u128::from(received) + 7_200;
            if source["expected_lean_boolean"].as_bool() != Some(expected) {
                return Err("declared MTP boundary differs from actual source activation/threshold arithmetic".into());
            }
            Ok((
                json!({"time_accepted": expected}),
                "source_activation_and_bound_imply_lean_time_result",
            ))
        }
        Some("subsidy") => {
            let subsidy = scalar["block_subsidy_zat"]
                .as_u64()
                .ok_or("source subsidy is absent")?;
            let contribution = scalar["nsm_fee_contribution_zat"]
                .as_u64()
                .ok_or("source NSM fee contribution is absent")?;
            let after = u64::try_from(
                scalar["nsm_after_zat"]
                    .as_i64()
                    .ok_or("source NSM result is absent")?,
            )?;
            Ok((
                json!({
                    "block_subsidy_zat": subsidy,
                    "nsm_fee_contribution_zat": contribution,
                    "nsm_after_zat": after,
                }),
                "actual_source_function_equality",
            ))
        }
        _ => Err("unknown direct arithmetic operation".into()),
    }
}

struct ProbeInvocation {
    executable: String,
    executable_sha256: Option<String>,
    arguments: Vec<String>,
    exit_code: Option<i32>,
    signal: Option<i32>,
    elapsed_ms: f64,
    spawned: bool,
    failure: Option<String>,
    detail: Option<String>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

impl ProbeInvocation {
    fn success(&self) -> bool {
        self.failure.is_none() && self.exit_code == Some(0) && self.signal.is_none()
    }
}

fn supervise(executable: &Path, arguments: &[String], cwd: &Path, timeout: Duration) -> ProbeInvocation {
    const OUTPUT_LIMIT: usize = 1_048_576;

    let started = Instant::now();
    let mut result = ProbeInvocation {
        executable: executable.display().to_string(),
        executable_sha256: executable_sha256(executable),
        arguments: arguments.to_vec(),
        exit_code: None,
        signal: None,
        elapsed_ms: 0.0,
        spawned: false,
        failure: None,
        detail: None,
        stdout: Vec::new(),
        stderr: Vec::new(),
    };
    let Some(deadline) = started.checked_add(timeout) else {
        result.failure = Some("timeout_overflow".into());
        result.detail = Some("direct arithmetic timeout cannot be represented".into());
        return result;
    };
    let mut command = Command::new(executable);
    command.args(arguments).current_dir(cwd);
    let mut child = match BoundedChild::spawn(&mut command, deadline, CaptureLimits::combined(OUTPUT_LIMIT)) {
        Ok(child) => child,
        Err(error) => {
            result.failure = Some("spawn_failed".into());
            result.detail = Some(error.detail());
            result.elapsed_ms = started.elapsed().as_secs_f64() * 1_000.0;
            return result;
        }
    };
    result.spawned = true;
    child.close_stdin();
    loop {
        match child.observe() {
            Ok(()) => {}
            Err(error) => {
                result.failure = Some("capture_failed".into());
                result.detail = Some(error.detail());
                let _ = child.abort();
                break;
            }
        }
        if child.status().is_some() {
            child.terminate_group();
            child.contain_escaped_descendants();
            if child.capture_closed() && child.escaped_descendants_reaped() {
                break;
            }
        }
        if Instant::now() >= deadline {
            result.failure = Some("timeout".into());
            result.detail = Some(child.capture_timeout_detail());
            let _ = child.abort();
            break;
        }
        if let Err(error) = child.wait_for_activity(false, "direct arithmetic response timed out") {
            result.failure = Some(if error.is_timeout() {
                "timeout".into()
            } else {
                "capture_failed".into()
            });
            result.detail = Some(error.detail());
            let _ = child.abort();
            break;
        }
    }
    let captured = child.into_observation();
    result.exit_code = captured.exit_code;
    result.signal = captured.signal;
    result.stdout = captured.stdout;
    result.stderr = captured.stderr;
    if result.failure.is_none() && (result.exit_code != Some(0) || result.signal.is_some()) {
        result.failure = Some("nonzero_exit".into());
        result.detail = Some("direct arithmetic probe exited unsuccessfully".into());
    }
    result.elapsed_ms = started.elapsed().as_secs_f64() * 1_000.0;
    result
}

fn executable_sha256(path: &Path) -> Option<String> {
    let mut file = File::open(path).ok()?;
    let mut digest = Sha256::new();
    let mut buffer = [0u8; 65_536];
    loop {
        let bytes = file.read(&mut buffer).ok()?;
        if bytes == 0 {
            return Some(hex::encode(digest.finalize()));
        }
        digest.update(&buffer[..bytes]);
    }
}
