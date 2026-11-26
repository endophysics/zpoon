use crate::{
    process::{self, Config, FailureClass, Invocation},
    report::Control,
};
use anyhow::{ensure, Context, Result};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use validation_core::{
    decode_block, decode_request, decode_response, encode_block, encode_request, encode_response,
    is_null_prevout, specification, BlockView, Limits, Prevout, Request, RequestRecord, Response,
    ResponseRecord, RuleResult, TransactionView, NULL_PREVOUT_INDEX, OPERATION_COINBASE_LAYOUT,
    OPERATION_ECHO,
};

const SMOKE_BUDGET: Duration = Duration::from_secs(10);
const EXTENDED_BUDGET: Duration = Duration::from_secs(15 * 60);
const MAX_WORKER_TIMEOUT: Duration = Duration::from_secs(10);
const FUZZ_COMPILATION_ALLOWANCE: Duration = Duration::from_secs(5 * 60);
const FUZZ_TOOLCHAIN: &str = "nightly-2026-10-06";
const FUZZ_VERSION: &str = "0.13.1";
const PROTOCOL_PREFIX: &[u8] = b"BZC_PROTOCOL:";
const NATIVE_CASES_PER_SEED: usize = 32;

#[derive(Clone, Copy, serde::Serialize)]
struct NativeGeneration {
    seed: u64,
    case_index: u32,
    mutation_round: u32,
}

#[derive(Default)]
struct NativeStats {
    executed: u64,
    passing: u64,
    failures: u64,
    expired: bool,
}

impl NativeStats {
    fn passed(&self) -> bool {
        !self.expired && self.executed > 0 && self.executed == self.passing && self.failures == 0
    }
}

/// Runs coverage-guided Rust parser fuzzing and bounded black-box Lean worker protocol fuzzing.
///
/// The Rust targets are libFuzzer-instrumented. The actual native Lean worker is deliberately
/// reported separately: launching it from a Rust libFuzzer target does not expose generated Lean
/// grammar coverage to libFuzzer.
pub fn run(config: &Config, extended: bool) -> Result<Vec<Control>> {
    materialize_seed_corpus(config).context("materializing reviewed fuzz seed corpus")?;

    let budget = if extended {
        EXTENDED_BUDGET
    } else {
        SMOKE_BUDGET
    };
    let mut controls = Vec::with_capacity(5);
    controls.push(check_fuzz_toolchain(config));
    controls.push(run_coverage_target(config, "request_codec", budget)?);
    controls.push(run_coverage_target(config, "response_codec", budget)?);
    controls.extend(run_native_driver(config, extended)?);
    Ok(controls)
}

fn check_fuzz_toolchain(config: &Config) -> Control {
    let started = Instant::now();
    let invocation = process::supervise(
        config,
        Path::new("cargo"),
        &[
            format!("+{FUZZ_TOOLCHAIN}"),
            "fuzz".to_owned(),
            "--version".to_owned(),
        ],
        None,
        0,
        Duration::from_secs(30),
    );
    let output = combined_logs(&invocation);
    let passed = invocation.success()
        && String::from_utf8_lossy(&output).contains(&format!("cargo-fuzz {FUZZ_VERSION}"));
    let mut control = Control::new(
        "fuzz/toolchain",
        passed,
        1,
        format!(
            "required cargo-fuzz {FUZZ_VERSION} on {FUZZ_TOOLCHAIN}; {}",
            invocation_evidence(&invocation)
        ),
    );
    control.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    control
}

fn run_coverage_target(config: &Config, target: &str, budget: Duration) -> Result<Control> {
    let started = Instant::now();
    let artifact_directory = config.root.join("fuzz").join("artifacts").join(target);
    fs::create_dir_all(&artifact_directory).with_context(|| {
        format!(
            "creating libFuzzer artifact directory {}",
            artifact_directory.display()
        )
    })?;
    let artifact_prefix = format!("{}/", artifact_directory.to_string_lossy());
    let invocation = process::supervise(
        config,
        Path::new("cargo"),
        &[
            format!("+{FUZZ_TOOLCHAIN}"),
            "fuzz".to_owned(),
            "run".to_owned(),
            target.to_owned(),
            "--".to_owned(),
            format!("-max_total_time={}", budget.as_secs()),
            "-timeout=10".to_owned(),
            "-print_final_stats=1".to_owned(),
            "-verbosity=0".to_owned(),
            format!("-max_len={}", config.limits.max_file_bytes + 1),
            format!("-artifact_prefix={artifact_prefix}"),
        ],
        None,
        0,
        budget + FUZZ_COMPILATION_ALLOWANCE,
    );
    save_coverage_evidence(config, target, &artifact_directory, &invocation)?;
    let executed = libfuzzer_input_count(&invocation);
    let mut control = Control::new(
        format!("fuzz/rust/{target}"),
        invocation.success() && executed > 0,
        executed,
        format!(
            "libFuzzer executed {executed} Rust parser inputs with coverage guidance; native Lean grammar is not invoked or instrumented here; {}",
            invocation_evidence(&invocation)
        ),
    );
    control.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    Ok(control)
}

fn save_coverage_evidence(
    config: &Config,
    target: &str,
    artifacts: &Path,
    invocation: &Invocation,
) -> Result<()> {
    let output = config.root.join("artifacts/fuzz-rust").join(target);
    fs::create_dir_all(&output)?;
    fs::write(
        output.join("invocation.json"),
        serde_json::to_vec_pretty(invocation)?,
    )?;
    fs::write(output.join("stdout.bin"), &invocation.stdout)?;
    fs::write(output.join("stderr.bin"), &invocation.stderr)?;
    if invocation.success() {
        return Ok(());
    }
    for entry in fs::read_dir(artifacts)? {
        let entry = entry?;
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if !entry.file_type()?.is_file()
            || !["crash-", "timeout-", "leak-", "oom-"]
                .iter()
                .any(|prefix| name.starts_with(prefix))
        {
            continue;
        }
        ensure!(
            entry.metadata()?.len() <= (config.limits.max_file_bytes + 1) as u64,
            "fuzzer artifact exceeds its configured max_len"
        );
        let bytes = fs::read(entry.path())?;
        let digest = hash_bytes(&bytes);
        let directory = output.join(&digest);
        fs::create_dir_all(&directory)?;
        let saved = directory.join("case.json");
        if saved.exists() {
            continue;
        }
        fs::write(directory.join("input.bin"), &bytes)?;
        fs::write(
            &saved,
            serde_json::to_vec_pretty(&json!({
                "schema_version": 2, "fuzz_target": target,
                "raw_input_hex": hex::encode(&bytes), "input_sha256": digest,
                "failure_class": FailureClass::ProtocolFailure,
                "invocation": invocation, "identities": crate::tools::identities(&config.root),
                "replay_command": format!("cargo xtask layout-replay --output FRESH_DIRECTORY --case {}", saved.display()),
                "scope": "coverage-guided Rust parser failure, not a Lean semantic result"
            }))?,
        )?;
    }
    Ok(())
}

fn run_native_driver(config: &Config, extended: bool) -> Result<Vec<Control>> {
    let started = Instant::now();
    let budget = if extended {
        EXTENDED_BUDGET
    } else {
        SMOKE_BUDGET
    };
    let iteration_deadline = started + budget;
    // Stop generating at the target budget; allow the final worker its bounded deadline.
    let completion_deadline = iteration_deadline + MAX_WORKER_TIMEOUT;
    let mut worker_config = config.clone();
    worker_config.candidate_timeout = config.candidate_timeout.min(MAX_WORKER_TIMEOUT);
    worker_config.deadline = Some(config.deadline.map_or(completion_deadline, |inherited| {
        inherited.min(completion_deadline)
    }));

    let valid_requests = valid_requests(&worker_config.limits, 8)?;
    let malformed_requests = malformed_requests(&worker_config.limits)?;
    let mut valid = NativeStats::default();
    let mut malformed = NativeStats::default();
    for request in &valid_requests {
        check_valid_request(config, &worker_config, request, None, &mut valid)?;
    }
    for request in &malformed_requests {
        check_malformed_request(config, &worker_config, request, None, &mut malformed)?;
    }

    let mut generated_valid = 0u64;
    let mut generated_malformed = 0u64;
    if valid.failures == 0 && malformed.failures == 0 {
        let limits = &worker_config.limits;
        let mut cases = validation_core::generated_cases(NATIVE_CASES_PER_SEED);
        cases.retain(|case| {
            let transactions = &case.block.transactions;
            let inputs: usize = transactions
                .iter()
                .map(|tx| tx.transparent_inputs.len())
                .sum();
            transactions.len() <= limits.max_transactions
                && inputs <= limits.max_total_inputs
                && transactions.iter().all(|tx| tx.transparent_inputs.len() <= limits.max_inputs)
                // One envelope header, one record header, and the counted block payload.
                && 48 + 8 + 4 + transactions.len() * 4 + inputs * 36 <= limits.max_file_bytes
        });
        ensure!(
            !cases.is_empty(),
            "native fuzz limits admit no generated grammar case"
        );
        let mut round = 0u32;
        while Instant::now() < iteration_deadline && valid.failures == 0 && malformed.failures == 0
        {
            if worker_config
                .deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
            {
                valid.expired = true;
                malformed.expired = true;
                break;
            }
            let position = round as usize % cases.len();
            let case = &mut cases[position];
            let generation = NativeGeneration {
                seed: case.seed.context("generated grammar case lacks its seed")?,
                case_index: case
                    .case_index
                    .context("generated grammar case lacks its index")?,
                mutation_round: round,
            };
            mutate_non_null_prevouts(&mut case.block, round as usize);
            let payload = encode_block(&case.block, limits)?;
            let mut request = encode_request(
                OPERATION_COINBASE_LAYOUT,
                &[RequestRecord { id: round, payload }],
                limits,
            )?;
            request[12..20].copy_from_slice(&u64::from(round).to_le_bytes());
            check_valid_request(
                config,
                &worker_config,
                &request,
                Some(generation),
                &mut valid,
            )?;
            generated_valid += 1;
            if valid.failures != 0 || Instant::now() >= iteration_deadline {
                break;
            }
            mutate_envelope(&mut request, round);
            check_malformed_request(
                config,
                &worker_config,
                &request,
                Some(generation),
                &mut malformed,
            )?;
            generated_malformed += 1;
            round = round.wrapping_add(1);
        }
    }
    if worker_config
        .deadline
        .is_some_and(|deadline| Instant::now() > deadline)
    {
        valid.expired = true;
        malformed.expired = true;
    }
    let budget_completed = started.elapsed() >= budget;
    let mut valid_control = Control::new(
        "fuzz/native/grammar",
        valid.passed() && budget_completed && generated_valid > 0,
        valid.executed,
        format!(
            "{} successful of {} actual native Lean op1 inputs; {generated_valid} generated after the seed prelude; shared native driver budget={}s, completed={budget_completed}; Lean grammar is un-instrumented black-box execution{}",
            valid.passing,
            valid.executed,
            budget.as_secs(),
            if valid.expired { "; total fuzz-driver deadline expired" } else { "" },
        ),
    );
    valid_control.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    let mut malformed_control = Control::new(
        "fuzz/native/protocol-mutations",
        malformed.passed() && budget_completed && generated_malformed > 0,
        malformed.executed,
        format!(
            "{} successful designated protocol rejections of {} actual malformed Lean inputs; {generated_malformed} generated mutations after the seed prelude; required exit=2 and BZC_PROTOCOL: prefix; shared native driver budget={}s, completed={budget_completed}{}",
            malformed.passing,
            malformed.executed,
            budget.as_secs(),
            if malformed.expired { "; total fuzz-driver deadline expired" } else { "" },
        ),
    );
    malformed_control.elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    Ok(vec![valid_control, malformed_control])
}

fn mutate_envelope(request: &mut Vec<u8>, round: u32) {
    match round % 7 {
        0 => request[0] ^= 0xff,
        1 => put_u32(request, 4, 2 + (round & 0xffff)),
        2 => put_u32(request, 8, 0xffff_0000 | (round & 0xffff)),
        3 => {
            let retained = round as usize % request.len();
            request.truncate(retained);
        }
        4 => request.push(round.to_le_bytes()[0]),
        5 => put_u32(request, 44, 0),
        _ => put_u32(request, 52, u32::MAX),
    }
}

fn check_valid_request(
    original_config: &Config,
    worker_config: &Config,
    request: &[u8],
    generation: Option<NativeGeneration>,
    stats: &mut NativeStats,
) -> Result<()> {
    let expected = decode_request(request, &worker_config.limits)
        .context("generated valid native fuzz request did not decode")?;
    let invocation = process::worker(worker_config, &worker_config.candidate, request)
        .context("writing or supervising generated native fuzz request")?;
    if worker_executed(&invocation) {
        stats.executed += 1;
    }

    let outcome = if !invocation.success() {
        Err(invocation.failure.unwrap_or(FailureClass::CandidateFailure))
    } else {
        match invocation.response.as_deref() {
            Some(response_bytes) => {
                match decode_response(response_bytes, &expected, &worker_config.limits) {
                    Ok(response) => {
                        validate_rule_response(&expected, &response, &worker_config.limits)
                            .map_err(|_| FailureClass::ResultMismatch)
                    }
                    Err(_) => Err(FailureClass::ProtocolFailure),
                }
            }
            None => Err(FailureClass::ProtocolFailure),
        }
    };

    match outcome {
        Ok(()) => stats.passing += 1,
        Err(failure) => {
            stats.failures += 1;
            save_failure(
                original_config,
                request,
                false,
                failure,
                generation,
                "fuzz/native/grammar",
                &invocation,
            )?;
        }
    }
    Ok(())
}

fn check_malformed_request(
    original_config: &Config,
    worker_config: &Config,
    request: &[u8],
    generation: Option<NativeGeneration>,
    stats: &mut NativeStats,
) -> Result<()> {
    let invocation = process::worker(worker_config, &worker_config.candidate, request)
        .context("writing or supervising malformed native fuzz request")?;
    if worker_executed(&invocation) {
        stats.executed += 1;
    }

    if designated_protocol_error(&invocation) {
        stats.passing += 1;
        return Ok(());
    }

    stats.failures += 1;
    let failure = malformed_failure_class(&invocation);
    save_failure(
        original_config,
        request,
        true,
        failure,
        generation,
        "fuzz/native/protocol-mutations",
        &invocation,
    )?;
    Ok(())
}

fn validate_rule_response(
    request: &Request,
    response: &Response,
    limits: &Limits,
) -> std::result::Result<(), ()> {
    if request.operation != OPERATION_COINBASE_LAYOUT
        || response.operation != request.operation
        || response.digest != request.digest
        || response.records.len() != request.records.len()
    {
        return Err(());
    }

    for (request_record, response_record) in request.records.iter().zip(&response.records) {
        if request_record.id != response_record.id || !response_record.output.is_empty() {
            return Err(());
        }
        let block = decode_block(&request_record.payload, limits).map_err(|_| ())?;
        if response_record.result_code != specification(&block).as_u32() {
            return Err(());
        }
    }
    Ok(())
}

fn designated_protocol_error(invocation: &Invocation) -> bool {
    invocation.exit_code == Some(2)
        && invocation.signal.is_none()
        && !matches!(
            invocation.failure,
            Some(
                FailureClass::WorkerTimeout
                    | FailureClass::OutputLimitExceeded
                    | FailureClass::ProtocolFailure
            )
        )
        && has_protocol_prefix(&combined_logs(invocation))
}

fn has_protocol_prefix(logs: &[u8]) -> bool {
    logs.split(|byte| *byte == b'\n' || *byte == b'\r')
        .any(|line| line.starts_with(PROTOCOL_PREFIX))
}

fn malformed_failure_class(invocation: &Invocation) -> FailureClass {
    match invocation.failure {
        Some(FailureClass::WorkerTimeout) => FailureClass::WorkerTimeout,
        Some(FailureClass::OutputLimitExceeded) => FailureClass::OutputLimitExceeded,
        _ if invocation.signal.is_some() || invocation.exit_code.is_none() => {
            FailureClass::CandidateFailure
        }
        _ => FailureClass::ProtocolFailure,
    }
}

fn worker_executed(invocation: &Invocation) -> bool {
    invocation.spawned
}

fn valid_requests(limits: &Limits, count: usize) -> Result<Vec<Vec<u8>>> {
    let blocks = grammar_blocks(limits);
    let mut requests = Vec::with_capacity(count + 1);
    for index in 0..count {
        let id = u32::try_from(index + 1).expect("bounded fuzz request count fits u32");
        let mut block = blocks[index % blocks.len()].clone();
        mutate_non_null_prevouts(&mut block, index);
        let payload = encode_block(&block, limits).context("encoding generated grammar block")?;
        requests.push(
            encode_request(
                OPERATION_COINBASE_LAYOUT,
                &[RequestRecord { id, payload }],
                limits,
            )
            .context("encoding generated grammar request")?,
        );
    }
    if let Some(first) = requests.first() {
        let mut opaque_digest = first.clone();
        opaque_digest[12] ^= 1;
        requests.push(opaque_digest);
    }
    Ok(requests)
}

fn grammar_blocks(limits: &Limits) -> Vec<BlockView> {
    let null = null_prevout();
    let ordinary = ordinary_prevout(1);
    let mut blocks = vec![
        BlockView {
            transactions: Vec::new(),
        },
        BlockView {
            transactions: vec![TransactionView {
                transparent_inputs: vec![null.clone()],
            }],
        },
        BlockView {
            transactions: vec![TransactionView {
                transparent_inputs: vec![ordinary.clone()],
            }],
        },
    ];

    if limits.max_inputs >= 2 {
        blocks.push(BlockView {
            transactions: vec![TransactionView {
                transparent_inputs: vec![null.clone(), ordinary.clone()],
            }],
        });
    }
    if limits.max_transactions >= 2 {
        blocks.push(BlockView {
            transactions: vec![
                TransactionView {
                    transparent_inputs: vec![null.clone()],
                },
                TransactionView {
                    transparent_inputs: vec![ordinary.clone()],
                },
            ],
        });
        blocks.push(BlockView {
            transactions: vec![
                TransactionView {
                    transparent_inputs: vec![null.clone()],
                },
                TransactionView {
                    transparent_inputs: vec![null.clone()],
                },
            ],
        });
        blocks.push(BlockView {
            transactions: vec![
                TransactionView {
                    transparent_inputs: vec![null.clone()],
                },
                TransactionView {
                    transparent_inputs: Vec::new(),
                },
            ],
        });
        if limits.max_inputs >= 2 {
            blocks.push(BlockView {
                transactions: vec![
                    TransactionView {
                        transparent_inputs: vec![null],
                    },
                    TransactionView {
                        transparent_inputs: vec![ordinary, null_prevout()],
                    },
                ],
            });
        }
    }
    blocks
}

fn mutate_non_null_prevouts(block: &mut BlockView, index: usize) {
    let marker = u8::try_from(index % 255 + 1).expect("reduced grammar marker fits u8");
    let output_index = match index % 4 {
        0 => 0,
        1 => 1,
        2 => u32::MAX - 1,
        _ => u32::MAX / 2,
    };
    for transaction in &mut block.transactions {
        for prevout in &mut transaction.transparent_inputs {
            if !is_null_prevout(prevout) {
                prevout.hash_bytes[0] = marker;
                prevout.hash_bytes[31] = marker.rotate_left(1);
                prevout.output_index = output_index;
            }
        }
    }
}

fn malformed_requests(limits: &Limits) -> Result<Vec<Vec<u8>>> {
    let payload = encode_block(
        &BlockView {
            transactions: Vec::new(),
        },
        limits,
    )?;
    let valid = encode_request(
        OPERATION_COINBASE_LAYOUT,
        &[RequestRecord { id: 1, payload }],
        limits,
    )?;
    let mut malformed = Vec::with_capacity(10);

    malformed.push(Vec::new());
    malformed.push(b"BZCQ".to_vec());

    let mut bad_magic = valid.clone();
    bad_magic[0] = b'X';
    malformed.push(bad_magic);

    let mut bad_version = valid.clone();
    put_u32(&mut bad_version, 4, 2);
    malformed.push(bad_version);

    let mut bad_operation = valid.clone();
    put_u32(&mut bad_operation, 8, 99);
    malformed.push(bad_operation);

    let mut zero_records = valid.clone();
    put_u32(&mut zero_records, 44, 0);
    malformed.push(zero_records);

    let mut oversized_payload = valid.clone();
    put_u32(&mut oversized_payload, 52, u32::MAX);
    malformed.push(oversized_payload);

    let mut truncated = valid.clone();
    truncated.pop();
    malformed.push(truncated);

    let mut trailing = valid;
    trailing.push(0);
    malformed.push(trailing);

    if limits.max_cases >= 2 {
        let block = encode_block(
            &BlockView {
                transactions: Vec::new(),
            },
            limits,
        )?;
        let duplicate = encode_request(
            OPERATION_COINBASE_LAYOUT,
            &[
                RequestRecord {
                    id: 1,
                    payload: block.clone(),
                },
                RequestRecord {
                    id: 2,
                    payload: block,
                },
            ],
            limits,
        )?;
        let second_id = 48 + 8 + 4;
        let mut duplicate_ids = duplicate;
        put_u32(&mut duplicate_ids, second_id, 1);
        malformed.push(duplicate_ids);
    }

    Ok(malformed)
}

fn null_prevout() -> Prevout {
    Prevout {
        hash_bytes: [0; 32],
        output_index: NULL_PREVOUT_INDEX,
    }
}

fn ordinary_prevout(marker: u8) -> Prevout {
    let mut hash_bytes = [0; 32];
    hash_bytes[0] = marker;
    Prevout {
        hash_bytes,
        output_index: marker.into(),
    }
}

fn put_u32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn materialize_seed_corpus(config: &Config) -> Result<()> {
    let limits = Limits::default();
    let request_dir = config.root.join("fuzz/corpus/request_codec");
    let response_dir = config.root.join("fuzz/corpus/response_codec");
    fs::create_dir_all(&request_dir)?;
    fs::create_dir_all(&response_dir)?;

    let echo_request = request_from_records(
        OPERATION_ECHO,
        vec![RequestRecord {
            id: 7,
            payload: vec![0x00, 0x7f, 0x80, 0xff],
        }],
        &limits,
    )?;
    let rule_request = request_from_records(
        OPERATION_COINBASE_LAYOUT,
        vec![RequestRecord {
            id: 11,
            payload: encode_block(
                &BlockView {
                    transactions: Vec::new(),
                },
                &limits,
            )?,
        }],
        &limits,
    )?;

    write_seed_if_missing(
        &request_dir.join("reviewed-echo.bin"),
        &encode_request(OPERATION_ECHO, &echo_request.records, &limits)?,
    )?;
    write_seed_if_missing(
        &request_dir.join("reviewed-coinbase-layout.bin"),
        &encode_request(OPERATION_COINBASE_LAYOUT, &rule_request.records, &limits)?,
    )?;
    let oversized_bytes = limits
        .max_file_bytes
        .checked_add(1)
        .context("default fuzz boundary seed length overflowed")?;
    write_zero_seed_if_missing(
        &request_dir.join("reviewed-over-file-limit.bin"),
        &[],
        oversized_bytes,
    )?;

    let echo_response = encode_response(
        &echo_request,
        &[ResponseRecord {
            id: 7,
            result_code: RuleResult::Pass.as_u32(),
            output: vec![0x00, 0x7f, 0x80, 0xff],
        }],
        &limits,
    )?;
    let rule_response = encode_response(
        &rule_request,
        &[ResponseRecord {
            id: 11,
            result_code: RuleResult::NoTransactions.as_u32(),
            output: Vec::new(),
        }],
        &limits,
    )?;
    let mut echo_seed = vec![0];
    echo_seed.extend_from_slice(&echo_response);
    let mut rule_seed = vec![1];
    rule_seed.extend_from_slice(&rule_response);
    write_seed_if_missing(&response_dir.join("reviewed-echo.bin"), &echo_seed)?;
    write_seed_if_missing(
        &response_dir.join("reviewed-coinbase-layout.bin"),
        &rule_seed,
    )?;
    write_zero_seed_if_missing(
        &response_dir.join("reviewed-over-file-limit.bin"),
        &[0],
        oversized_bytes,
    )?;

    Ok(())
}

fn request_from_records(
    operation: u32,
    records: Vec<RequestRecord>,
    limits: &Limits,
) -> Result<Request> {
    let wire = encode_request(operation, &records, limits)?;
    Ok(decode_request(&wire, limits)?)
}

fn write_seed_if_missing(path: &Path, bytes: &[u8]) -> Result<()> {
    if !path.exists() {
        fs::write(path, bytes)
            .with_context(|| format!("writing reviewed fuzz seed {}", path.display()))?;
    }
    Ok(())
}

fn write_zero_seed_if_missing(path: &Path, prefix: &[u8], zero_bytes: usize) -> Result<()> {
    if path.exists() {
        return Ok(());
    }
    let total_bytes = prefix
        .len()
        .checked_add(zero_bytes)
        .context("fuzz boundary seed length overflowed")?;
    let mut bytes = Vec::with_capacity(total_bytes);
    bytes.extend_from_slice(prefix);
    bytes.resize(total_bytes, 0);
    fs::write(path, bytes)
        .with_context(|| format!("writing reviewed fuzz boundary seed {}", path.display()))?;
    Ok(())
}

fn save_failure(
    config: &Config,
    request: &[u8],
    expected_protocol_error: bool,
    expected_failure: FailureClass,
    generation: Option<NativeGeneration>,
    suite: &str,
    invocation: &Invocation,
) -> Result<PathBuf> {
    let request_hash = hash_bytes(request);
    let directory = config.root.join("artifacts/fuzz-failures").join(format!(
        "{suite}-lean-native-{}-{}",
        failure_name(expected_failure),
        &request_hash[..16],
    ));
    fs::create_dir_all(&directory)
        .with_context(|| format!("creating fuzz failure directory {}", directory.display()))?;
    fs::write(directory.join("request.bin"), request)?;
    if let Some(response) = &invocation.response {
        fs::write(directory.join("response.bin"), response)?;
    }
    fs::write(directory.join("stdout.log"), &invocation.stdout)?;
    fs::write(directory.join("stderr.log"), &invocation.stderr)?;

    let mut cases = Vec::new();
    let mut candidate_results = Vec::new();
    if let Ok(envelope) = decode_request(request, &config.limits) {
        if let Some(bytes) = &invocation.response {
            if let Ok(response) = decode_response(bytes, &envelope, &config.limits) {
                candidate_results = response
                    .records
                    .iter()
                    .map(|record| RuleResult::try_from(record.result_code))
                    .collect::<std::result::Result<_, _>>()
                    .unwrap_or_default();
            }
        }
        if !expected_protocol_error && envelope.operation == OPERATION_COINBASE_LAYOUT {
            for record in envelope.records {
                let block = decode_block(&record.payload, &config.limits)?;
                cases.push(validation_core::Case {
                    id: record.id,
                    suite: suite.to_owned(),
                    expected: specification(&block),
                    block,
                    seed: generation.map(|state| state.seed),
                    case_index: generation.map(|state| state.case_index).or(Some(record.id)),
                });
            }
        }
    }
    let replay = crate::compare::Bundle {
        schema_version: 2,
        check: "coinbase_layout_v1".to_owned(),
        wire_request_hex: hex::encode(request),
        expected_protocol_error,
        execution: crate::compare::SavedExecution::capture(config, None, Some(invocation))?,
        failure_class: expected_failure,
        detail: invocation_evidence(invocation),
        suite: suite.to_owned(),
        expected: cases.iter().map(|case| case.expected).collect(),
        zebra: Vec::new(),
        lean: candidate_results,
        reference: None,
        candidate: Some(invocation.clone()),
        cases,
        content_sha256: request_hash.clone(),
        generator_version: validation_core::GENERATOR_VERSION.to_owned(),
        replay_command: format!(
            "cargo xtask layout-replay --output FRESH_DIRECTORY --case {}",
            directory.join("replay.json").display()
        ),
        identities: json!({
            "toolchains_and_sources": crate::tools::identities(&config.root),
            "domain": "layout",
            "request_sha256": request_hash,
            "runner_fuzzing_sha256": hash_file(&config.root.join("crates/validation-runner/src/fuzzing.rs")),
            "native_driver_version": "native-grammar-driver-2",
            "native_generation": generation,
        }),
    };
    fs::write(
        directory.join("replay.json"),
        serde_json::to_vec_pretty(&replay)?,
    )?;
    Ok(directory)
}

fn combined_logs(invocation: &Invocation) -> Vec<u8> {
    let mut logs = Vec::with_capacity(invocation.stderr.len() + invocation.stdout.len() + 1);
    logs.extend_from_slice(&invocation.stderr);
    logs.push(b'\n');
    logs.extend_from_slice(&invocation.stdout);
    logs
}

fn libfuzzer_input_count(invocation: &Invocation) -> u64 {
    let logs = combined_logs(invocation);
    let output = String::from_utf8_lossy(&logs);
    let mut count = 0;
    for token in output.split_whitespace() {
        if let Some(rest) = token.strip_prefix('#') {
            let digits = rest.trim_end_matches(|character: char| !character.is_ascii_digit());
            if let Ok(parsed) = digits.parse::<u64>() {
                count = count.max(parsed);
            }
        }
    }
    let mut words = output.split_whitespace();
    while let Some(word) = words.next() {
        if word == "Done" || word == "stat::number_of_executed_units:" {
            if let Some(next) = words.next() {
                if let Ok(parsed) = next.parse::<u64>() {
                    count = count.max(parsed);
                }
            }
        }
    }
    count
}

fn invocation_evidence(invocation: &Invocation) -> String {
    let status = match (invocation.exit_code, invocation.signal) {
        (Some(code), _) => format!("exit={code}"),
        (None, Some(signal)) => format!("signal={signal}"),
        (None, None) => "no exit status".to_owned(),
    };
    let detail = invocation.detail.as_deref().unwrap_or("completed");
    format!(
        "{status}, elapsed={:.1}ms, executable_sha256={}, detail={detail}",
        invocation.elapsed_ms,
        invocation
            .executable_sha256
            .as_deref()
            .unwrap_or("unavailable"),
    )
}

fn hash_file(path: &Path) -> Option<String> {
    let mut file = fs::File::open(path).ok()?;
    let mut hasher = Sha256::new();
    let mut buffer = [0; 8192];
    loop {
        let read = file.read(&mut buffer).ok()?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Some(hex::encode(hasher.finalize()))
}

fn hash_bytes(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn failure_name(failure: FailureClass) -> &'static str {
    match failure {
        FailureClass::AgreementAccept => "agreement-accept",
        FailureClass::AgreementReject => "agreement-reject",
        FailureClass::ResultMismatch => "result-mismatch",
        FailureClass::ReferenceFailure => "reference-failure",
        FailureClass::CandidateFailure => "candidate-failure",
        FailureClass::WorkerTimeout => "worker-timeout",
        FailureClass::ProtocolFailure => "protocol-failure",
        FailureClass::OutputLimitExceeded => "output-limit-exceeded",
        FailureClass::UnsupportedCase => "unsupported-case",
        FailureClass::BuildFailure => "build-failure",
    }
}
