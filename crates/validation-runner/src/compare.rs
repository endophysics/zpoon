use crate::{
    process::{self, Config, FailureClass, Invocation},
    tools,
};
use anyhow::{bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use validation_core::{self as core, Case, RequestRecord, RuleResult};

#[derive(Debug)]
pub struct Evaluation {
    pub class: FailureClass,
    pub detail: String,
    pub expected: Vec<RuleResult>,
    pub reference_results: Vec<RuleResult>,
    pub candidate_results: Vec<RuleResult>,
    pub reference: Invocation,
    pub candidate: Invocation,
    pub request: Vec<u8>,
    pub reference_complete: bool,
    pub candidate_complete: bool,
}

fn normal_results(
    config: &Config,
    invocation: &Invocation,
    request: &core::Request,
) -> Result<Vec<RuleResult>> {
    ensure!(
        invocation.success(),
        "execution failed: {:?}",
        invocation.detail
    );
    let response = core::decode_response(
        invocation
            .response
            .as_deref()
            .context("missing result file")?,
        request,
        &config.limits,
    )?;
    response
        .records
        .iter()
        .map(|r| {
            RuleResult::try_from(r.result_code)
                .map_err(|e| anyhow::anyhow!("invalid result: {e:?}"))
        })
        .collect()
}

pub fn evaluate(config: &Config, cases: &[Case]) -> Result<Evaluation> {
    ensure!(!cases.is_empty(), "zero selected cases");
    let records: Vec<RequestRecord> = cases
        .iter()
        .map(|case| {
            Ok(RequestRecord {
                id: case.id,
                payload: core::encode_block(&case.block, &config.limits)?,
            })
        })
        .collect::<Result<_>>()?;
    let wire = core::encode_request(1, &records, &config.limits)?;
    evaluate_exact(config, cases, wire)
}

pub fn evaluate_exact(config: &Config, cases: &[Case], wire: Vec<u8>) -> Result<Evaluation> {
    let request = core::decode_request(&wire, &config.limits)?;
    ensure!(
        request.operation == 1,
        "semantic comparison requires operation1"
    );
    ensure!(!request.records.is_empty(), "zero selected cases");
    let mut expected = Vec::with_capacity(request.records.len());
    for record in &request.records {
        expected.push(core::specification(&core::decode_block(
            &record.payload,
            &config.limits,
        )?));
    }
    let (reference, candidate) = std::thread::scope(|scope| -> Result<_> {
        let oracle = scope.spawn(|| process::worker(config, &config.oracle, &wire));
        let lean = process::worker(config, &config.candidate, &wire)?;
        let zebra = oracle
            .join()
            .map_err(|_| anyhow::anyhow!("reference supervisor panicked"))??;
        Ok((zebra, lean))
    })?;
    let reference_result = normal_results(config, &reference, &request);
    let candidate_result = normal_results(config, &candidate, &request);
    let reference_complete = reference_result.is_ok();
    let candidate_complete = candidate_result.is_ok();
    let (class, detail) = if let Some(failure) = reference.failure {
        (
            match failure {
                FailureClass::CandidateFailure => FailureClass::ReferenceFailure,
                other => other,
            },
            format!("reference: {:?}", reference.detail),
        )
    } else if let Err(error) = &reference_result {
        (
            FailureClass::ProtocolFailure,
            format!("reference protocol: {error:#}"),
        )
    } else if let Some(failure) = candidate.failure {
        (failure, format!("candidate: {:?}", candidate.detail))
    } else if let Err(error) = &candidate_result {
        (
            FailureClass::ProtocolFailure,
            format!("candidate protocol: {error:#}"),
        )
    } else {
        let zebra = reference_result.as_ref().expect("checked reference result");
        let lean = candidate_result.as_ref().expect("checked candidate result");
        let fixture_disagrees = !cases.is_empty()
            && (cases.len() != expected.len()
                || cases
                    .iter()
                    .zip(&expected)
                    .any(|(case, result)| case.expected != *result));
        if zebra != &expected || lean != &expected || fixture_disagrees {
            (
                FailureClass::ResultMismatch,
                "handwritten/specification/Zebra/Lean disagreement".into(),
            )
        } else if expected.iter().all(|result| *result == RuleResult::Pass) {
            (
                FailureClass::AgreementAccept,
                "all three sources agree".into(),
            )
        } else {
            (
                FailureClass::AgreementReject,
                "all three sources agree (including normal selected-rule rejections)".into(),
            )
        }
    };
    Ok(Evaluation {
        class,
        detail,
        expected,
        reference_results: reference_result.unwrap_or_default(),
        candidate_results: candidate_result.unwrap_or_default(),
        reference,
        candidate,
        request: wire,
        reference_complete,
        candidate_complete,
    })
}

pub fn is_failure(class: FailureClass) -> bool {
    !matches!(
        class,
        FailureClass::AgreementAccept | FailureClass::AgreementReject
    )
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedWorker {
    pub path: PathBuf,
    pub sha256: Option<String>,
}

impl SavedWorker {
    fn capture(config: &Config, executable: &Path, observed: Option<&Invocation>) -> Result<Self> {
        let sha256 = observed.map_or_else(
            || tools::binary_hash(executable),
            |got| got.executable_sha256.clone(),
        );
        ensure!(
            tools::binary_hash(executable) == sha256,
            "worker changed before its reproduction could be retained: {}",
            executable.display()
        );
        let path = if let Some(digest) = &sha256 {
            let relative = Path::new("artifacts/replay-workers")
                .join(digest)
                .join(executable.file_name().context("worker filename")?);
            let retained = config.root.join(&relative);
            if !retained.exists() {
                fs::create_dir_all(retained.parent().context("retained worker directory")?)?;
                fs::copy(executable, &retained)?;
            }
            ensure!(
                tools::binary_hash(&retained).as_ref() == Some(digest),
                "retained worker digest differs from observed executable"
            );
            relative
        } else {
            executable
                .strip_prefix(&config.root)
                .context("missing worker must be workspace-local")?
                .to_owned()
        };
        Ok(Self { path, sha256 })
    }

    fn restore(&self, config: &Config) -> Result<PathBuf> {
        ensure!(
            !self.path.is_absolute()
                && self
                    .path
                    .components()
                    .all(|part| matches!(part, std::path::Component::Normal(_))),
            "saved worker path must be workspace-relative without traversal"
        );
        ensure!(
            self.path.starts_with("target") || self.path.starts_with("artifacts/replay-workers"),
            "saved executable is outside retained worker locations"
        );
        let path = config.root.join(&self.path);
        ensure!(tools::binary_hash(&path) == self.sha256, "saved worker identity is unavailable or changed: {}; restore the retained executable, not a production substitute", path.display());
        Ok(path)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedExecution {
    pub candidate: SavedWorker,
    pub oracle: SavedWorker,
    pub limits: core::Limits,
    pub candidate_timeout: Duration,
    pub oracle_timeout: Duration,
    pub max_logs: usize,
}

impl SavedExecution {
    pub fn capture(
        config: &Config,
        reference: Option<&Invocation>,
        candidate: Option<&Invocation>,
    ) -> Result<Self> {
        Ok(Self {
            candidate: SavedWorker::capture(config, &config.candidate, candidate)?,
            oracle: SavedWorker::capture(config, &config.oracle, reference)?,
            limits: config.limits.clone(),
            candidate_timeout: candidate.map_or(config.candidate_timeout, |got| got.timeout),
            oracle_timeout: reference.map_or(config.oracle_timeout, |got| got.timeout),
            max_logs: config.max_logs,
        })
    }

    fn restore(&self, current: &Config) -> Result<Config> {
        self.limits.validate()?;
        ensure!(
            self.candidate_timeout <= Duration::from_secs(10)
                && self.oracle_timeout <= Duration::from_secs(10),
            "saved worker timeouts are outside the v1 envelope"
        );
        ensure!(
            (1..=65_536).contains(&self.max_logs),
            "saved capture cap is outside the v1 envelope"
        );
        let mut config = current.clone();
        config.candidate = self.candidate.restore(current)?;
        config.oracle = self.oracle.restore(current)?;
        config.limits = self.limits.clone();
        config.candidate_timeout = self.candidate_timeout;
        config.oracle_timeout = self.oracle_timeout;
        config.max_logs = self.max_logs;
        Ok(config)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Bundle {
    pub schema_version: u32,
    pub check: String,
    pub suite: String,
    pub failure_class: FailureClass,
    pub detail: String,
    pub cases: Vec<Case>,
    pub wire_request_hex: String,
    pub expected_protocol_error: bool,
    pub execution: SavedExecution,
    pub expected: Vec<RuleResult>,
    pub zebra: Vec<RuleResult>,
    pub lean: Vec<RuleResult>,
    pub reference: Option<Invocation>,
    pub candidate: Option<Invocation>,
    pub identities: Value,
    pub content_sha256: String,
    pub generator_version: String,
    pub replay_command: String,
}
impl Bundle {
    fn restore(&self, current: &Config, wire: &[u8]) -> Result<Config> {
        ensure!(
            self.schema_version == 2 && self.check == "coinbase_layout_v1",
            "unknown saved comparison contract"
        );
        ensure!(
            self.content_sha256 == tools::hash_bytes(wire),
            "saved request digest changed"
        );
        let candidate = self
            .candidate
            .as_ref()
            .context("saved comparison lacks its candidate observation")?;
        ensure!(
            candidate.executable_sha256 == self.execution.candidate.sha256,
            "saved candidate binding differs from its observation"
        );
        ensure!(
            candidate.timeout == self.execution.candidate_timeout,
            "saved candidate budget differs from its observation"
        );
        if let Some(reference) = &self.reference {
            ensure!(
                reference.executable_sha256 == self.execution.oracle.sha256,
                "saved reference binding differs from its observation"
            );
            ensure!(
                reference.timeout == self.execution.oracle_timeout,
                "saved reference budget differs from its observation"
            );
        }
        self.execution.restore(current)
    }
}

pub fn save_bundle(
    config: &Config,
    cases: &[Case],
    evaluation: &Evaluation,
    suite: &str,
) -> Result<PathBuf> {
    let digest = tools::hash_bytes(&evaluation.request);
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let dir = config
        .root
        .join("artifacts/failures")
        .join(format!("{stamp}-{}", &digest[..16]));
    fs::create_dir_all(&dir)?;
    let path = dir.join("case.json");
    let bundle = Bundle {
        schema_version: 2,
        check: "coinbase_layout_v1".into(),
        suite: suite.into(),
        failure_class: evaluation.class,
        detail: evaluation.detail.clone(),
        cases: cases.to_vec(),
        wire_request_hex: hex::encode(&evaluation.request),
        expected_protocol_error: false,
        execution: SavedExecution::capture(
            config,
            Some(&evaluation.reference),
            Some(&evaluation.candidate),
        )?,
        expected: evaluation.expected.clone(),
        zebra: evaluation.reference_results.clone(),
        lean: evaluation.candidate_results.clone(),
        reference: Some(evaluation.reference.clone()),
        candidate: Some(evaluation.candidate.clone()),
        identities: tools::identities(&config.root),
        content_sha256: digest,
        generator_version: core::GENERATOR_VERSION.to_string(),
        replay_command: format!("cargo xtask layout-replay --output FRESH_DIRECTORY --case {}", path.display()),
    };
    fs::write(&path, serde_json::to_vec_pretty(&bundle)?)?;
    fs::write(dir.join("request.bin"), &evaluation.request)?;
    for (name, invocation) in [
        ("zebra", &evaluation.reference),
        ("lean", &evaluation.candidate),
    ] {
        if let Some(response) = &invocation.response {
            fs::write(dir.join(format!("{name}-response.bin")), response)?;
        }
        fs::write(dir.join(format!("{name}-stdout.bin")), &invocation.stdout)?;
        fs::write(dir.join(format!("{name}-stderr.bin")), &invocation.stderr)?;
    }
    Ok(path)
}

fn case_size(case: &Case, config: &Config) -> Result<(usize, usize)> {
    ensure!(
        case.block.transactions.len() <= config.limits.max_transactions,
        "unsupported transactions per case"
    );
    let mut size = 4usize;
    let mut inputs = 0usize;
    for tx in &case.block.transactions {
        let n = tx.transparent_inputs.len();
        ensure!(
            n <= config.limits.max_inputs,
            "unsupported inputs per transaction"
        );
        size = size
            .checked_add(4)
            .and_then(|s| n.checked_mul(36).and_then(|n| s.checked_add(n)))
            .context("case length overflow")?;
        inputs = inputs.checked_add(n).context("case input count overflow")?;
    }
    ensure!(
        size.checked_add(56)
            .is_some_and(|n| n <= config.limits.max_file_bytes)
            && inputs <= config.limits.max_total_inputs,
        "unsupported single case exceeds transport envelope"
    );
    Ok((size, inputs))
}
pub fn case_batches<'a>(
    config: &'a Config,
    cases: &'a [Case],
) -> impl Iterator<Item = Result<&'a [Case]>> {
    let mut remaining = cases;
    std::iter::from_fn(move || {
        if remaining.is_empty() {
            return None;
        }
        let next = (|| -> Result<usize> {
            let mut end = 0;
            let mut bytes = 48usize;
            let mut inputs = 0usize;
            while end < remaining.len() && end < config.limits.max_cases {
                let (payload, n) = case_size(&remaining[end], config)?;
                let next_bytes = bytes
                    .checked_add(8)
                    .and_then(|b| b.checked_add(payload))
                    .context("batch length overflow")?;
                let next_inputs = inputs.checked_add(n).context("aggregate input overflow")?;
                if next_bytes > config.limits.max_file_bytes
                    || next_inputs > config.limits.max_total_inputs
                {
                    break;
                }
                bytes = next_bytes;
                inputs = next_inputs;
                end += 1;
            }
            ensure!(end > 0, "no supported record fits a batch");
            Ok(end)
        })();
        match next {
            Ok(end) => {
                let (batch, rest) = remaining.split_at(end);
                remaining = rest;
                Some(Ok(batch))
            }
            Err(error) => {
                remaining = &[];
                Some(Err(error))
            }
        }
    })
}


pub fn regressions(root: &Path) -> Result<Vec<Case>> {
    let dir = root.join("fixtures/regressions");
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut entries = fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.path());
    let mut cases = Vec::new();
    for entry in entries {
        if entry.path().extension().is_some_and(|e| e == "json") {
            let mut case: Case = serde_json::from_slice(&fs::read(entry.path())?)
                .with_context(|| format!("regression {}", entry.path().display()))?;
            ensure!(
                case.expected == core::specification(&case.block),
                "diagnosed regression expectation differs from declared specification"
            );
            case.suite = "regressions".into();
            cases.push(case);
        }
    }
    Ok(cases)
}

fn path_case(path: &Path) -> PathBuf {
    if !path.is_dir() {
        return path.to_owned();
    }
    if path.join("case.json").is_file() {
        path.join("case.json")
    } else {
        path.join("replay.json")
    }
}

pub fn replay(config: &Config, path: &Path) -> Result<()> {
    let path = path_case(path);
    let value: Value = serde_json::from_slice(&fs::read(&path)?)?;
    if let Some(target) = value.get("fuzz_target").and_then(Value::as_str) {
        ensure!(
            matches!(target, "request_codec" | "response_codec"),
            "unknown saved Rust fuzz target"
        );
        let bytes = hex::decode(
            value
                .get("raw_input_hex")
                .and_then(Value::as_str)
                .context("saved exact libFuzzer input")?,
        )?;
        ensure!(
            bytes.len() <= core::MAX_FILE_BYTES + 1,
            "saved fuzz input exceeds max_len"
        );
        let temporary = tempfile::tempdir()?;
        let input = temporary.path().join("input.bin");
        fs::write(&input, bytes)?;
        let args = vec![
            "+nightly-2026-10-06".into(),
            "fuzz".into(),
            "run".into(),
            target.into(),
            input.to_string_lossy().into_owned(),
            "--".into(),
            "-runs=1".into(),
            "-timeout=10".into(),
            "-verbosity=0".into(),
        ];
        let got = process::supervise(
            config,
            Path::new("cargo"),
            &args,
            None,
            0,
            std::time::Duration::from_secs(60),
        );
        if got.success() {
            println!(
                "Exact saved Rust parser input now passes; historical failure not reproduced."
            );
            return Ok(());
        }
        let logs = format!(
            "{}{}",
            String::from_utf8_lossy(&got.stdout),
            String::from_utf8_lossy(&got.stderr)
        );
        let actual = if logs.contains("ERROR: libFuzzer:") || logs.contains("panicked at") {
            FailureClass::ProtocolFailure
        } else if let Some(failure) = got.failure {
            failure
        } else {
            FailureClass::BuildFailure
        };
        let previous = value
            .get("failure_class")
            .cloned()
            .map(serde_json::from_value::<FailureClass>)
            .transpose()?;
        bail!(
            "Rust parser replay failed; same failure reproduced={}; actual={actual:?}; {logs}",
            previous == Some(actual)
        );
    }
    if value.get("wire_request_hex").is_some() {
        let saved: Bundle = serde_json::from_value(value)?;
        let bytes = hex::decode(&saved.wire_request_hex)?;
        let active = saved.restore(config, &bytes)?;
        if saved.expected_protocol_error {
            let got = process::worker(&active, &active.candidate, &bytes)?;
            let marker = String::from_utf8_lossy(&got.stderr).starts_with("BZC_PROTOCOL:")
                || String::from_utf8_lossy(&got.stdout).starts_with("BZC_PROTOCOL:");
            let good = got.exit_code == Some(2)
                && marker
                && got.signal.is_none()
                && !matches!(
                    got.failure,
                    Some(
                        FailureClass::WorkerTimeout
                            | FailureClass::OutputLimitExceeded
                            | FailureClass::ProtocolFailure
                    )
                );
            if good {
                println!("Saved malformed input now receives its designated protocol rejection.");
                return Ok(());
            }
            let actual = match got.failure {
                Some(FailureClass::WorkerTimeout) => FailureClass::WorkerTimeout,
                Some(FailureClass::OutputLimitExceeded) => FailureClass::OutputLimitExceeded,
                _ if got.signal.is_some() || got.exit_code.is_none() => {
                    FailureClass::CandidateFailure
                }
                _ => FailureClass::ProtocolFailure,
            };
            let reproduced = saved.failure_class == actual
                && saved
                    .candidate
                    .as_ref()
                    .is_some_and(|prior| same_observation(prior, &got));
            bail!("comparison failed; same failure reproduced={reproduced}; actual={actual:?}; exact malformed input; code={:?}; signal={:?}",got.exit_code,got.signal);
        }
        let evaluated = evaluate_exact(&active, &saved.cases, bytes)?;
        if is_failure(evaluated.class) {
            bail!(
                "comparison failed; same failure reproduced={}; actual={:?}; {}",
                matches_saved(&saved, &evaluated),
                evaluated.class,
                evaluated.detail
            );
        }
        println!("Exact saved input agrees with specification, Zebra and Lean; historical failure not reproduced.");
        return Ok(());
    }
    let case: Case = serde_json::from_value(value)?;
    let evaluated = evaluate(config, std::slice::from_ref(&case))?;
    ensure!(
        !is_failure(evaluated.class),
        "comparison failed: {:?}: {}",
        evaluated.class,
        evaluated.detail
    );
    println!("Exact case {}: {:?}", case.id, evaluated.expected[0]);
    Ok(())
}

fn same_observation(a: &Invocation, b: &Invocation) -> bool {
    a.spawned == b.spawned
        && a.failure == b.failure
        && a.exit_code == b.exit_code
        && a.signal == b.signal
}

fn same_agreement(
    a_expected: &[RuleResult],
    a_results: &[RuleResult],
    b_expected: &[RuleResult],
    b_results: &[RuleResult],
) -> bool {
    a_expected == b_expected && a_results == b_results
}

fn matches_saved(saved: &Bundle, current: &Evaluation) -> bool {
    saved.failure_class == current.class
        && saved.expected == current.expected
        && saved.reference.as_ref().is_none_or(|prior| {
            same_observation(prior, &current.reference)
                && (prior.success() && saved.zebra.len() == saved.expected.len())
                    == current.reference_complete
                && (saved.failure_class != FailureClass::ResultMismatch
                    || same_agreement(
                        &saved.expected,
                        &saved.zebra,
                        &current.expected,
                        &current.reference_results,
                    ))
        })
        && saved.candidate.as_ref().is_some_and(|prior| {
            same_observation(prior, &current.candidate)
                && (prior.success() && saved.lean.len() == saved.expected.len())
                    == current.candidate_complete
                && (saved.failure_class != FailureClass::ResultMismatch
                    || same_agreement(
                        &saved.expected,
                        &saved.lean,
                        &current.expected,
                        &current.candidate_results,
                    ))
        })
}

fn same_failure(a: &Evaluation, b: &Evaluation) -> bool {
    a.class == b.class
        && same_observation(&a.reference, &b.reference)
        && same_observation(&a.candidate, &b.candidate)
        && a.reference_complete == b.reference_complete
        && a.candidate_complete == b.candidate_complete
        && (a.class != FailureClass::ResultMismatch
            || same_agreement(
                &a.expected,
                &a.reference_results,
                &b.expected,
                &b.reference_results,
            ) && same_agreement(
                &a.expected,
                &a.candidate_results,
                &b.expected,
                &b.candidate_results,
            ))
}

pub fn shrink(config: &Config, path: &Path) -> Result<PathBuf> {
    let original: Bundle = serde_json::from_slice(&fs::read(path_case(path))?)?;
    ensure!(
        !original.cases.is_empty(),
        "structural shrinking requires saved semantic cases; replay raw protocol failures verbatim"
    );
    let wire = hex::decode(&original.wire_request_hex)?;
    let active = original.restore(config, &wire)?;
    let config = &active;
    let baseline = evaluate_exact(config, &original.cases, wire)?;
    ensure!(
        is_failure(baseline.class) && matches_saved(&original, &baseline),
        "original failure signature no longer reproduces: category, failing side, exit/signal, completeness, expected results or exact three-way outputs changed"
    );
    ensure!(baseline.reference.spawned && baseline.candidate.spawned, "structural shrinking requires executed workers; an exhausted pre-start budget is not an input-triggered failure");
    let mut cases = original.cases;
    let original_saved = save_bundle(config, &cases, &baseline, "shrink-original")?;
    let mut attempts = 0u64;
    let deadline = Instant::now() + std::time::Duration::from_secs(120);
    let mut accept = |candidate: &[Case]| -> Result<bool> {
        if candidate.is_empty() || attempts >= 512 || Instant::now() >= deadline {
            return Ok(false);
        }
        attempts += 1;
        let observed = evaluate(config, candidate)?;
        Ok(same_failure(&baseline, &observed))
    };
    for case_index in 0..cases.len() {
        let mut tx = 0;
        while tx < cases[case_index].block.transactions.len() {
            let mut next = cases.clone();
            next[case_index].block.transactions.remove(tx);
            next[case_index].expected = core::specification(&next[case_index].block);
            if accept(&next)? {
                cases = next;
            } else {
                tx += 1;
            }
        }
        for transaction in 0..cases[case_index].block.transactions.len() {
            let mut input = 0;
            while input
                < cases[case_index].block.transactions[transaction]
                    .transparent_inputs
                    .len()
            {
                let mut next = cases.clone();
                next[case_index].block.transactions[transaction]
                    .transparent_inputs
                    .remove(input);
                next[case_index].expected = core::specification(&next[case_index].block);
                if accept(&next)? {
                    cases = next;
                } else {
                    input += 1;
                }
            }
            for input in 0..cases[case_index].block.transactions[transaction]
                .transparent_inputs
                .len()
            {
                for byte in 0..32 {
                    if cases[case_index].block.transactions[transaction].transparent_inputs[input]
                        .hash_bytes[byte]
                        == 0
                    {
                        continue;
                    }
                    let mut next = cases.clone();
                    next[case_index].block.transactions[transaction].transparent_inputs[input]
                        .hash_bytes[byte] = 0;
                    next[case_index].expected = core::specification(&next[case_index].block);
                    if accept(&next)? {
                        cases = next;
                    }
                }
                for index in [0, 1, u32::MAX] {
                    if cases[case_index].block.transactions[transaction].transparent_inputs[input]
                        .output_index
                        == index
                    {
                        continue;
                    }
                    let mut next = cases.clone();
                    next[case_index].block.transactions[transaction].transparent_inputs[input]
                        .output_index = index;
                    next[case_index].expected = core::specification(&next[case_index].block);
                    if accept(&next)? {
                        cases = next;
                    }
                }
            }
        }
    }
    let minimized = evaluate(config, &cases)?;
    ensure!(
        same_failure(&baseline, &minimized),
        "minimized case changed failure category or relevant divergence"
    );
    let output = save_bundle(config, &cases, &minimized, "shrink-minimized")?;
    fs::write(
        output
            .parent()
            .context("bundle directory")?
            .join("shrink.json"),
        serde_json::to_vec_pretty(
            &serde_json::json!({"original":original_saved,"minimized":output,"attempts":attempts,"failure_class":baseline.class,"bounded":true}),
        )?,
    )?;
    println!(
        "Preserved {:?}; original={} minimized={}",
        baseline.class,
        original_saved.display(),
        output.display()
    );
    Ok(output)
}
