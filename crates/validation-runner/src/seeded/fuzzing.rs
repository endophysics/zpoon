use super::{binaries, native, prepared_fixture, source_identities, Fixture};
use crate::{
    process::{self, Config, Invocation},
    tools,
};
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
    time::Duration,
};
use validation_core::{context_wire, seeded_wire};

pub(super) const DEFAULT_SEED: u64 = 0x5033_2026_0000_0001;
const TOOLCHAIN: &str = "nightly-2026-10-06";
const FUZZ_VERSION: &str = "0.13.1";

pub(super) fn run(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
    sources: &Value,
    binary_ids: &Value,
    extended: bool,
    seed: u64,
) -> Result<Value> {
    let directory = artifacts.join("fuzz");
    fs::create_dir_all(&directory)?;
    let seconds = if extended { 225 } else { 10 };
    let budget = Duration::from_secs(seconds);
    let (requests, responses) = seed_corpus(config, &directory, fixtures)?;
    let mut lanes = Vec::with_capacity(4);
    for (lane, target, corpus) in [
        ("rust-request-codec", "seeded_request_codec", requests),
        ("rust-response-codec", "seeded_response_codec", responses),
    ] {
        let result = rust_lane(
            config, &directory, lane, target, &corpus, budget, seed, sources, binary_ids,
        );
        lanes.push(result.unwrap_or_else(
            |error| json!({"lane":lane,"status":"failed","error":format!("{error:#}")}),
        ));
    }
    for (lane, result) in [
        (
            "native-kernel",
            super::fuzz_kernel::run(
                config, &directory, fixtures, budget, seed, sources, binary_ids,
            ),
        ),
        (
            "sqlite-state-machine",
            super::fuzz_state::run(
                config, &directory, fixtures, budget, seed, sources, binary_ids,
            ),
        ),
    ] {
        lanes.push(result.unwrap_or_else(
            |error| json!({"lane":lane,"status":"failed","error":format!("{error:#}")}),
        ));
    }
    ensure!(
        source_identities(config)?.value == *sources,
        "seeded fuzz source/profile identities changed during campaign"
    );
    ensure!(
        binaries(config)? == *binary_ids,
        "seeded fuzz native binary identities changed during campaign"
    );
    let passed = lanes
        .iter()
        .all(|lane| lane["executed"] == true && lane["status"] == "passed");
    let report = json!({
        "schema_version":1,"executed":true,"status":if passed {"passed"} else {"failed"},
        "profile":if extended {"extended"} else {"smoke"},
        "budget_seconds":seconds * 4,"seed":seed,
        "source_identities":sources,"binary_identities":binary_ids,"lanes":lanes,
        "scope":"seeded framed/structured Rust codecs, black-box native seeded transparent kernel and actual SQLite host sequences; no Lean coverage instrumentation, full transaction decoder, full state oracle, block admission or node claim"
    });
    let path = directory.join("campaign.json");
    fs::write(&path, serde_json::to_vec_pretty(&report)?)?;
    ensure!(
        passed,
        "seeded fuzz campaign failed; inspect {}",
        path.display()
    );
    Ok(
        json!({"executed":true,"status":"passed","path":path,
        "sha256":tools::hash_file(&path)?,"report":report}),
    )
}

fn seed_corpus(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
) -> Result<(PathBuf, PathBuf)> {
    let requests = artifacts.join("rust-request-codec/corpus");
    let responses = artifacts.join("rust-response-codec/corpus");
    fs::create_dir_all(&requests)?;
    fs::create_dir_all(&responses)?;
    let fixture = fixtures
        .iter()
        .find(|fixture| fixture.name == "signed-same-block-a-to-b")
        .context("seeded fuzz corpus requires the genuine signed dependency fixture")?;
    let seeds = artifacts.join("seed-preparation");
    fs::create_dir_all(&seeds)?;
    let prepared = prepared_fixture(config, &seeds, fixture, "signed")?;
    let commit_payload = seeded_wire::commit_payload(
        &prepared.input.snapshot.identity,
        &prepared.input,
        &prepared.transition,
    )
    .map_err(anyhow::Error::msg)?;
    let (outcome, bytes) = native(config, &config.candidate, None, seeded_wire::COMMIT, commit_payload)?;
    ensure!(outcome == 0, "seeded corpus seed commit was not accepted");
    let commit = seeded_wire::decode_commit(&bytes).map_err(anyhow::Error::msg)?;
    let undo_payload = seeded_wire::undo_payload(&commit.committed, &prepared.input, &commit)
        .map_err(anyhow::Error::msg)?;
    let (outcome, undo_bytes) = native(config, &config.candidate, None, seeded_wire::UNDO, undo_payload)?;
    ensure!(outcome == 0, "seeded corpus seed undo was not accepted");
    let utxo = prepared
        .input
        .snapshot
        .entries
        .iter()
        .find_map(|entry| entry.value.as_ref())
        .context("seeded genuine seed UTXO")?;
    let fields = [
        seeded_wire::request(
            &seeded_wire::BASE_PROFILE_DIGEST,
            seeded_wire::PREPARE,
            &seeded_wire::encode_preparation(&prepared.input).map_err(anyhow::Error::msg)?,
        ),
        seeded_wire::encode_preparation(&prepared.input),
        seeded_wire::encode_plan(&prepared.plan),
        seeded_wire::encode_transition(&prepared.transition),
        seeded_wire::encode_commit(&commit),
        Ok(undo_bytes.clone()),
        seeded_wire::encode_results(&prepared.transition.results),
        seeded_wire::encode_entries(&prepared.input.snapshot.entries),
        seeded_wire::encode_changes(&prepared.plan.changes),
        seeded_wire::encode_parent(&prepared.input.snapshot.identity),
        seeded_wire::encode_output(&utxo.output),
        seeded_wire::encode_utxo(utxo),
        seeded_wire::encode_point(&prepared.input.snapshot.entries[0].point),
    ];
    for (selector, field) in fields.into_iter().enumerate() {
        let payload = field.map_err(anyhow::Error::msg)?;
        let mut data = Vec::with_capacity(payload.len() + 1);
        data.push(selector as u8);
        data.extend_from_slice(&payload);
        fs::write(requests.join(format!("reviewed-{selector:02}")), data)?;
    }
    let outputs = [
        seeded_wire::encode_plan(&prepared.plan),
        seeded_wire::encode_transition(&prepared.transition),
        seeded_wire::encode_commit(&commit),
        Ok(undo_bytes),
        seeded_wire::encode_entries(&prepared.input.snapshot.entries),
        seeded_wire::encode_entries(&prepared.input.snapshot.entries),
        Ok(Vec::new()),
        Ok(prepared.plan.subsidy.to_le_bytes().to_vec()),
    ];
    for (selector, payload) in outputs.into_iter().enumerate() {
        response_seed(
            &responses,
            &format!("reviewed-success-{selector}"),
            selector as u8,
            0,
            &payload.map_err(anyhow::Error::msg)?,
        )?;
    }
    for code in 1u32..=23 {
        let error = seeded_wire::KernelError::try_from(code).map_err(anyhow::Error::msg)?;
        response_seed(
            &responses,
            &format!("reviewed-error-{code}"),
            (code % 8) as u8,
            error.outcome(),
            &code.to_le_bytes(),
        )?;
    }
    fs::write(
        artifacts.join("corpus-provenance.json"),
        serde_json::to_vec_pretty(&json!({
            "fixture":fixture.name,"authentication":"real SDK-derived signed transaction and real primitive preparation; seeds are not counted as generated native/state cases",
            "request_selectors":13,"response_operations":8,"typed_errors":23,
            "request_transport":"BZSQ","response_transport":"BZSR"
        }))?,
    )?;
    Ok((requests, responses))
}

fn response_seed(
    directory: &Path,
    name: &str,
    selector: u8,
    outcome: u32,
    payload: &[u8],
) -> Result<()> {
    // Match the target's fixed association requests while keeping the genuine
    // typed output as the seed. This is a codec seed, not a native execution.
    let request = seeded_wire::request(&seeded_wire::BASE_PROFILE_DIGEST, u32::from(selector) + 1, &[])
        .map_err(anyhow::Error::msg)?;
    let frame = context_wire::decode(&request, seeded_wire::REQUEST_MAGIC).map_err(anyhow::Error::msg)?;
    let response = context_wire::encode(
        seeded_wire::RESPONSE_MAGIC,
        &frame.digest,
        &[seeded_wire::Record {
            id: 1,
            tag: outcome,
            payload,
        }],
    )
    .map_err(anyhow::Error::msg)?;
    let mut bytes = Vec::with_capacity(response.len() + 1);
    bytes.push(selector);
    bytes.extend_from_slice(&response);
    fs::write(directory.join(name), bytes)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn rust_lane(
    config: &Config,
    artifacts: &Path,
    lane: &str,
    target: &str,
    corpus: &Path,
    budget: Duration,
    seed: u64,
    sources: &Value,
    binary_ids: &Value,
) -> Result<Value> {
    // Coverage progress is intentionally retained, unlike quiet M0 targets.
    // This is a fuzzer-process log cap, not a raised native-worker allowance.
    let mut fuzz_config = config.clone();
    fuzz_config.max_logs = 4 * 1024 * 1024;
    let config = &fuzz_config;
    let directory = artifacts.join(lane);
    fs::create_dir_all(&directory)?;
    let version = process::supervise(
        config,
        Path::new("cargo"),
        &[format!("+{TOOLCHAIN}"), "fuzz".into(), "--version".into()],
        None,
        0,
        Duration::from_secs(30),
    );
    save_invocation(&directory, "cargo-fuzz-version", &version)?;
    ensure!(
        version.success()
            && String::from_utf8_lossy(&version.stdout)
                .contains(&format!("cargo-fuzz {FUZZ_VERSION}")),
        "seeded fuzz requires cargo-fuzz {FUZZ_VERSION} on {TOOLCHAIN}"
    );
    let rustc = process::supervise(
        config,
        Path::new("rustc"),
        &[format!("+{TOOLCHAIN}"), "-vV".into()],
        None,
        0,
        Duration::from_secs(30),
    );
    save_invocation(&directory, "rustc-version", &rustc)?;
    ensure!(rustc.success(), "seeded fuzz compiler identity unavailable");
    let output = String::from_utf8_lossy(&rustc.stdout);
    let host = output
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .context("seeded fuzz compiler host triple")?;
    let target_dir = config.target.join("fuzz");
    let manifest = config.root.join("fuzz/Cargo.toml");
    let locked = process::supervise(
        config,
        Path::new("cargo"),
        &[format!("+{TOOLCHAIN}"), "metadata".into(), "--format-version=1".into(),
            "--offline".into(), "--locked".into(), "--manifest-path".into(),
            manifest.to_string_lossy().into_owned()],
        None, 0, Duration::from_secs(30),
    );
    save_invocation(&directory, "locked-metadata", &locked)?;
    ensure!(locked.success(), "cannot resolve locked seeded fuzz dependencies offline");
    let build = process::supervise(
        config,
        Path::new("env"),
        &[
            "CARGO_NET_OFFLINE=true".into(),
            "cargo".into(),
            format!("+{TOOLCHAIN}"),
            "fuzz".into(),
            "build".into(),
            target.into(),
            "--target-dir".into(),
            target_dir.to_string_lossy().into_owned(),
        ],
        None,
        0,
        Duration::from_secs(600),
    );
    save_invocation(&directory, "build", &build)?;
    ensure!(
        build.success(),
        "seeded instrumented {target} build failed; inspect {}",
        directory.display()
    );
    let executable = target_dir.join(host).join("release").join(target);
    let crashes = directory.join("findings");
    fs::create_dir_all(&crashes)?;
    let invocation = process::supervise(
        config,
        &executable,
        &[
            corpus.to_string_lossy().into_owned(),
            format!("-seed={}", (seed as u32).max(1)),
            format!("-max_total_time={}", budget.as_secs()),
            "-timeout=10".into(),
            "-print_final_stats=1".into(),
            format!("-max_len={}", seeded_wire::MAX_BYTES + 2),
            format!("-artifact_prefix={}/", crashes.display()),
        ],
        None,
        0,
        budget + Duration::from_secs(30),
    );
    save_invocation(&directory, "campaign", &invocation)?;
    let binary_sha = invocation
        .executable_sha256
        .as_deref()
        .context("seeded fuzzer binary identity unavailable")?;
    let logs = format!(
        "{}\n{}",
        String::from_utf8_lossy(&invocation.stdout),
        String::from_utf8_lossy(&invocation.stderr)
    );
    let mut executed_units = 0u64;
    let mut initialization_units = 0u64;
    let mut edges = 0u64;
    let mut elapsed = 0u64;
    for line in logs.lines() {
        let words = line.split_whitespace();
        let first = words.clone().next();
        if first == Some("stat::number_of_executed_units:") {
            executed_units = words
                .clone()
                .nth(1)
                .and_then(|word| word.parse().ok())
                .unwrap_or(0);
        }
        if words.clone().any(|word| word == "INITED") {
            initialization_units = first
                .and_then(|word| word.strip_prefix('#'))
                .and_then(|word| word.parse().ok())
                .unwrap_or(0);
        }
        if first == Some("Done") && words.clone().nth(2) == Some("runs") {
            elapsed = words
                .clone()
                .nth(4)
                .and_then(|word| word.parse().ok())
                .unwrap_or(0);
        }
        for (word, next) in words.clone().zip(words.skip(1)) {
            if word == "cov:" {
                edges = edges.max(next.parse().unwrap_or(0));
            }
        }
    }
    let generated = executed_units.saturating_sub(initialization_units);
    let instrumented = logs.contains("inline 8-bit counters") && edges > 0;
    let mut findings = Vec::new();
    let crash_paths = fs::read_dir(&crashes)?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    for crash in crash_paths {
        if !crash.is_file() {
            continue;
        }
        let bytes = fs::read(crash)?;
        let case = crashes.join(format!("{}.case.json", tools::hash_bytes(&bytes)));
        // A self-contained original binary allows replay without rebuilding a
        // changed parser. Keep it only for actual findings, not every input.
        let retained_binary = crashes.join("fuzzer-original");
        if !retained_binary.exists() {
            fs::copy(&executable, &retained_binary)?;
        }
        let value = json!({
            "schema_version":1,"kind":"seeded-rust-v2","target":target,"lane":lane,
            "seed":seed,"raw_input_hex":hex::encode(&bytes),"input_sha256":tools::hash_bytes(&bytes),
            "source_identities":sources,"binary_identities":binary_ids,
            "profile_manifest":seeded_wire::BASE_PROFILE_PATH,
            "profile_manifest_sha256":sources["baseline_profile"]["sha256"],
            "fuzzer_binary":retained_binary,"fuzzer_binary_sha256":binary_sha,
            "failure_class":rust_failure_class(&invocation),"invocation":invocation,
            "replay_command":format!("cargo xtask seeded-replay --output FRESH_DIRECTORY --case {}",case.display())
        });
        fs::write(&case, serde_json::to_vec_pretty(&value)?)?;
        findings.push(case);
    }
    let passed = invocation.success()
        && instrumented
        && initialization_units > 0
        && generated > 0
        && elapsed >= budget.as_secs()
        && findings.is_empty();
    let report = json!({
        "schema_version":1,"lane":lane,"instrumentation":"rust-libfuzzer",
        "executed":invocation.spawned,"status":if passed {"passed"} else {"failed"},
        "target":target,"seed":seed,"libfuzzer_seed":(seed as u32).max(1),
        "source_identities":sources,"binary_identities":binary_ids,
        "budget_seconds":budget.as_secs(),"generation_elapsed_seconds":elapsed,
        "generated_scope":"generated-inputs-only",
        "excluded_from_generated":{"fixtures":1,"mutants":0,"setup":initialization_units,"controls":0},
        "executed_units":executed_units,"initialization_units":initialization_units,
        "generated":generated,"passing":if passed {generated} else {0},"failures":if passed {0} else {1},
        "coverage_edges":edges,"coverage_instrumentation_observed":instrumented,
        "fuzzer_binary_path":executable,
        "fuzzer_binary_sha256":binary_sha,"invocation":invocation,"findings":findings,
        "scope":"coverage-guided Rust seeded framed and structured codecs only; no native Lean coverage claim"
    });
    fs::write(
        directory.join("report.json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(report)
}

fn save_invocation(directory: &Path, name: &str, invocation: &Invocation) -> Result<()> {
    fs::write(
        directory.join(format!("{name}.json")),
        serde_json::to_vec_pretty(invocation)?,
    )?;
    fs::write(
        directory.join(format!("{name}.stdout.bin")),
        &invocation.stdout,
    )?;
    fs::write(
        directory.join(format!("{name}.stderr.bin")),
        &invocation.stderr,
    )?;
    Ok(())
}

fn rust_failure_class(invocation: &Invocation) -> Value {
    if let Some(failure) = invocation.failure {
        return json!({"infrastructure":failure});
    }
    let stderr = String::from_utf8_lossy(&invocation.stderr);
    if stderr.contains("ERROR: libFuzzer")
        || stderr.contains("panicked at")
        || stderr.contains("ERROR: AddressSanitizer")
    {
        json!("rust-fuzz-finding")
    } else {
        json!("rust-fuzz-infrastructure")
    }
}

pub(super) fn replay(config: &Config, path: &Path) -> Result<Value> {
    let saved: Value = serde_json::from_slice(&fs::read(path)?)?;
    match saved["kind"]
        .as_str()
        .context("seeded replay requires an explicit saved case kind")?
    {
        "seeded-native-v2" => super::fuzz_kernel::replay(config, path),
        "seeded-state-v2" => super::fuzz_state::replay(config, path),
        "seeded-rust-v2" => {
            ensure!(
                saved["profile_manifest"] == seeded_wire::BASE_PROFILE_PATH
                    && saved["profile_manifest_sha256"]
                        == tools::hash_file(&config.root.join(seeded_wire::BASE_PROFILE_PATH))?,
                "seeded Rust replay immutable profile binding changed or missing"
            );
            ensure!(
                saved["source_identities"] == source_identities(config)?.value,
                "seeded Rust replay source/profile binding changed or missing"
            );
            ensure!(
                saved["binary_identities"] == binaries(config)?,
                "seeded Rust replay native binary binding changed or missing"
            );
            let executable = Path::new(
                saved["fuzzer_binary"]
                    .as_str()
                    .context("saved seeded fuzzer binary")?,
            );
            ensure!(
                saved["fuzzer_binary_sha256"] == tools::hash_file(executable)?,
                "seeded replay original fuzzer binary changed"
            );
            let bytes = hex::decode(
                saved["raw_input_hex"]
                    .as_str()
                    .context("saved seeded raw input")?,
            )?;
            ensure!(
                saved["input_sha256"] == tools::hash_bytes(&bytes),
                "seeded replay raw input identity changed"
            );
            let scratch = tempfile::tempdir()?;
            let input = scratch.path().join("input.bin");
            fs::write(&input, bytes)?;
            let invocation = process::supervise(
                config,
                executable,
                &[
                    input.to_string_lossy().into_owned(),
                    "-runs=1".into(),
                    "-timeout=10".into(),
                    format!("-artifact_prefix={}/", scratch.path().display()),
                ],
                None,
                0,
                Duration::from_secs(15),
            );
            let class = rust_failure_class(&invocation);
            let reproduced = !invocation.success() && class == saved["failure_class"];
            let report = json!({"kind":"seeded-rust-v2","reproduced":reproduced,"failure_class":class,"invocation":invocation});
            fs::write(
                path.with_extension("replay.json"),
                serde_json::to_vec_pretty(&report)?,
            )?;
            ensure!(
                reproduced,
                "seeded Rust replay did not reproduce its recorded failure class"
            );
            Ok(report)
        }
        kind => anyhow::bail!("unsupported seeded replay case kind {kind}"),
    }
}
