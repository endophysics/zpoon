use crate::{
    process::{self, Config, Invocation},
    protocol_rejection, tools,
};
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::{Duration, Instant},
};
use validation_core::context_wire::{self, Outcome, Record};

mod cases;
use self::cases::{amount, fixed_cases, generated_payload, transparent};

const PROFILE: &str = "profiles/standalone-context.json";
const FIXTURE_CAP: usize = 16 * 1024 * 1024;
const FUZZ_BUDGET: Duration = Duration::from_secs(10);
const ORACLE_PROTOCOL_PREFIX: &[u8] = b"BZP_PROTOCOL:";
const LEAN_PROTOCOL_PREFIX: &[u8] = b"BZC_PROTOCOL:";
const REQUIRED_FIXTURES: [&str; 6] = [
    "mainnet-canopy-sapling",
    "mainnet-nu5-orchard",
    "mainnet-nu6_1-deferred-disbursement",
    "mainnet-nu6_3-ironwood",
    "mainnet-nu6_3-absent-ironwood",
    "mainnet-nu7-aggregate-fee-contribution",
];
const REQUIRED_MUTANTS: [&str; 10] = [
    "noncanonical-compact",
    "signed-amounts-only",
    "omit-ironwood",
    "late-range-only",
    "allow-nu6-underclaim",
    "require-pre-nu6-equality",
    "inclusive-locktime",
    "ignore-expiry",
    "invent-missing-time",
    "late-activation",
];

#[derive(Clone)]
struct ContextCase {
    name: String,
    frame: Vec<u8>,
    expected: Option<Outcome>,
}

struct Identities {
    value: Value,
    profile_hash: [u8; 32],
}

/// Runs the bounded contextual worker/oracle check.
pub fn check(config: &Config) -> Result<Value> {
    run_inner(config)
}

fn artifacts(config: &Config) -> std::path::PathBuf {
    config.output_dir("context")
}

fn run_inner(config: &Config) -> Result<Value> {
    let artifacts = artifacts(config);
    fs::create_dir_all(&artifacts)?;
    let identities = identities(config)?;
    fs::write(
        artifacts.join("identities.json"),
        serde_json::to_vec_pretty(&identities.value)?,
    )?;

    build_workers(config)?;
    let worker = worker_config(config);
    let mut cases = fixed_cases(&identities.profile_hash)?;
    let (fixtures, genuine_fixture_cases) = export_fixtures(&worker, &artifacts, &identities)?;
    cases.extend(fixtures);
    ensure!(!cases.is_empty(), "zero selected contextual semantic cases");
    let r7_normalization_cases = cases
        .iter()
        .filter(|case| case.name.starts_with("r7/"))
        .count();
    ensure!(
        r7_normalization_cases == 37,
        "contextual runner R7 normalization inventory changed"
    );

    let mut observed = BTreeMap::<u32, BTreeMap<u32, u64>>::new();
    let mut timing_modes = BTreeMap::<u32, BTreeMap<u32, u64>>::new();
    let mut accounting_networks = BTreeMap::<u32, BTreeMap<u32, u64>>::new();
    let mut families = BTreeMap::<String, u64>::new();
    let mut baseline_observations = Vec::new();
    let mut independently_asserted = 0u64;
    let mut independently_asserted_cases = Vec::new();
    for case in &cases {
        let outcome = compare_semantic(&worker, &identities, case, None)
            .with_context(|| format!("healthy baseline {}", case.name))?;
        let request = context_wire::decode(&case.frame, context_wire::REQUEST_MAGIC).map_err(anyhow::Error::msg)?;
        let record = &request.records[0];
        let operation = record.tag;
        if let Some(context) = record.payload.first() {
            let scoped = match operation {
                context_wire::TIMING => Some(&mut timing_modes),
                context_wire::ACCOUNTING => Some(&mut accounting_networks),
                _ => None,
            };
            if let Some(scoped) = scoped {
                *scoped
                    .entry(u32::from(*context))
                    .or_default()
                    .entry(outcome as u32)
                    .or_default() += 1;
            }
        }
        *observed
            .entry(operation)
            .or_default()
            .entry(outcome as u32)
            .or_default() += 1;
        baseline_observations.push(json!({
            "name": case.name.clone(),
            "operation": operation,
            "observed_outcome": outcome as u32,
        }));
        for family in [
            "timing/strict-height-lock",
            "timing/missing-time",
            "timing/expired",
            "activation/mainnet-canopy",
            "activation/testnet-nu7",
            "activation/unsupported-network",
            "accounting/ironwood",
            "extra/accounting/deferred-positive",
            "extra/accounting/deferred-negative",
            "extra/accounting/nu7-rounding",
        ] {
            if case.name.starts_with(family) {
                *families.entry(family.to_owned()).or_default() += 1;
            }
        }
        if let Some(expected) = case.expected {
            independently_asserted += 1;
            independently_asserted_cases.push(json!({
                "case": case.name.clone(), "expected_outcome": expected as u32,
                "observed_outcome": outcome as u32,
            }));
        }
    }
    for (scope, contexts, observations) in [
        ("timing modes", 0..4, &timing_modes),
        ("accounting networks", 0..2, &accounting_networks),
    ] {
        ensure!(
            contexts
                .into_iter()
                .all(
                    |context| observations.get(&context).is_some_and(|outcomes| [
                        Outcome::Accept,
                        Outcome::Reject
                    ]
                    .into_iter()
                    .all(|outcome| outcomes
                        .get(&(outcome as u32))
                        .is_some_and(|count| *count > 0)))
                ),
            "contextual baseline must observe both accept and reject for every declared {scope}"
        );
    }
    let baseline_evidence = artifacts.join("baseline-observations.json");
    fs::write(
        &baseline_evidence,
        serde_json::to_vec_pretty(&json!({
            "executed": true, "status": "passed", "cases": cases.len(),
            "observed_outcomes": observed,
            "timing_input_modes": timing_modes,
            "accounting_input_networks": accounting_networks,
            "independently_asserted_controls": independently_asserted,
            "independently_asserted_cases": independently_asserted_cases,
            "genuine_fixture_cases": genuine_fixture_cases,
            "r7_normalization_inventory": {
                "review_witnesses": 5,
                "cartesian_matrix_cases": 32,
                "total": r7_normalization_cases,
            },
        }))?,
    )?;
    let transport_count = transport_controls(&worker, &identities)?;
    let fuzz_observed = fuzz(&worker, &identities, &cases)?;
    mutants(&worker, &identities, &cases)?;
    let mut per_operation = BTreeMap::<u32, usize>::new();
    let mut independently_asserted_outcomes = BTreeMap::<u32, usize>::new();
    let mut observed_totals = BTreeMap::<u32, u64>::new();
    for (operation, outcomes) in &observed {
        for (outcome, count) in outcomes {
            *observed_totals.entry(*outcome).or_default() += count;
        }
        ensure!(
            *operation >= 1 && *operation <= 8 && !outcomes.is_empty(),
            "contextual baseline observation had an invalid or empty operation result"
        );
    }
    for case in &cases {
        let tag = context_wire::decode(&case.frame, context_wire::REQUEST_MAGIC)
            .map_err(anyhow::Error::msg)?
            .records[0]
            .tag;
        *per_operation.entry(tag).or_default() += 1;
        if let Some(outcome) = case.expected {
            *independently_asserted_outcomes
                .entry(outcome as u32)
                .or_default() += 1;
        }
    }
    ensure!(
        (1..=8).all(|tag| per_operation.contains_key(&tag) && observed.contains_key(&tag)),
        "every contextual operation must have a native baseline observation"
    );
    ensure!(
        [
            Outcome::Accept,
            Outcome::Reject,
            Outcome::IncompleteContext,
            Outcome::Unsupported
        ]
        .into_iter()
        .all(|outcome| independently_asserted_outcomes.contains_key(&(outcome as u32))),
        "fixed contextual controls must independently assert every normalized outcome"
    );
    ensure!(
        tools::candidate_source(&config.root)?
            == identities.value["lean_source_sha256"]
                .as_str()
                .unwrap_or_default(),
        "context worker sources changed during execution"
    );
    ensure!(
        context_oracle_source(&config.root)?
            == identities.value["oracle_source_sha256"]
                .as_str()
                .unwrap_or_default(),
        "context provider sources changed during execution"
    );
    ensure!(
        context_runner_source(&config.root)?
            == identities.value["runner_source_sha256"]
                .as_str()
                .unwrap_or_default(),
        "context harness sources changed during execution"
    );
    tools::validate_zebra_source(config)?;
    let gate = |name: &str, count: u64, path: &Path| -> Result<Value> {
        Ok(json!({
            "name": name, "executed": true, "status": "passed", "count": count,
            "evidence_path": path,
            "sha256": tools::hash_file(path)?,
        }))
    };
    let fixture_path = artifacts.join("fixtures.json");
    let transport_path = artifacts.join("transport.json");
    let fuzz_path = artifacts.join("fuzz.json");
    let mutant_path = artifacts.join("mutants.json");
    let fuzz_cases: u64 = fuzz_observed
        .values()
        .map(|outcomes| outcomes.values().sum::<u64>())
        .sum();
    let gates = vec![
        gate("baseline", cases.len() as u64, &baseline_evidence)?,
        gate("fixtures", genuine_fixture_cases, &fixture_path)?,
        gate("transport", transport_count, &transport_path)?,
        gate("fuzz", fuzz_cases, &fuzz_path)?,
        gate("mutants", REQUIRED_MUTANTS.len() as u64, &mutant_path)?,
    ];
    let executions = u64::try_from(cases.len())?
        .checked_add(transport_count)
        .and_then(|total| total.checked_add(fuzz_cases))
        .and_then(|total| total.checked_add(REQUIRED_MUTANTS.len() as u64))
        .context("context execution count overflow")?;
    let control = config.root.join("lean/.lake/build/bin/context_control");
    let transport_observation: Value = serde_json::from_slice(&fs::read(&transport_path)?)?;
    let fuzz_observation: Value = serde_json::from_slice(&fs::read(&fuzz_path)?)?;
    let mutation_observation: Value = serde_json::from_slice(&fs::read(&mutant_path)?)?;
    let summary = json!({
        "schema_version": 1,
        "domain": "context",
        "status": "passed",
        "executions": executions,
        "profile": {
            "id": identities.value["profile_json"]["profile_id"],
            "path": PROFILE,
            "sha256": identities.value["profile_sha256"],
        },
        "source_identities": identities.value,
        "artifacts": {
            "worker":{"path":worker.candidate,"sha256":tools::hash_file(&worker.candidate)?},
            "control":{"path":control,"sha256":tools::hash_file(&control)?},
            "provider":{"path":worker.oracle,"sha256":tools::hash_file(&worker.oracle)?},
        },
        "families": families,
        "actual_baseline_observations": baseline_observations,
        "actual_outcomes_per_operation": observed,
        "actual_outcome_totals": observed_totals,
        "baseline_cases_per_operation": per_operation,
        "fuzz_observed_outcomes_per_operation": fuzz_observed,
        "independently_asserted_controls": independently_asserted,
        "independently_asserted_outcomes": independently_asserted_outcomes,
        "genuine_fixture_cases": genuine_fixture_cases,
        "actual_transport_observation": transport_observation,
        "actual_fuzz_observation": fuzz_observation,
        "actual_mutation_observation": mutation_observation,
        "gates": gates,
    });
    fs::write(
        artifacts.join("summary.json"),
        serde_json::to_vec_pretty(&summary)?,
    )?;
    Ok(summary)
}

fn worker_config(config: &Config) -> Config {
    let mut worker = config.clone();
    worker.candidate = config
        .root
        .join("lean/.lake/build/bin/context_worker");
    worker.oracle = config.target.join("release/context-oracle");
    worker.limits.max_file_bytes = context_wire::MAX_BYTES;
    worker
}

fn context_oracle_source(root: &Path) -> Result<String> {
    tools::tree_hash(
        root,
        &[
            "crates/context-oracle",
            "crates/validation-core",
            "scripts/build-zebra-adapter.sh",
            "Cargo.toml",
            "toolchains.lock.toml",
        ],
    )
}

fn context_runner_source(root: &Path) -> Result<String> {
    tools::tree_hash(
        root,
        &[
            "crates/validation-runner",
            "crates/validation-core",
            "Cargo.toml",
            "Cargo.lock",
        ],
    )
}

fn identities(config: &Config) -> Result<Identities> {
    let profile = config.root.join(PROFILE);
    let profile_bytes = fs::read(&profile).with_context(|| {
        format!(
            "required immutable contextual profile {} is missing",
            profile.display()
        )
    })?;
    let profile_value: Value =
        serde_json::from_slice(&profile_bytes).context("contextual profile is not valid JSON")?;
    ensure!(
        profile_value.is_object(),
        "contextual profile must be a JSON object"
    );
    let reference_revision = tools::validate_zebra_source(config)?;
    ensure!(
        profile_value["source"]["revision"].as_str() == Some(reference_revision),
        "contextual profile revision differs from the qualified reference source"
    );
    let profile_hash: [u8; 32] = Sha256::digest(&profile_bytes).into();
    Ok(Identities {
        profile_hash,
        value: json!({
            "profile": PROFILE,
            "profile_sha256": hex::encode(profile_hash),
            "platform": format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
            "lean_source_sha256": tools::candidate_source(&config.root)?,
            "oracle_source_sha256": context_oracle_source(&config.root)?,
            "runner_source_sha256": context_runner_source(&config.root)?,
            "profile_json": profile_value,
        }),
    })
}

/// Builds the contextual production worker, test control worker, and pinned oracle.
pub fn build_workers(config: &Config) -> Result<()> {
    let artifacts = artifacts(config);
    fs::create_dir_all(&artifacts)?;
    prepare_workers(config, &artifacts).map(|_| ())
}

fn prepare_workers(config: &Config, artifacts: &Path) -> Result<Config> {
    let worker = worker_config(config);
    let builds = artifacts.join("build");
    fs::create_dir_all(&builds)?;
    let run = |label: &str, cwd: &Path, executable: &Path, args: Vec<String>| -> Result<()> {
        let invocation = process::supervise_at(
            &worker,
            cwd,
            executable,
            &args,
            None,
            0,
            Duration::from_secs(3600),
        );
        fs::write(
            builds.join(format!("{label}.json")),
            serde_json::to_vec_pretty(&invocation)?,
        )?;
        fs::write(
            builds.join(format!("{label}.stdout.bin")),
            &invocation.stdout,
        )?;
        fs::write(
            builds.join(format!("{label}.stderr.bin")),
            &invocation.stderr,
        )?;
        ensure!(
            invocation.success(),
            "contextual {label} build failed: {:?}",
            invocation.detail
        );
        Ok(())
    };
    run(
        "context-worker",
        &config.root.join("lean"),
        Path::new("lake"),
        vec!["build".into(), "context_worker".into()],
    )?;
    run(
        "context-control",
        &config.root.join("lean"),
        Path::new("lake"),
        vec!["build".into(), "context_control".into()],
    )?;
    run(
        "context-oracle",
        &config.root,
        Path::new("bash"),
        vec!["scripts/build-zebra-adapter.sh".into(), "context".into()],
    )?;
    let mutant = config
        .root
        .join("lean/.lake/build/bin/context_control");
    ensure!(
        worker.candidate.is_file(),
        "context Lean worker was not produced"
    );
    ensure!(mutant.is_file(), "context Lean control worker was not produced");
    ensure!(worker.oracle.is_file(), "context Zebra oracle was not produced");
    fs::write(
        artifacts.join("worker-identities.json"),
        serde_json::to_vec_pretty(&json!({
            "profile": PROFILE,
            "profile_sha256": tools::hash_file(&config.root.join(PROFILE))?,
            "lean_source_sha256": tools::candidate_source(&config.root)?,
            "oracle_source_sha256": context_oracle_source(&config.root)?,
            "candidate": worker.candidate.clone(),
            "candidate_sha256": tools::hash_file(&worker.candidate)?,
            "mutant": mutant.clone(),
            "mutant_sha256": tools::hash_file(&mutant)?,
            "oracle": worker.oracle.clone(),
            "oracle_sha256": tools::hash_file(&worker.oracle)?,
        }))?,
    )?;
    Ok(worker)
}

fn export_fixtures(
    config: &Config,
    artifacts: &Path,
    identities: &Identities,
) -> Result<(Vec<ContextCase>, u64)> {
    let output = artifacts.join("fixtures.json");
    if output.exists() {
        fs::remove_file(&output)?;
    }
    let invocation = process::supervise(
        config,
        &config.oracle,
        &[
            "fixtures".into(),
            config.root.to_string_lossy().into_owned(),
            output.to_string_lossy().into_owned(),
        ],
        Some(&output),
        FIXTURE_CAP,
        Duration::from_secs(600),
    );
    fs::write(
        artifacts.join("fixture-export-invocation.json"),
        serde_json::to_vec_pretty(&invocation)?,
    )?;
    fs::write(
        artifacts.join("fixture-export-stdout.bin"),
        &invocation.stdout,
    )?;
    fs::write(
        artifacts.join("fixture-export-stderr.bin"),
        &invocation.stderr,
    )?;
    ensure!(
        invocation.success(),
        "genuine contextual fixture export failed: {:?}",
        invocation.detail
    );
    let document: Value = serde_json::from_slice(&fs::read(&output)?)?;
    ensure!(
        document.get("schema_version").and_then(Value::as_u64) == Some(1),
        "fixture schema mismatch"
    );
    ensure!(
        document
            .get("generator")
            .and_then(Value::as_object)
            .is_some(),
        "fixture generator provenance missing"
    );
    let fixtures = document
        .get("fixtures")
        .and_then(Value::as_array)
        .context("fixture list missing")?;
    let names: BTreeSet<&str> = fixtures
        .iter()
        .filter_map(|fixture| fixture.get("id")?.as_str())
        .collect();
    ensure!(
        REQUIRED_FIXTURES
            .iter()
            .all(|name| names.iter().any(|emitted| emitted == name))
            && fixtures.len() == REQUIRED_FIXTURES.len(),
        "fixture export must contain exactly the six required contextual families"
    );
    let genuine_count = u64::try_from(fixtures.len()).context("fixture count does not fit u64")?;
    let mut cases = Vec::new();
    for (index, fixture) in fixtures.iter().enumerate() {
        let id = fixture
            .get("id")
            .and_then(Value::as_str)
            .context("fixture without id")?;
        for field in ["transaction_hex", "transaction_sha256", "builder_inputs"] {
            ensure!(fixture.get(field).is_some(), "fixture {id} lacks {field}");
        }
        let payload_hex = fixture
            .get("accounting_payload_hex")
            .and_then(Value::as_str)
            .with_context(|| format!("fixture {id} lacks exact accounting payload"))?;
        let payload = hex::decode(payload_hex)
            .with_context(|| format!("fixture {id} has invalid accounting hex"))?;
        cases.push(one_case(
            &identities.profile_hash,
            format!("fixture/{index}/{id}"),
            context_wire::ACCOUNTING,
            payload.clone(),
        )?);
        if payload.len() >= 32 {
            for (label, offset, delta) in [
                ("ironwood-plus-one", payload.len() - 8, 1i64),
                ("ironwood-minus-one", payload.len() - 8, -1i64),
                ("deferred-plus-one", 21usize, 1i64),
                ("deferred-minus-one", 21usize, -1i64),
            ] {
                let mut altered = payload.clone();
                let current = i64::from_le_bytes(
                    altered[offset..offset + 8].try_into().expect("eight bytes"),
                );
                altered[offset..offset + 8]
                    .copy_from_slice(&current.saturating_add(delta).to_le_bytes());
                cases.push(one_case(
                    &identities.profile_hash,
                    format!("fixture/{index}/{id}/{label}"),
                    context_wire::ACCOUNTING,
                    altered,
                )?);
            }
        }
    }
    ensure!(
        !cases.is_empty(),
        "fixture export generated zero accounting comparisons"
    );
    Ok((cases, genuine_count))
}

fn one_case(
    profile: &[u8; 32],
    name: impl Into<String>,
    tag: u32,
    payload: Vec<u8>,
) -> Result<ContextCase> {
    let entries = vec![(1, tag, payload)];
    Ok(ContextCase {
        name: name.into(),
        frame: frame(profile, &entries)?,
        expected: None,
    })
}

fn frame(profile: &[u8; 32], entries: &[(u32, u32, Vec<u8>)]) -> Result<Vec<u8>> {
    let records: Vec<Record<'_>> = entries
        .iter()
        .map(|(id, tag, payload)| Record {
            id: *id,
            tag: *tag,
            payload,
        })
        .collect();
    let digest = context_wire::request_digest(profile, &records);
    context_wire::encode(context_wire::REQUEST_MAGIC, &digest, &records).map_err(|error| anyhow::anyhow!(error))
}

fn compare_semantic(
    config: &Config,
    identities: &Identities,
    case: &ContextCase,
    mutant: Option<&str>,
) -> Result<Outcome> {
    let request = context_wire::decode(&case.frame, context_wire::REQUEST_MAGIC)
        .map_err(anyhow::Error::msg)
        .context("runner generated invalid semantic contextual frame")?;
    let reference = process::worker(config, &config.oracle, &case.frame)?;
    let candidate = if let Some(name) = mutant {
        invoke(
            config,
            &config
                .root
                .join("lean/.lake/build/bin/context_control"),
            &[name.to_owned()],
            &case.frame,
        )?
    } else {
        process::worker(config, &config.candidate, &case.frame)?
    };
    let checked = (|| -> Result<Outcome> {
        ensure!(
            reference.success(),
            "oracle execution failure: {:?}",
            reference.detail
        );
        ensure!(
            candidate.success(),
            "candidate execution failure: {:?}",
            candidate.detail
        );
        let reference_bytes = reference
            .response
            .as_deref()
            .context("oracle omitted response")?;
        let candidate_bytes = candidate
            .response
            .as_deref()
            .context("candidate omitted response")?;
        let reference_frame = context_wire::validate_response(reference_bytes, &request)
            .map_err(|error| anyhow::anyhow!(error))?;
        let candidate_frame = context_wire::validate_response(candidate_bytes, &request)
            .map_err(|error| anyhow::anyhow!(error))?;
        validate_accept_payloads(&request, &reference_frame)?;
        validate_accept_payloads(&request, &candidate_frame)?;
        ensure!(
            reference_frame.records.len() == 1,
            "contextual comparison expected one response record"
        );
        let outcome =
            Outcome::try_from(reference_frame.records[0].tag).map_err(anyhow::Error::msg)?;
        if let Some(expected) = case.expected {
            ensure!(
                outcome == expected,
                "independent expected outcome for {} was not observed from the oracle",
                case.name
            );
        }
        ensure!(
            reference_bytes == candidate_bytes,
            "native contextual response mismatch"
        );
        Ok(outcome)
    })();
    match checked {
        Ok(outcome) => Ok(outcome),
        Err(error) => {
            retain_failure(
                config,
                identities,
                FailureInput {
                    name: &case.name,
                    frame: &case.frame,
                },
                &reference,
                &candidate,
                &format!("{error:#}"),
                mutant,
            )?;
            Err(error).with_context(|| format!("contextual semantic comparison {}", case.name))
        }
    }
}

fn validate_accept_payloads(request: &context_wire::Frame<'_>, response: &context_wire::Frame<'_>) -> Result<()> {
    for (wanted, got) in request.records.iter().zip(&response.records) {
        if got.tag != Outcome::Accept as u32 {
            continue;
        }
        let length = got.payload.len();
        match wanted.tag {
            context_wire::COMPACT_SIZE | context_wire::COMPACT_SIZE_64 => {
                ensure!(length == 12, "CompactSize accept payload length is invalid")
            }
            context_wire::AMOUNT | context_wire::ARITHMETIC => {
                ensure!(length == 8, "amount accept payload length is invalid")
            }
            context_wire::TRANSPARENT_OUTPUT => {
                ensure!(length >= 16, "transparent output response is truncated");
                let script =
                    u32::from_le_bytes(got.payload[8..12].try_into().expect("four bytes")) as usize;
                ensure!(
                    length == 16 + script,
                    "transparent output response length is invalid"
                );
            }
            context_wire::ACTIVATION => ensure!(length == 13, "activation accept payload length is invalid"),
            context_wire::ACCOUNTING | context_wire::TIMING => {
                ensure!(length == 0, "contextual accept response must be empty")
            }
            _ => bail!("unsupported request operation was accepted"),
        }
    }
    Ok(())
}

fn invoke(
    config: &Config,
    executable: &Path,
    prefix: &[String],
    request: &[u8],
) -> Result<Invocation> {
    let temporary = tempfile::Builder::new().prefix("zpoon-context-").tempdir()?;
    let input = temporary.path().join("request.bin");
    let output = temporary.path().join("response.bin");
    fs::write(&input, request)?;
    let mut arguments = prefix.to_vec();
    arguments.push(input.to_string_lossy().into_owned());
    arguments.push(output.to_string_lossy().into_owned());
    Ok(process::supervise(
        config,
        executable,
        &arguments,
        Some(&output),
        context_wire::MAX_BYTES,
        config.worker_timeout(executable),
    ))
}

struct FailureInput<'a> {
    name: &'a str,
    frame: &'a [u8],
}

fn retain_failure(
    config: &Config,
    identities: &Identities,
    input: FailureInput<'_>,
    reference: &Invocation,
    candidate: &Invocation,
    detail: &str,
    mutant: Option<&str>,
) -> Result<()> {
    let FailureInput { name, frame } = input;
    let digest = tools::hash_bytes(frame);
    let directory = artifacts(config)
        .join("failures")
        .join(format!("{}-{}", safe(name), &digest[..16]));
    fs::create_dir_all(&directory)?;
    fs::write(directory.join("request.bin"), frame)?;
    fs::write(
        directory.join("reference.json"),
        serde_json::to_vec_pretty(reference)?,
    )?;
    fs::write(
        directory.join("candidate.json"),
        serde_json::to_vec_pretty(candidate)?,
    )?;
    fs::write(directory.join("reference.stdout.bin"), &reference.stdout)?;
    fs::write(directory.join("reference.stderr.bin"), &reference.stderr)?;
    fs::write(directory.join("candidate.stdout.bin"), &candidate.stdout)?;
    fs::write(directory.join("candidate.stderr.bin"), &candidate.stderr)?;
    if let Some(bytes) = &reference.response {
        fs::write(directory.join("reference-response.bin"), bytes)?;
    }
    if let Some(bytes) = &candidate.response {
        fs::write(directory.join("candidate-response.bin"), bytes)?;
    }
    fs::write(
        directory.join("identities.json"),
        serde_json::to_vec_pretty(&json!({
            "source_and_profile": identities.value.clone(),
            "reference_binary_sha256": reference.executable_sha256.clone(),
            "candidate_binary_sha256": candidate.executable_sha256.clone(),
        }))?,
    )?;
    fs::write(directory.join("detail.txt"), detail)?;
    let reference_argv = vec![
        reference.executable.clone(),
        "request.bin".to_owned(),
        "fresh-reference.bin".to_owned(),
    ];
    let mut candidate_argv = vec![candidate.executable.clone()];
    if let Some(name) = mutant {
        candidate_argv.push(name.to_owned());
    }
    candidate_argv.extend(["request.bin".to_owned(), "fresh-candidate.bin".to_owned()]);
    fs::write(
        directory.join("replay.json"),
        serde_json::to_vec_pretty(&json!({
            "cwd": directory.to_string_lossy(),
            "request": "request.bin",
            "reference": {"argv": reference_argv, "output": "fresh-reference.bin",
                "sha256": reference.executable_sha256.clone()},
            "candidate": {"argv": candidate_argv, "output": "fresh-candidate.bin",
                "sha256": candidate.executable_sha256.clone()},
        }))?,
    )?;
    fs::write(directory.join("REPRODUCE.txt"),
        "Run the exact argv arrays in replay.json from this directory; they consume request.bin and create the named fresh outputs.\n")?;
    if let Some(mutant) = mutant {
        fs::write(directory.join("mutant.txt"), mutant)?;
    }
    Ok(())
}

fn safe(name: &str) -> String {
    name.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// Builds and invokes an actual native worker for rejection-classifier controls.
///
/// This worker is infrastructure-only: it recognizes contextual envelope syntax, exits
/// normally for a valid envelope, and emits the selected malformed-only
/// behavior for an invalid envelope. It is not used as consensus evidence.
fn malformed_only_worker_controls(config: &Config, valid_request: &[u8]) -> Result<u64> {
    const SOURCE: &str = r#"
use std::{
    collections::BTreeSet,
    fs,
    io::Write,
    process,
};

fn next_u32(bytes: &[u8], position: &mut usize) -> Option<u32> {
    let end = position.checked_add(4)?;
    let value = u32::from_le_bytes(bytes.get(*position..end)?.try_into().ok()?);
    *position = end;
    Some(value)
}

fn well_formed(bytes: &[u8]) -> bool {
    if bytes.len() < 44 || &bytes[..4] != b"BZPQ" {
        return false;
    }
    if u32::from_le_bytes(bytes[4..8].try_into().unwrap()) != 1 {
        return false;
    }
    let mut position = 40;
    let Some(count) = next_u32(bytes, &mut position) else {
        return false;
    };
    if count == 0 || count > 256 {
        return false;
    }
    let mut identifiers = BTreeSet::new();
    for _ in 0..count {
        let Some(identifier) = next_u32(bytes, &mut position) else {
            return false;
        };
        if next_u32(bytes, &mut position).is_none() || !identifiers.insert(identifier) {
            return false;
        }
        let Some(length) = next_u32(bytes, &mut position) else {
            return false;
        };
        let Ok(length) = usize::try_from(length) else {
            return false;
        };
        let Some(end) = position.checked_add(length) else {
            return false;
        };
        if end > bytes.len() {
            return false;
        }
        position = end;
    }
    position == bytes.len()
}

fn main() {
    let args = std::env::args().collect::<Vec<_>>();
    if args.len() != 4 {
        eprintln!("BZP_IO: expected MODE INPUT OUTPUT");
        process::exit(3);
    }
    let mode = &args[1];
    let input = match fs::read(&args[2]) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("BZP_IO: {error}");
            process::exit(3);
        }
    };
    if well_formed(&input) {
        if let Err(error) = fs::write(&args[3], b"healthy") {
            eprintln!("BZP_IO: {error}");
            process::exit(3);
        }
        return;
    }
    match mode.as_str() {
        "protocol" => eprintln!("BZP_PROTOCOL: deliberate malformed request"),
        "unexplained-2" => eprintln!("deliberate unexplained exit"),
        "io-diagnostic" => {
            eprintln!("BZP_IO: deliberate infrastructure failure");
            process::exit(3);
        }
        "excessive-logs-then-2" => {
            let mut stderr = std::io::stderr().lock();
            for _ in 0..17 {
                stderr.write_all(&[b'x'; 4096]).unwrap();
            }
        }
        _ => process::exit(4),
    }
    process::exit(2);
}
"#;

    let directory = artifacts(config).join("transport-controls");
    fs::create_dir_all(&directory)?;
    let source = directory.join("malformed-only-worker.rs");
    let binary = directory.join("malformed-only-worker");
    fs::write(&source, SOURCE)?;
    let compilation = process::supervise(
        config,
        Path::new("rustc"),
        &[
            source.to_string_lossy().into_owned(),
            "--edition=2021".into(),
            "-o".into(),
            binary.to_string_lossy().into_owned(),
        ],
        None,
        0,
        Duration::from_secs(60),
    );
    ensure!(
        compilation.success(),
        "building malformed-only contextual control worker failed: {:?}",
        compilation.detail
    );

    let protocol_mode = vec!["protocol".to_owned()];
    let healthy = invoke(config, &binary, &protocol_mode, valid_request)?;
    ensure!(
        healthy.success() && healthy.response.is_some(),
        "malformed-only control worker rejected a valid envelope"
    );

    let mut malformed = valid_request.to_vec();
    malformed[..4].copy_from_slice(b"NOPE");
    let mut bounded = config.clone();
    bounded.max_logs = bounded.max_logs.min(4096);
    for (name, mode, expected) in [
        ("valid-protocol-diagnostic", "protocol", true),
        ("unexplained-exit-2", "unexplained-2", false),
        ("io-diagnostic", "io-diagnostic", false),
        ("excessive-logs-then-2", "excessive-logs-then-2", false),
    ] {
        let mode = vec![mode.to_owned()];
        let active = if name == "excessive-logs-then-2" {
            &bounded
        } else {
            config
        };
        let invocation = invoke(active, &binary, &mode, &malformed)?;
        let classified =
            protocol_rejection::classify(&invocation, ORACLE_PROTOCOL_PREFIX).is_some();
        ensure!(
            classified == expected,
            "malformed-only control {name} classifier mismatch: code={:?} signal={:?} failure={:?}",
            invocation.exit_code,
            invocation.signal,
            invocation.failure
        );
        if name == "excessive-logs-then-2" {
            ensure!(
                invocation.failure == Some(process::FailureClass::OutputLimitExceeded),
                "excessive malformed-only control did not hit the configured log cap"
            );
        }
    }
    Ok(4)
}

fn transport_controls(config: &Config, identities: &Identities) -> Result<u64> {
    let seed = one_case(
        &identities.profile_hash,
        "transport-seed",
        context_wire::COMPACT_SIZE,
        vec![1],
    )?
    .frame;
    let mut controls = Vec::new();
    let mut bad_magic = seed.clone();
    bad_magic[..4].copy_from_slice(b"NOPE");
    controls.push(("bad-magic", bad_magic));
    let mut bad_version = seed.clone();
    bad_version[4..8].copy_from_slice(&2u32.to_le_bytes());
    controls.push(("bad-version", bad_version));
    controls.push(("truncated", seed[..20].to_vec()));
    let mut trailing = seed.clone();
    trailing.push(0);
    controls.push(("trailing", trailing));
    let healthy = frame(
        &identities.profile_hash,
        &[
            (1, context_wire::COMPACT_SIZE, vec![1]),
            (2, context_wire::AMOUNT, amount(false, 0)),
        ],
    )?;
    let mut duplicate = healthy.clone();
    let second_id = context_wire::HEADER_BYTES + 12 + 1;
    duplicate[second_id..second_id + 4].copy_from_slice(&1u32.to_le_bytes());
    controls.push(("duplicate-id", duplicate));
    let mut zero_count = seed.clone();
    zero_count[40..44].copy_from_slice(&0u32.to_le_bytes());
    controls.push(("zero-count", zero_count));
    for (name, request) in &controls {
        let reference = process::worker(config, &config.oracle, request)?;
        let candidate = process::worker(config, &config.candidate, request)?;
        let valid = protocol_rejection::classify(&reference, ORACLE_PROTOCOL_PREFIX).is_some()
            && protocol_rejection::classify(&candidate, LEAN_PROTOCOL_PREFIX).is_some();
        if !valid {
            retain_failure(
                config,
                identities,
                FailureInput {
                    name: &format!("transport/{name}"),
                    frame: request,
                },
                &reference,
                &candidate,
                "malformed transport did not produce matching documented protocol rejections",
                None,
            )?;
            bail!("contextual transport control {name} failed");
        }
    }
    let malformed_only_worker_count = malformed_only_worker_controls(config, &seed)?;

    let multi_request = frame(
        &identities.profile_hash,
        &[
            (11, context_wire::COMPACT_SIZE, vec![0xfd, 0xfd, 0x00]),
            (12, context_wire::AMOUNT, amount(false, 42)),
            (13, context_wire::TRANSPARENT_OUTPUT, transparent(1, &[0x51, 0xff])),
        ],
    )?;
    let multi_decoded =
        context_wire::decode(&multi_request, context_wire::REQUEST_MAGIC).map_err(anyhow::Error::msg)?;
    let reference = process::worker(config, &config.oracle, &multi_request)?;
    let candidate = process::worker(config, &config.candidate, &multi_request)?;
    let multi_checked = (|| -> Result<Vec<u8>> {
        ensure!(
            reference.success() && candidate.success(),
            "valid multi-record transport worker failure"
        );
        let reference_bytes = reference
            .response
            .as_deref()
            .context("oracle omitted multi-record response")?;
        let candidate_bytes = candidate
            .response
            .as_deref()
            .context("candidate omitted multi-record response")?;
        let response =
            context_wire::validate_response(reference_bytes, &multi_decoded).map_err(anyhow::Error::msg)?;
        context_wire::validate_response(candidate_bytes, &multi_decoded).map_err(anyhow::Error::msg)?;
        validate_accept_payloads(&multi_decoded, &response)?;
        ensure!(
            response.records.len() == 3 && reference_bytes == candidate_bytes,
            "valid multi-record transport did not preserve exact response bijection"
        );
        Ok(reference_bytes.to_vec())
    })();
    let response_bytes = match multi_checked {
        Ok(bytes) => bytes,
        Err(error) => {
            retain_failure(
                config,
                identities,
                FailureInput {
                    name: "transport/valid-multi-record",
                    frame: &multi_request,
                },
                &reference,
                &candidate,
                &format!("{error:#}"),
                None,
            )?;
            return Err(error);
        }
    };
    let response_frame =
        context_wire::decode(&response_bytes, context_wire::RESPONSE_MAGIC).map_err(anyhow::Error::msg)?;
    let wrong_order = context_wire::encode(
        context_wire::RESPONSE_MAGIC,
        &response_frame.digest,
        &[
            response_frame.records[1],
            response_frame.records[0],
            response_frame.records[2],
        ],
    )
    .map_err(anyhow::Error::msg)?;
    let mut duplicate_response = response_bytes.clone();
    duplicate_response[context_wire::HEADER_BYTES..context_wire::HEADER_BYTES + 4]
        .copy_from_slice(&12u32.to_le_bytes());
    let mut wrong_count = response_bytes.clone();
    wrong_count[40..44].copy_from_slice(&2u32.to_le_bytes());
    let mut wrong_digest = response_bytes.clone();
    wrong_digest[8] ^= 1;
    for (name, response) in [
        ("response-order", wrong_order),
        ("response-duplicate", duplicate_response),
        ("response-count", wrong_count),
        ("response-digest", wrong_digest),
    ] {
        if context_wire::validate_response(&response, &multi_decoded).is_ok() {
            retain_failure(
                config,
                identities,
                FailureInput {
                    name: &format!("transport/{name}"),
                    frame: &multi_request,
                },
                &reference,
                &candidate,
                "contextual response validator accepted malformed response",
                None,
            )?;
            bail!("contextual response validator accepted malformed {name}");
        }
    }
    let count = u64::try_from(controls.len() + 1 + 4)
        .context("transport control count does not fit u64")?
        .checked_add(malformed_only_worker_count)
        .context("malformed-only transport control count overflow")?;
    fs::write(
        artifacts(config).join("transport.json"),
        serde_json::to_vec_pretty(&json!({
            "executed": true, "status": "passed", "count": count,
            "malformed_request_controls": ["bad-magic", "bad-version", "truncated", "trailing", "duplicate-id", "zero-count"],
            "valid_multi_record": {
                "records": 3,
                "request_sha256": tools::hash_bytes(&multi_request),
                "response_sha256": tools::hash_bytes(&response_bytes),
                "candidate_response_exact": true,
            },
            "malformed_response_controls": ["response-order", "response-duplicate", "response-count", "response-digest"],
            "malformed_only_worker_controls": [
                "valid-protocol-diagnostic",
                "unexplained-exit-2",
                "io-diagnostic",
                "excessive-logs-then-2"
            ],
            "malformed_only_worker_valid_envelope_exits_normally": true,
        }))?,
    )?;
    Ok(count)
}

fn fuzz(
    config: &Config,
    identities: &Identities,
    seeds: &[ContextCase],
) -> Result<BTreeMap<u32, BTreeMap<u32, u64>>> {
    ensure!(!seeds.is_empty(), "zero generated contextual fuzz seeds");
    let started = Instant::now();
    let deadline = started + FUZZ_BUDGET;
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut generated = 0u64;
    let mut tags = BTreeSet::new();
    let mut observed = BTreeMap::<u32, BTreeMap<u32, u64>>::new();
    while Instant::now() < deadline {
        state ^= state << 7;
        state ^= state >> 9;
        state ^= state << 8;
        let tag = (generated as u32 % 8) + 1;
        let request = generated_payload(tag, state);
        let case = one_case(
            &identities.profile_hash,
            format!("fuzz/{generated}/op{tag}"),
            tag,
            request,
        )?;
        let outcome = compare_semantic(config, identities, &case, None)?;
        *observed
            .entry(tag)
            .or_default()
            .entry(outcome as u32)
            .or_default() += 1;
        generated += 1;
        tags.insert(tag);
    }
    let generation_elapsed_seconds = started.elapsed().as_secs_f64();
    ensure!(
        generation_elapsed_seconds >= FUZZ_BUDGET.as_secs_f64()
            && generated > 0
            && tags.len() == 8
            && (1..=8).all(|tag| observed
                .get(&tag)
                .is_some_and(|outcomes| !outcomes.is_empty())),
        "contextual native generated fuzz did not run meaningfully across operations 1..8"
    );
    let seed = &seeds[0].frame;
    let mut outer_mutations = Vec::new();
    let mut bad_magic = seed.clone();
    bad_magic[0] ^= 1;
    outer_mutations.push(("bad-magic", bad_magic));
    let mut bad_version = seed.clone();
    bad_version[4] ^= 1;
    outer_mutations.push(("bad-version", bad_version));
    outer_mutations.push(("truncated", seed[..seed.len() - 1].to_vec()));
    let mut trailing = seed.clone();
    trailing.push(0);
    outer_mutations.push(("trailing", trailing));
    for (name, request) in &outer_mutations {
        let reference = process::worker(config, &config.oracle, request)?;
        let candidate = process::worker(config, &config.candidate, request)?;
        if !(protocol_rejection::classify(&reference, ORACLE_PROTOCOL_PREFIX).is_some()
            && protocol_rejection::classify(&candidate, LEAN_PROTOCOL_PREFIX).is_some())
        {
            retain_failure(
                config,
                identities,
                FailureInput {
                    name: &format!("fuzz/outer/{name}"),
                    frame: request,
                },
                &reference,
                &candidate,
                "outer transport mutation was not rejected with its documented protocol diagnostic",
                None,
            )?;
            bail!("contextual outer fuzz mutation {name} failed");
        }
    }
    fs::write(
        artifacts(config).join("fuzz.json"),
        serde_json::to_vec_pretty(&json!({
            "executed": true, "status": "passed", "budget_seconds": FUZZ_BUDGET.as_secs(),
            "generation_elapsed_seconds": generation_elapsed_seconds,
            "generated": generated, "operations": tags, "observed_outcomes": observed,
            "outer_transport_mutations": outer_mutations.len(),
            "outer_transport_rejection": "documented-exit-2-diagnostic-no-response-no-signal",
        }))?,
    )?;
    Ok(observed)
}

fn mutants(config: &Config, identities: &Identities, cases: &[ContextCase]) -> Result<()> {
    let binary = config
        .root
        .join("lean/.lake/build/bin/context_control");
    ensure!(
        binary.is_file(),
        "context control worker is unavailable after the required context build"
    );
    let mut killed_names = Vec::new();
    let mut killer_evidence = Vec::new();
    for name in REQUIRED_MUTANTS {
        let mut killed = false;
        for case in cases {
            let request = context_wire::decode(&case.frame, context_wire::REQUEST_MAGIC).map_err(anyhow::Error::msg)?;
            let reference = process::worker(config, &config.oracle, &case.frame)?;
            let candidate = invoke(config, &binary, &[name.to_owned()], &case.frame)?;
            let semantic = (|| -> Result<bool> {
                ensure!(
                    reference.success() && candidate.success(),
                    "worker execution failure is not a mutant kill"
                );
                let reference_bytes = reference
                    .response
                    .as_deref()
                    .context("oracle omitted response")?;
                let candidate_bytes = candidate
                    .response
                    .as_deref()
                    .context("mutant omitted response")?;
                let reference_frame = context_wire::validate_response(reference_bytes, &request)
                    .map_err(|e| anyhow::anyhow!(e))?;
                let candidate_frame = context_wire::validate_response(candidate_bytes, &request)
                    .map_err(|e| anyhow::anyhow!(e))?;
                validate_accept_payloads(&request, &reference_frame)?;
                validate_accept_payloads(&request, &candidate_frame)?;
                Ok(reference_bytes != candidate_bytes)
            })();
            match semantic {
                Ok(true) => {
                    let record = artifacts(config).join("mutants");
                    fs::create_dir_all(&record)?;
                    let evidence_path = record.join(format!("{name}.json"));
                    fs::write(
                        &evidence_path,
                        serde_json::to_vec_pretty(&json!({
                            "executed": true,
                            "status": "passed",
                            "mutant": name,
                            "killed": true,
                            "healthy_baseline_matched": true,
                            "killer_case": case.name.clone(),
                            "killer_frame_hex": hex::encode(&case.frame),
                            "source_profile": identities.value.clone(),
                            "oracle": reference.clone(),
                            "mutant_worker": candidate.clone(),
                        }))?,
                    )?;
                    killer_evidence.push(json!({
                        "mutant": name,
                        "evidence_path": evidence_path,
                        "sha256": tools::hash_file(&evidence_path)?,
                    }));
                    killed = true;
                    break;
                }
                Ok(false) => {}
                Err(error) => {
                    retain_failure(
                        config,
                        identities,
                        FailureInput {
                            name: &format!("mutant/{name}/{}", case.name),
                            frame: &case.frame,
                        },
                        &reference,
                        &candidate,
                        &format!("non-semantic mutant failure: {error:#}"),
                        Some(name),
                    )?;
                    return Err(error).context("mutant protocol/compilation failure is not a kill");
                }
            }
        }
        ensure!(
            killed,
            "contextual semantic mutant {name} survived all healthy baseline comparisons"
        );
        killed_names.push(name);
    }
    fs::write(
        artifacts(config).join("mutants.json"),
        serde_json::to_vec_pretty(&json!({
            "executed": true, "status": "passed", "count": killed_names.len(), "killed": killed_names,
            "killer_evidence": killer_evidence,
            "mutant_binary_sha256": tools::hash_file(&binary)?,
        }))?,
    )?;
    Ok(())
}

