use crate::{
    process::{self, Config},
    tools,
};
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::Duration,
};
use validation_core::seeded_wire::{self, AcceptedTransition, ParentId, Plan, PreparationInput, ReadEntry};

mod fuzz_kernel;
mod fuzz_state;
mod fuzzing;
mod native_cases;
mod state_model;
mod storage_scenarios;

const BASE_PROFILE_PATH: &str = seeded_wire::BASE_PROFILE_PATH;
const PRIVATE_PROFILE_PATH: &str = seeded_wire::PRIVATE_PROFILE_PATH;
const FIXTURE_CAP: usize = 16 * 1024 * 1024;
const REQUIRED_MUTANTS: [&str; 10] = [
    "ignore-maturity",
    "ignore-parent",
    "ignore-journal-before",
    "ignore-plan-binding",
    "invent-results",
    "drop-duplicate-results",
    "drop-unexpected-results",
    "ignore-script-failure",
    "accept-stale-commit",
    "accept-stale-undo",
];

#[derive(Clone)]
struct Fixture {
    name: String,
    parent: ParentId,
    seed: Vec<ReadEntry>,
    block: seeded_wire::Block,
    expected: String,
}

#[derive(Clone)]
struct PreparedFixture {
    db: PathBuf,
    token: Value,
    input: PreparationInput,
    plan: Plan,
    transition: AcceptedTransition,
    reference_model: Value,
    source_observations: Value,
}

struct Identities {
    value: Value,
    profile: [u8; 32],
}

/// Runs the bounded seeded-transparent worker, storage backend, and native controls.
pub fn check(config: &Config) -> Result<Value> {
    run_inner(config)
}

fn artifacts(config: &Config) -> PathBuf {
    config.output_dir("seeded")
}

/// Runs a separately bounded seeded fuzz campaign.
pub fn fuzz(config: &Config, extended: bool, seed: Option<u64>) -> Result<()> {
    let artifacts = artifacts(config);
    fs::create_dir_all(&artifacts)?;
    let run_dir = tempfile::Builder::new()
        .prefix("fuzz-run-")
        .tempdir_in(&artifacts)?
        .keep();
    let identities = source_identities(config)?;
    let worker = prepare_workers(config, &run_dir)?;
    let binary_ids = binaries(&worker)?;
    let fixtures = export_fixtures(&worker, &run_dir)?;
    let report = fuzzing::run(
        &worker,
        &run_dir,
        &fixtures,
        &identities.value,
        &binary_ids,
        extended,
        seed.unwrap_or(fuzzing::DEFAULT_SEED),
    )?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

pub fn replay(config: &Config, path: &Path) -> Result<()> {
    let mut worker = config.clone();
    worker.candidate = config.root.join("lean/.lake/build/bin/seeded_worker");
    let report = fuzzing::replay(&worker, path)?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn run_inner(config: &Config) -> Result<Value> {
    let artifacts = artifacts(config);
    fs::create_dir_all(&artifacts)?;
    let summary = artifacts.join("summary.json");
    match fs::remove_file(&summary) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(error).context("invalidating previous seeded summary"),
    }
    let run_dir = tempfile::Builder::new()
        .prefix("run-")
        .tempdir_in(&artifacts)?
        .keep();
    let identities = source_identities(config)?;
    fs::write(
        run_dir.join("identities.json"),
        serde_json::to_vec_pretty(&identities.value)?,
    )?;
    let worker = prepare_workers(config, &run_dir)?;
    let binary_identities = binaries(&worker)?;
    let fixtures = export_fixtures(&worker, &run_dir)?;
    let mut fixture_observations = Vec::with_capacity(fixtures.len());
    for fixture in fixtures
        .iter()
        .filter(|fixture| fixture.expected != "scenario_only")
    {
        let observation = match fixture.expected.as_str() {
            "accept_baseline_and_private_pre_activation"
            | "baseline_accept_private_reject_maturity"
            | "accept_baseline_and_private" => maturity_fixture(&worker, &run_dir, fixture)?,
            _ => run_fixture(&worker, &run_dir, fixture)?,
        };
        fixture_observations.push(
            json!({"fixture":fixture.name,"expected":fixture.expected,"observation":observation}),
        );
    }
    let accepted = fixtures
        .iter()
        .find(|fixture| fixture.name == "signed-same-block-a-to-b")
        .context("missing signed dependency fixture")?;
    let native = native_cases::run(&worker, &run_dir, accepted)?;
    let scenarios = storage_scenarios::run(&worker, &run_dir, &fixtures, accepted)?;
    let killed = native
        .mutants
        .iter()
        .map(|entry| entry["name"].as_str().context("mutant name"))
        .collect::<Result<BTreeSet<_>>>()?;
    ensure!(
        killed == REQUIRED_MUTANTS.into_iter().collect()
            && native.mutants.iter().all(|entry| entry["killed"] == true),
        "seeded native semantic mutant inventory is incomplete"
    );
    let fuzz = fuzzing::run(
        &worker,
        &run_dir,
        &fixtures,
        &identities.value,
        &binary_identities,
        false,
        fuzzing::DEFAULT_SEED,
    )?;
    ensure!(
        source_identities(&worker)?.value == identities.value,
        "seeded source/profile identities changed during execution"
    );
    ensure!(
        binaries(&worker)? == binary_identities,
        "seeded binary identities changed during execution"
    );
    let executions = u64::try_from(
        fixture_observations.len()
            + native.cases.len()
            + native.transport.len()
            + native.mutants.len()
            + scenarios.len(),
    )?;
    ensure!(executions > 0, "seeded check ran zero semantic executions");
    let names = fixture_observations
        .iter()
        .filter_map(|value| value["fixture"].as_str())
        .chain(native.cases.iter().filter_map(|value| value["name"].as_str()))
        .chain(native.transport.iter().filter_map(|value| value["name"].as_str()))
        .chain(scenarios.iter().filter_map(|value| value["name"].as_str()))
        .collect::<Vec<_>>();
    let mut families = BTreeMap::<String, u64>::new();
    let mut record = |family: &str, observed: u64| {
        if observed > 0 {
            families.insert(family.to_owned(), observed);
        }
    };
    record("duplicate-spend", names.iter().filter(|name| name.contains("duplicate-spend")).count() as u64);
    record("future-reference", names.iter().filter(|name| name.contains("future-reference")).count() as u64);
    let commit_undo = names.iter().filter(|name| name.contains("commit-undo")).count() as u64;
    record("stale-commit", commit_undo);
    record("undo-restoration", commit_undo);
    record("p2pkh-valid-invalid", names.iter().filter(|name| name.contains("ecdsa")).count() as u64);
    record("sha256-hashlock-valid-invalid", names.iter().filter(|name| name.contains("sha256")).count() as u64);
    record("maturity-199-200-201", names.iter().filter(|name| name.contains("maturity-")).count() as u64);
    drop(record);
    let report = json!({
        "schema_version":1,
        "domain":"seeded",
        "status":"passed",
        "executions":executions,
        "families":families,
        "scope":"seeded transparent UTXO/complete-plan/atomic-storage kernel; no full block, history, shielded-state or node-admission claim",
        "source_identities":identities.value,
        "binary_identities":binary_identities,
        "profile_digest":hex::encode(identities.profile),
        "run_directory":run_dir,
        "fixtures":fixture_observations,
        "kernel_cases":native.cases,
        "scenarios":scenarios,
        "transport":native.transport,
        "coverage_counts":native.coverage_counts,
        "mutation_results":native.mutants,
        "fuzz":fuzz,
    });
    fs::write(
        run_dir.join("summary.json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    fs::write(summary, serde_json::to_vec_pretty(&report)?)?;
    println!(
        "seeded check: {} genuine fixtures, {} semantic control kills; {}",
        fixtures.len(),
        REQUIRED_MUTANTS.len(),
        run_dir.display()
    );
    Ok(report)
}

fn verify_profile(config: &Config, bytes: &[u8], expected: &str, package: u8) -> Result<Value> {
    let profile: Value = serde_json::from_slice(bytes)?;
    ensure!(
        profile["profile_id"] == expected && profile["profile_state"] == "immutable",
        "wrong seeded profile identity"
    );
    ensure!(
        profile["source"]["revision"] == tools::ZEBRA_COMMIT,
        "seeded source revision differs"
    );
    let routing = &profile["network_routing"];
    ensure!(
        routing["routing_kind"] == "configured_regtest"
            && routing["network_byte"] == 2
            && routing["nu5_activation_height"] == 1
            && routing["slow_start_interval"] == 0
            && routing["pre_blossom_halving_interval"] == 144
            && routing["package"] == package,
        "seeded manifest is not the compiled configured network/package"
    );
    let schedule = if package == 0 {
        json!([{"activation_height":0,"minimum_blocks":100}])
    } else {
        json!([{"activation_height":0,"minimum_blocks":100},{"activation_height":200,"minimum_blocks":101}])
    };
    ensure!(
        routing["maturity_schedule"] == schedule,
        "seeded manifest maturity does not match the compiled rule"
    );
    for source in profile["source"]["source_paths"]
        .as_array()
        .context("seeded source paths")?
    {
        let relative = source["path"].as_str().context("seeded source path")?;
        ensure!(
            Path::new(relative)
                .components()
                .all(|component| matches!(component, std::path::Component::Normal(_))),
            "nonrelative seeded authority path"
        );
        ensure!(
            tools::hash_file(&config.root.join("vendor/zebra").join(relative))?
                == source["sha256"].as_str().context("seeded source digest")?,
            "seeded reference source differs: {relative}"
        );
    }
    for lock in profile["dependency_locks"]
        .as_array()
        .context("seeded dependency locks")?
    {
        let relative = lock["path"].as_str().context("seeded lock path")?;
        ensure!(
            Path::new(relative)
                .components()
                .all(|component| matches!(component, std::path::Component::Normal(_))),
            "nonrelative seeded lock path"
        );
        ensure!(
            tools::hash_file(&config.root.join(relative))?
                == lock["sha256"].as_str().context("seeded lock digest")?,
            "seeded dependency lock differs: {relative}"
        );
    }
    Ok(profile)
}

fn source_identities(config: &Config) -> Result<Identities> {
    tools::validate_zebra_source(config)?;
    let bytes = fs::read(config.root.join(BASE_PROFILE_PATH))?;
    let private_bytes = fs::read(config.root.join(PRIVATE_PROFILE_PATH))?;
    let baseline = verify_profile(config, &bytes, "zebra-7.1.0-seeded-regtest-v2", 0)?;
    let private = verify_profile(config, &private_bytes, "zcash-seeded-test-maturity101-at-200-v2", 1)?;
    let profile: [u8; 32] = Sha256::digest(&bytes).into();
    Ok(Identities {
        profile,
        value: json!({
            "platform":format!("{}-{}",std::env::consts::OS,std::env::consts::ARCH),
            "baseline_profile":{"path":BASE_PROFILE_PATH,"sha256":hex::encode(profile),"json":baseline},
            "private_profile":{"path":PRIVATE_PROFILE_PATH,"sha256":tools::hash_bytes(&private_bytes),"json":private},
            "lean_source_sha256":tools::candidate_source(&config.root)?,
            "runner_source_sha256":tools::tree_hash(&config.root,&["crates/validation-runner","crates/validation-core","Cargo.toml","Cargo.lock","toolchains.lock.toml"] )?,
            "host_source_sha256":tools::tree_hash(&config.root,&["crates/seeded-provider","crates/validation-core","scripts/build-zebra-adapter.sh","toolchains.lock.toml"] )?,
            "fuzz_source_sha256":tools::tree_hash(&config.root,&["fuzz/Cargo.toml","fuzz/Cargo.lock","fuzz/fuzz_targets/seeded_request_codec.rs","fuzz/fuzz_targets/seeded_response_codec.rs"] )?,
            "root_lock_sha256":tools::hash_file(&config.root.join("Cargo.lock"))?,
            "context_oracle_lock_sha256":tools::hash_file(&config.root.join("crates/context-oracle/Cargo.lock"))?,
            "seeded_host_lock_sha256":tools::hash_file(&config.root.join("crates/seeded-provider/Cargo.lock"))?,
            "reference_revision":tools::ZEBRA_COMMIT,
            "reference_diff_sha256":tools::EMPTY_SHA,
        }),
    })
}

fn binaries(config: &Config) -> Result<Value> {
    Ok(json!({
        "worker":tools::hash_file(&config.candidate)?,
        "control":tools::hash_file(&config.root.join("lean/.lake/build/bin/seeded_control"))?,
        "host":tools::hash_file(&config.target.join("release/seeded-provider"))?,
        "runner":tools::hash_file(&std::env::current_exe()?)?,
    }))
}

fn prepare_workers(config: &Config, artifacts: &Path) -> Result<Config> {
    let mut worker = config.clone();
    worker.candidate = config.root.join("lean/.lake/build/bin/seeded_worker");
    worker.limits.max_file_bytes = seeded_wire::MAX_BYTES;
    for (name, cwd, executable, args) in [
        (
            "seeded-worker",
            config.root.join("lean"),
            "lake",
            vec!["build".into(), "seeded_worker".into()],
        ),
        (
            "seeded-control",
            config.root.join("lean"),
            "lake",
            vec!["build".into(), "seeded_control".into()],
        ),
        (
            "seeded-backend",
            config.root.clone(),
            "bash",
            vec!["scripts/build-zebra-adapter.sh".into(), "seeded".into()],
        ),
    ] {
        let got = process::supervise_at(
            &worker,
            &cwd,
            Path::new(executable),
            &args,
            None,
            0,
            Duration::from_secs(1800),
        );
        fs::write(
            artifacts.join(format!("build-{name}.json")),
            serde_json::to_vec_pretty(&got)?,
        )?;
        ensure!(
            got.success(),
            "seeded {name} build failed: {:?}; stdout={} stderr={}",
            got.detail,
            String::from_utf8_lossy(&got.stdout),
            String::from_utf8_lossy(&got.stderr)
        );
    }
    Ok(worker)
}

fn export_fixtures(config: &Config, artifacts: &Path) -> Result<Vec<Fixture>> {
    let output = artifacts.join("fixtures.json");
    let got = process::supervise(
        config,
        &config.target.join("release/seeded-provider"),
        &[
            "fixtures".into(),
            config.root.to_string_lossy().into_owned(),
            output.to_string_lossy().into_owned(),
        ],
        Some(&output),
        FIXTURE_CAP,
        Duration::from_secs(60),
    );
    fs::write(
        artifacts.join("fixture-export.json"),
        serde_json::to_vec_pretty(&got)?,
    )?;
    ensure!(
        got.success(),
        "seeded genuine fixture generation failed: {:?}; {}",
        got.detail,
        String::from_utf8_lossy(&got.stderr)
    );
    let value: Value =
        serde_json::from_slice(got.response.as_deref().context("fresh fixture output")?)?;
    let fixtures = value["cases"]
        .as_array()
        .context("seeded fixture array")?
        .iter()
        .chain(
            value["scenarios"]
                .as_array()
                .context("seeded scenario input array")?
                .iter(),
        )
        .map(|case| {
            Ok(Fixture {
                name: serde_json::from_value(case["name"].clone())?,
                parent: serde_json::from_value(case["parent"].clone())?,
                seed: serde_json::from_value(case["seed"].clone())?,
                block: serde_json::from_value(case["block"].clone())?,
                expected: serde_json::from_value(case["expected"].clone())?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        fixtures
            .iter()
            .any(|fixture| fixture.name == "signed-two-input-ecdsa-order"),
        "seeded missing genuine two-input ECDSA ordering fixture"
    );
    for required in [
        "signed-same-block-a-to-b",
        "signed-same-block-future-reference",
        "v5-same-txid-invalid-ecdsa-witness",
        "v5-same-txid-invalid-der-witness",
        "script-sha256-preimage-positive",
        "script-sha256-preimage-invalid",
        "maturity-candidate199-age100",
        "maturity-candidate200-age100",
        "maturity-candidate201-age100",
        "maturity-candidate201-age101",
        "maturity-coinbase-only-200",
        "state-missing-utxo-context",
        "state-distinct-txids-duplicate-spend",
        "state-duplicate-input",
        "state-output-collision",
        "state-negative-fee",
        "state-zero-fee",
        "state-coinbase-over-reward",
    ] {
        ensure!(
            fixtures.iter().any(|fixture| fixture.name == required),
            "seeded missing required real fixture {required}"
        );
    }
    fs::write(
        artifacts.join("fixture-provenance.json"),
        serde_json::to_vec_pretty(&value["provenance"])?,
    )?;
    Ok(fixtures)
}

fn host(
    config: &Config,
    db: &Path,
    request: Value,
    label: &str,
    artifacts: &Path,
) -> Result<Value> {
    let input = artifacts.join(format!("{label}-{}-request.json", uuid()));
    let output = artifacts.join(format!("{label}-{}-response.json", uuid()));
    fs::write(&input, serde_json::to_vec(&request)?)?;
    let args = vec![
        config.root.to_string_lossy().into_owned(),
        config.candidate.to_string_lossy().into_owned(),
        db.to_string_lossy().into_owned(),
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let got = process::supervise(
        config,
        &config.target.join("release/seeded-provider"),
        &args,
        Some(&output),
        FIXTURE_CAP,
        Duration::from_secs(10),
    );
    fs::write(
        artifacts.join(format!("{label}-{}-invocation.json", uuid())),
        serde_json::to_vec_pretty(&got)?,
    )?;
    ensure!(
        got.success(),
        "seeded host {label} infrastructure failure: {:?}; {}",
        got.detail,
        String::from_utf8_lossy(&got.stderr)
    );
    serde_json::from_slice(got.response.as_deref().context("fresh seeded host response")?)
        .context("decoding seeded host response")
}

fn uuid() -> String {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    format!(
        "{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )
}
fn status(value: &Value, expected: &str) -> Result<()> {
    ensure!(
        value["status"] == expected,
        "expected seeded {expected}, got {value}"
    );
    Ok(())
}
fn active(config: &Config, db: &Path, artifacts: &Path) -> Result<Value> {
    host(
        config,
        db,
        json!({"op":"snapshot","view":null,"points":[]}),
        "active",
        artifacts,
    )
}

fn points(fixture: &Fixture) -> BTreeSet<seeded_wire::OutPoint> {
    let mut points: BTreeSet<_> = fixture
        .seed
        .iter()
        .map(|entry| entry.point.clone())
        .collect();
    for transaction in &fixture.block.transactions {
        points.extend(
            transaction
                .inputs
                .iter()
                .filter(|input| !(input.point.hash == [0; 32] && input.point.index == u32::MAX))
                .map(|input| input.point.clone()),
        );
        points.extend(
            transaction
                .outputs
                .iter()
                .enumerate()
                .map(|(index, _)| seeded_wire::OutPoint {
                    hash: transaction.id,
                    index: index as u32,
                }),
        );
    }
    points
}
fn fixture_snapshot(
    config: &Config,
    db: &Path,
    fixture: &Fixture,
    artifacts: &Path,
) -> Result<Value> {
    host(
        config,
        db,
        json!({"op":"snapshot","view":null,"points":points(fixture)}),
        "fixture-state",
        artifacts,
    )
}
fn helper_agreement(observed: &Value, plan: &Plan) -> Result<()> {
    ensure!(
        observed["scope"]["full_state_oracle"] == false,
        "seeded helper scope widened"
    );
    ensure!(
        observed["baseline"]["fees"]["ok"] == true
            && observed["baseline"]["fees"]["zatoshis"].as_i64() == Some(plan.fees),
        "public source fees disagree with Lean: {observed}"
    );
    ensure!(
        observed["baseline"]["subsidy"]["ok"] == true
            && observed["baseline"]["subsidy"]["zatoshis"].as_i64() == Some(plan.subsidy),
        "public source subsidy disagrees with Lean: {observed}"
    );
    ensure!(
        observed["baseline"]["coinbase_accounting"]["ok"] == true,
        "public source reward rejects Lean-accepted state: {observed}"
    );
    for maturity in observed["baseline"]["maturity"]
        .as_array()
        .context("source maturity observations")?
    {
        ensure!(
            maturity["result"]["ok"] == true,
            "baseline public maturity rejects accepted input: {maturity}"
        );
    }
    Ok(())
}

fn prepared_fixture(
    config: &Config,
    artifacts: &Path,
    fixture: &Fixture,
    label: &str,
) -> Result<PreparedFixture> {
    let db = artifacts.join(format!("{label}-{}.sqlite", uuid()));
    status(
        &host(
            config,
            &db,
            json!({"op":"init","parent":fixture.parent,"utxos":fixture.seed}),
            "init",
            artifacts,
        )?,
        "initialized",
    )?;
    let mut prepared = host(
        config,
        &db,
        json!({"op":"prepare","block":fixture.block,"package":0}),
        "prepare",
        artifacts,
    )?;
    status(&prepared, "prepared")?;
    let input: PreparationInput = serde_json::from_value(prepared["input"].take())?;
    let plan: Plan = serde_json::from_value(prepared["plan"].take())?;
    let reference_model = state_model::check(&input, &plan)?;
    let expected = input
        .block
        .transactions
        .iter()
        .enumerate()
        .skip(1)
        .flat_map(|(tx_index, transaction)| {
            transaction
                .inputs
                .iter()
                .enumerate()
                .map(move |(input_index, _)| (tx_index as u32, input_index as u32))
        });
    let required = plan
        .jobs
        .iter()
        .filter(|job| job.kind == 1)
        .map(|job| (job.tx_index, job.input_index));
    ensure!(
        required.eq(expected),
        "canonical plan does not cover every original transparent input in order"
    );
    let token = prepared["token"].take();
    let mut finalized = host(
        config,
        &db,
        json!({"op":"finalize","token":token}),
        "finalize",
        artifacts,
    )?;
    status(&finalized, "finalized")?;
    let source_observations = finalized["source_observations"].take();
    helper_agreement(&source_observations, &plan)?;
    let transition = serde_json::from_value(finalized["transition"].take())?;
    Ok(PreparedFixture {
        db,
        token,
        input,
        plan,
        transition,
        reference_model,
        source_observations,
    })
}

fn rejection_code(expected: &str) -> Result<u32> {
    Ok(match expected {
        "reject_missing_context"
        | "reject_missing_utxo"
        | "reject_missing_utxo_future_reference" => seeded_wire::KernelError::MissingUtxo as u32,
        "reject_duplicate_spend" => seeded_wire::KernelError::DuplicateSpend as u32,
        "reject_output_collision" => seeded_wire::KernelError::OutputCollision as u32,
        "reject_negative_fee" => seeded_wire::KernelError::NegativeFee as u32,
        "reject_coinbase_reward" => seeded_wire::KernelError::CoinbaseReward as u32,
        _ => bail!("unrecognized required seeded fixture expectation {expected}"),
    })
}

fn run_fixture(config: &Config, artifacts: &Path, fixture: &Fixture) -> Result<Value> {
    if matches!(fixture.expected.as_str(), "accept" | "accept_zero_fee") {
        let prepared = prepared_fixture(config, artifacts, fixture, "fixture")?;
        if fixture.expected == "accept_zero_fee" {
            ensure!(
                prepared.plan.fees == 0,
                "zero-fee consensus fixture acquired a relay-policy minimum"
            );
        }
        let committed = host(
            config,
            &prepared.db,
            json!({"op":"commit","token":prepared.token}),
            "fixture-commit",
            artifacts,
        )?;
        status(&committed, "committed")?;
        return Ok(
            json!({"committed":committed,"plan":prepared.plan,"primitive_results":prepared.transition.results,"independent_state_model":prepared.reference_model,"source_observations":prepared.source_observations}),
        );
    }
    let db = artifacts.join(format!("reject-{}.sqlite", uuid()));
    status(
        &host(
            config,
            &db,
            json!({"op":"init","parent":fixture.parent,"utxos":fixture.seed}),
            "reject-init",
            artifacts,
        )?,
        "initialized",
    )?;
    let before = fixture_snapshot(config, &db, fixture, artifacts)?;
    let prepared = host(
        config,
        &db,
        json!({"op":"prepare","block":fixture.block,"package":0}),
        "reject-prepare",
        artifacts,
    )?;
    let (observed, expected) = if fixture.expected == "reject_script" {
        status(&prepared, "prepared")?;
        (
            host(
                config,
                &db,
                json!({"op":"finalize","token":prepared["token"]}),
                "reject-real-script",
                artifacts,
            )?,
            seeded_wire::KernelError::PrimitiveFailed as u32,
        )
    } else {
        (prepared, rejection_code(&fixture.expected)?)
    };
    status(&observed, "rejected")?;
    ensure!(
        observed["error"]["code"].as_u64() == Some(u64::from(expected)),
        "wrong semantic rejection for {}: {observed}",
        fixture.name
    );
    let after = fixture_snapshot(config, &db, fixture, artifacts)?;
    ensure!(
        before == after,
        "rejected seeded prepare/finalize changed tip or footprint UTXOs: {}",
        fixture.name
    );
    Ok(json!({"rejection":observed,"before":before,"after":after}))
}

fn maturity_fixture(config: &Config, artifacts: &Path, fixture: &Fixture) -> Result<Value> {
    let private_accepts = fixture.expected != "baseline_accept_private_reject_maturity";
    let mut observations = Vec::new();
    for (package, accepts) in [(0u8, true), (1u8, private_accepts)] {
        let db = artifacts.join(format!("maturity-{package}-{}.sqlite", uuid()));
        status(
            &host(
                config,
                &db,
                json!({"op":"init","parent":fixture.parent,"utxos":fixture.seed}),
                "maturity-init",
                artifacts,
            )?,
            "initialized",
        )?;
        let before = fixture_snapshot(config, &db, fixture, artifacts)?;
        let prepared = host(
            config,
            &db,
            json!({"op":"prepare","block":fixture.block,"package":package}),
            "maturity-prepare",
            artifacts,
        )?;
        let outcome = if accepts {
            status(&prepared, "prepared")?;
            let plan: Plan = serde_json::from_value(prepared["plan"].clone())?;
            let input: PreparationInput = serde_json::from_value(prepared["input"].clone())?;
            let reference_model = state_model::check(&input, &plan)?;
            let finalized = host(
                config,
                &db,
                json!({"op":"finalize","token":prepared["token"]}),
                "maturity-finalize",
                artifacts,
            )?;
            status(&finalized, "finalized")?;
            helper_agreement(&finalized["source_observations"], &plan)?;
            let committed = host(
                config,
                &db,
                json!({"op":"commit","token":prepared["token"]}),
                "maturity-commit",
                artifacts,
            )?;
            status(&committed, "committed")?;
            json!({"plan":plan,"finalized":finalized,"committed":committed,"independent_state_model":reference_model})
        } else {
            status(&prepared, "rejected")?;
            ensure!(
                prepared["error"]["code"] == seeded_wire::KernelError::ImmatureCoinbase as u32,
                "wrong private maturity rejection: {prepared}"
            );
            let after = fixture_snapshot(config, &db, fixture, artifacts)?;
            ensure!(after == before, "private maturity rejection mutated state");
            json!({"rejected":prepared,"before":before,"after":after})
        };
        observations
            .push(json!({"package":package,"expected_accept":accepts,"observation":outcome}));
    }
    Ok(json!({"candidate_height":fixture.parent.height+1,"packages":observations}))
}

fn native(
    config: &Config,
    executable: &Path,
    selector: Option<&str>,
    operation: u32,
    payload: Vec<u8>,
) -> Result<(u32, Vec<u8>)> {
    let profile: [u8; 32] = Sha256::digest(fs::read(config.root.join(BASE_PROFILE_PATH))?).into();
    let request = seeded_wire::request(&profile, operation, &payload).map_err(anyhow::Error::msg)?;
    let directory = tempfile::tempdir()?;
    let input = directory.path().join("request.bin");
    let output = directory.path().join("response.bin");
    fs::write(&input, &request)?;
    let mut args = Vec::new();
    if let Some(selector) = selector {
        args.push(selector.into());
    }
    args.extend([
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ]);
    let got = process::supervise(
        config,
        executable,
        &args,
        Some(&output),
        seeded_wire::MAX_BYTES,
        Duration::from_secs(10),
    );
    ensure!(
        got.success(),
        "native seeded infrastructure failure is not semantic rejection or a mutant kill: {:?}; {}",
        got.detail,
        String::from_utf8_lossy(&got.stderr)
    );
    let response = got.response.context("fresh native seeded response")?;
    let (outcome, payload) = seeded_wire::response(&response, &request).map_err(anyhow::Error::msg)?;
    Ok((outcome, payload.to_vec()))
}

