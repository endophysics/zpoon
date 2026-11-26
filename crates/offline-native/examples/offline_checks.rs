//! Run current configured-NU7 offline checks against the actual worker and a
//! separate pinned-Zebra full-Commit reference observation.
//!
//! The configured seed is explicitly trusted and unauthenticated. This example
//! retains its source comparison, raw projection, native receipts, and hostile
//! receipt controls without treating any of those premises as a proof of
//! genesis reachability or native cryptographic correctness.

use std::{
    collections::BTreeSet,
    error::Error,
    fs::{self, File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use offline_native::{
    profile,
    sha256,
    worker::{WorkerFinish, WorkerSession, WORKER_SCHEMA_VERSION},
    CandidateFixtureContext, CandidateOutcome, CanonicalOfflineInput, FixtureExpectation,
    FixtureFactory, FixtureScope, FullBlockFixture, NativeReference, OfflineLeanReasonCode,
    OfflineOperationalClass, OfflineRejectionSource, OfflineValidationOutcome, OfflineValidator, OfflineWorkerStage,
    SourceRejectionFamily, SourceRejectionPrecision, SourceStage,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use validation_core::offline::types::{
    OfflinePrimitiveErrorCode, OfflinePrimitiveInput, OfflinePrimitiveStage, OfflineSeedDto, OfflineStateDto,
};

type Result<T, E = Box<dyn Error + Send + Sync>> = std::result::Result<T, E>;

const DIRECT_TIMEOUT: Duration = Duration::from_secs(120);
const ALL_POOL_FIXTURE: &str = "nu7-sapling-orchard-ironwood-full-pow";
const CONTEXT_FIXTURE: &str = "nu7-transparent-p2sh-spend-full-pow";
const PIPE_LIVENESS_FIXTURE: &str = "nu7-transparent-coinbase-full-pow";

const NAMED_FIXTURES: &[&str] = &[
    "nu7-transparent-coinbase-full-pow",
    "nu7-transparent-p2sh-spend-full-pow",
    "nu7-invalid-transparent-p2sh-script",
    "nu7-sapling-orchard-ironwood-full-pow",
    "nu7-v5-sapling-orchard-full-pow",
    "nu7-v5-invalid-orchard-proof",
    "nu7-shielded-coinbase-sapling-ironwood-full-pow",
    "nu7-invalid-shielded-coinbase-zero-ovk-recovery",
    "nu7-invalid-sapling-spend-proof",
    "nu7-invalid-sapling-spend-authorizing-signature",
    "nu7-invalid-orchard-proof",
    "nu7-invalid-orchard-spend-authorizing-signature",
    "nu7-invalid-ironwood-proof",
    "nu7-invalid-ironwood-spend-authorizing-signature",
    "nu7-invalid-sapling-unpersisted-anchor",
    "nu7-invalid-orchard-unpersisted-anchor",
    "nu7-invalid-ironwood-unpersisted-anchor",
    "nu7-duplicate-sapling-nullifier",
    "nu7-duplicate-orchard-nullifier",
    "nu7-duplicate-ironwood-nullifier",
    "nu7-invalid-equihash-after-difficulty-filter",
    "nu7-invalid-ironwood-binding-signature",
    "nu7-invalid-chain-history-auth-commitment",
];

const INITIAL_BOUNDARIES: &[&str] = &[
    "nu63-candidate-99-outside-offline-domain",
    "nu7-activation-100-full-pow",
];

const CONTEXTUAL_BOUNDARIES: &[&str] = &[
    "context-nu63-99-outside-domain",
    "context-nu7-activation-100",
    "context-short-ordinary-mean-101",
    "context-first-ordinary-mean-103",
    "context-full-ordinary-mean-113",
    "context-invalid-zero-compact-target-113",
    "context-invalid-negative-compact-target-113",
    "context-invalid-overflow-compact-target-113",
    "context-invalid-unrepresentable-work-113",
    "context-compact-rounding-113",
    "context-negative-damping-113",
    "context-upper-timespan-clamp-113",
    "context-median-plus-one-113",
    "context-median-equality-113",
    "context-received-at-baseline-113",
    "context-received-at-plus-two-hours-one-113",
    "context-nsm-fee-rounding-101",
    "context-halving-before-660",
    "context-halving-at-661",
];

const SETUP_FIXTURES: &[&str] = &[
    "generated-102-source-time",
    "generated-103-plus-one-second",
    "generated-104-remined-equihash",
];

const CONTEXT_ARITHMETIC_CASES: &[&str] = &[
    "arithmetic-min-difficulty-before-start",
    "arithmetic-min-difficulty-gap-equality",
    "arithmetic-min-difficulty-gap-plus-one",
    "arithmetic-maximum-mtp-before-start",
    "arithmetic-maximum-mtp-at-start",
    "arithmetic-maximum-mtp-plus-one",
    "arithmetic-nsm-init-reissue",
    "arithmetic-nsm-fee-rounding",
    "arithmetic-nsm-max-money-boundary",
];

#[derive(Clone)]
struct ReceiptCache {
    fixture: &'static str,
    raw_block: Vec<u8>,
    input: OfflinePrimitiveInput,
    state: OfflineStateDto,
    jobs: Vec<Value>,
    results: Vec<Value>,
}

struct ProtocolRecord {
    request: Value,
    results: Option<Value>,
    responses: Vec<Value>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit: Value,
    transport_error: Option<String>,
    started: bool,
}

#[path = "offline_checks/context_probe.rs"]
mod context_probe;
#[path = "offline_checks/generated.rs"]
mod generated;
#[path = "offline_checks/runtime.rs"]
mod runtime;

use runtime::{GenerationStatistics, RuntimeObservations, WorkerIdentities};

#[tokio::main(flavor = "multi_thread", worker_threads = 4)]
async fn main() -> Result<()> {
    let mut arguments = std::env::args_os().skip(1);
    let usage = "expected PROFILE OFFLINE_WORKER OFFLINE_CONTEXT_PROBE FRESH_OUTPUT_DIR";
    let profile_path = PathBuf::from(arguments.next().ok_or(usage)?);
    let worker = required_worker_path(
        PathBuf::from(arguments.next().ok_or(usage)?),
        profile::OFFLINE_WORKER_NAME,
    )?;
    let context_probe = required_worker_path(
        PathBuf::from(arguments.next().ok_or(usage)?),
        profile::OFFLINE_CONTEXT_PROBE_NAME,
    )?;
    let output = PathBuf::from(arguments.next().ok_or(usage)?);
    if arguments.next().is_some() {
        return Err(usage.into());
    }
    if output.exists() {
        return Err(format!(
            "fresh output directory already exists: {}",
            output.display()
        )
        .into());
    }
    let native_agreement = profile::verify_selected_profile(&profile_path, &worker, &context_probe)?;
    let configuration_controls = native_agreement
        .controls()
        .into_iter()
        .map(serde_json::to_value)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    fs::create_dir(&output)?;
    let workers = WorkerIdentities::from_paths(&worker, &context_probe)?;
    let received_at = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let lean_configuration = context_probe::observe_runtime_configuration(&output, &context_probe)?;
    let mut runtime = RuntimeObservations::default();
    runtime.configuration = Some(native_agreement.bind_lean(lean_configuration.configuration)?);
    runtime.configuration_probe = Some(lean_configuration.receipt);
    runtime.configuration_controls = configuration_controls;
    runtime.persist(&output, received_at, &workers)?;

    eprintln!("building genuine configured-NU7 full-PoW fixture suite once");
    let suite = match FixtureFactory::build().await {
        Ok(suite) => suite,
        Err(error) => {
            runtime
                .operational_errors
                .push(format!("fixture_construction: {error}"));
            runtime.persist(&output, received_at, &workers)?;
            return Err(error.into());
        }
    };
    let named_fixtures = fixture_inventory(&suite);
    ensure_fixture_inventory(
        "named configured-NU7 fixtures",
        named_fixtures.iter().map(|fixture| fixture.name),
        NAMED_FIXTURES,
    )?;
    let mut accepted_baselines = BTreeSet::new();
    let mut all_pool_cache = None;
    let mut context_cache = None;
    for fixture in named_fixtures {
        eprintln!("observing configured-NU7 fixture {}", fixture.name);
        let baseline_accepted = named_fixture_baseline(fixture.name)
            .is_none_or(|baseline| accepted_baselines.contains(baseline));
        let observation = observe_fixture(
            &output,
            &worker,
            &fixture,
            received_at,
            None,
            baseline_accepted,
        )
        .await?;
        if observation.record.get("passed") == Some(&Value::Bool(true)) {
            if fixture.name == ALL_POOL_FIXTURE {
                all_pool_cache = observation.cache.clone();
            }
            if fixture.name == CONTEXT_FIXTURE {
                context_cache = observation.cache.clone();
            }
            if matches!(fixture.expectation, FixtureExpectation::Accept) {
                accepted_baselines.insert(fixture.name);
            }
        } else {
            runtime.operational_errors.push(format!(
                "fixture {} did not meet its direct expectation",
                fixture.name,
            ));
        }
        runtime.cases.push(observation.record);
        runtime.persist(&output, received_at, &workers)?;
    }

    let initial_boundaries = boundary_fixture_inventory(&suite);
    ensure_fixture_inventory(
        "initial activation boundaries",
        initial_boundaries.iter().map(|fixture| fixture.name),
        INITIAL_BOUNDARIES,
    )?;
    let mut activation_cache = None;
    for fixture in initial_boundaries {
        let observation = observe_fixture(
            &output,
            &worker,
            &fixture,
            received_at,
            None,
            true,
        )
        .await?;
        if observation.record.get("passed") == Some(&Value::Bool(true)) {
            if fixture.name == "nu7-activation-100-full-pow" {
                activation_cache = observation.cache.clone();
            }
            if matches!(fixture.expectation, FixtureExpectation::Accept) {
                accepted_baselines.insert(fixture.name);
            }
        } else {
            runtime.operational_errors.push(format!(
                "boundary fixture {} did not meet its direct expectation",
                fixture.name,
            ));
        }
        runtime.boundary_matrix.push(observation.record);
        runtime.persist(&output, received_at, &workers)?;
    }

    match activation_cache {
        Some(cache) => match observe_continuation(
            &output,
            &worker,
            &suite.activation_100,
            &cache,
            received_at,
        )
        .await
        {
            Ok(observation) => {
                if observation.get("passed") != Some(&Value::Bool(true)) {
                    runtime.operational_errors.push(
                        "accepted-state continuation did not preserve source/native equality"
                            .into(),
                    );
                }
                runtime.continuations.push(observation);
            }
            Err(error) => runtime
                .operational_errors
                .push(format!("continuation: {error}")),
        },
        None => runtime.operational_errors.push(
            "activation-100 accepted state was unavailable; continuation was not fabricated".into(),
        ),
    }
    runtime.persist(&output, received_at, &workers)?;

    match FixtureFactory::build_contextual_matrix().await {
        Ok(matrix) => {
            ensure_fixture_inventory(
                "contextual configured-NU7 boundaries",
                matrix.full_pow_rows.iter().map(|row| row.fixture.name),
                CONTEXTUAL_BOUNDARIES,
            )?;
            ensure_fixture_inventory(
                "direct context arithmetic",
                matrix.arithmetic_observations.iter().map(|observation| observation.name),
                CONTEXT_ARITHMETIC_CASES,
            )?;
            for row in matrix.full_pow_rows {
                eprintln!("observing context {} ({})", row.fixture.name, row.family);
                let baseline_accepted = row
                    .healthy_baseline
                    .is_none_or(|baseline| accepted_baselines.contains(baseline));
                let observation = observe_fixture(
                    &output,
                    &worker,
                    &row.fixture,
                    row.received_at,
                    None,
                    baseline_accepted,
                )
                .await?;
                if observation.record.get("passed") == Some(&Value::Bool(true)) {
                    if matches!(row.fixture.expectation, FixtureExpectation::Accept) {
                        accepted_baselines.insert(row.fixture.name);
                    }
                } else {
                    runtime.operational_errors.push(format!(
                        "contextual fixture {} did not meet its direct expectation",
                        row.fixture.name,
                    ));
                }
                runtime.boundary_matrix.push(observation.record);
                runtime.persist(&output, received_at, &workers)?;
            }
            for observation in matrix.arithmetic_observations {
                let record =
                    context_probe::observe_arithmetic(&output, &context_probe, &observation)?;
                if record.get("passed") != Some(&Value::Bool(true)) {
                    runtime.operational_errors.push(format!(
                        "direct arithmetic {} did not meet its scoped source/Lean relation",
                        observation.name,
                    ));
                }
                runtime.context_arithmetic.push(record);
                runtime.persist(&output, received_at, &workers)?;
            }
        }
        Err(error) => runtime
            .operational_errors
            .push(format!("context_matrix_construction: {error}")),
    }

    match setup_fixtures().await {
        Ok(fixtures) => {
            ensure_fixture_inventory(
                "fixed configured-NU7 setup",
                fixtures.iter().map(|fixture| fixture.name),
                SETUP_FIXTURES,
            )?;
            for fixture in fixtures {
                let observation = observe_fixture(
                    &output,
                    &worker,
                    &fixture,
                    received_at,
                    None,
                    true,
                )
                .await?;
                if observation.record.get("passed") == Some(&Value::Bool(true)) {
                    if matches!(fixture.expectation, FixtureExpectation::Accept) {
                        accepted_baselines.insert(fixture.name);
                    }
                } else {
                    runtime.operational_errors.push(format!(
                        "fixed setup fixture {} did not meet its direct expectation",
                        fixture.name,
                    ));
                }
                runtime.setup_cases.push(observation.record);
                runtime.persist(&output, received_at, &workers)?;
            }
        }
        Err(error) => runtime
            .operational_errors
            .push(format!("fixed_setup_construction: {error}")),
    }

    match generated::build_generated_population().await {
        Ok(population) => {
            runtime.generation = Some(GenerationStatistics::new(&population));
            for (row, fixture) in population.iter() {
                eprintln!("observing generated configured-NU7 input {}", row.name);
                let baseline_accepted = row
                    .healthy_baseline
                    .is_none_or(|baseline| accepted_baselines.contains(baseline));
                let observation = observe_fixture(
                    &output,
                    &worker,
                    fixture,
                    received_at,
                    None,
                    baseline_accepted,
                )
                .await?;
                if observation.record.get("passed") == Some(&Value::Bool(true)) {
                    if matches!(fixture.expectation, FixtureExpectation::Accept) {
                        accepted_baselines.insert(fixture.name);
                    }
                } else {
                    runtime.operational_errors.push(format!(
                        "generated input {} did not meet its direct expectation",
                        fixture.name,
                    ));
                }
                if let Some(statistics) = runtime.generation.as_mut() {
                    statistics.observe(&observation.record);
                }
                runtime.generated_campaign.push(observation.record);
                runtime.persist(&output, received_at, &workers)?;
            }
        }
        Err(error) => runtime
            .operational_errors
            .push(format!("generated_input_construction: {error}")),
    }

    match (all_pool_cache, context_cache) {
        (Some(all_pool), Some(context)) => {
            match run_adversarial_controls(&output, &worker, received_at, &all_pool, &context) {
                Ok(controls) => {
                    for control in controls {
                        if control.get("passed") != Some(&Value::Bool(true)) {
                            let name =
                                control.get("name").and_then(Value::as_str).unwrap_or("unnamed");
                            runtime
                                .operational_errors
                                .push(format!("adversarial control {name} did not fail closed"));
                        }
                        runtime.adversarial.push(control);
                        runtime.persist(&output, received_at, &workers)?;
                    }
                }
                Err(error) => runtime
                    .operational_errors
                    .push(format!("adversarial_control_setup: {error}")),
            }
        }
        _ => runtime.operational_errors.push(
            "accepted all-pool or transparent-context receipts were unavailable; hostile controls were not fabricated".into(),
        ),
    }
    runtime.persist(&output, received_at, &workers)?;
    if runtime.is_complete() {
        Ok(())
    } else {
        Err("offline checks did not produce a complete passed runtime report".into())
    }
}

struct FixtureObservation {
    record: Value,
    cache: Option<ReceiptCache>,
}

async fn observe_fixture(
    output: &Path,
    worker: &Path,
    fixture: &FullBlockFixture,
    received_at: u64,
    native_seed_override: Option<OfflineSeedDto>,
    healthy_baseline_accepted: bool,
) -> Result<FixtureObservation> {
    let directory = output.join(fixture.name);
    fs::create_dir(&directory)?;
    write_new_bytes(&directory.join("block.bin"), &fixture.raw_block)?;
    write_new_json(
        &directory.join("prefix.json"),
        &json!({
            "provenance": "unvalidated_checkpoint_bootstrap",
            "declared_trusted": true,
            "authenticated": false,
            "raw_blocks": fixture.seed.raw_blocks(),
        }),
    )?;

    let seed_result = fixture.export_seed().await;
    let (seed, seed_value, seed_error) = match seed_result {
        Ok(seed) => {
            let value = serde_json::to_value(&seed)?;
            (Some(seed), value, None)
        }
        Err(error) => (
            None,
            json!({"error": error.to_string()}),
            Some(error.to_string()),
        ),
    };
    write_new_json(&directory.join("seed.json"), &seed_value)?;
    let native_seed = native_seed_override.as_ref().or(seed.as_ref());

    let source_result = NativeReference::new(fixture.seed.clone())
        .validate_candidate(&fixture.raw_block)
        .await;
    let (source_outcome, source_error, source_state) = match &source_result {
        Ok(CandidateOutcome::Accepted(report)) => (
            Some(json!({"outcome": "accepted", "details": report})),
            None,
            report
                .state_effects
                .as_ref()
                .map(|effects| effects.post_commit_state.clone()),
        ),
        Ok(CandidateOutcome::Rejected {
            report,
            source_error,
            source_rejection,
        }) => (
            Some(json!({
                "outcome": "rejected",
                "details": {
                    "report": report,
                    "source_error": source_error,
                    "source_rejection": source_rejection,
                },
            })),
            None,
            None,
        ),
        Err(error) => (None, Some(error.to_string()), None),
    };
    let source_payload = json!({
        "schema_version": 1,
        "operation": "pinned_zebra_full_commit",
        "outcome": source_outcome,
        "error": source_error,
        "source_post_commit_state": source_state,
    });
    write_new_json(&directory.join("source.json"), &source_payload)?;

    let native_result = native_seed.map(|seed| {
        OfflineValidator::new(worker).validate(fixture.raw_block.clone(), seed.clone(), received_at)
    });
    let native_payload = match &native_result {
        Some(outcome) => json!({
            "schema_version": 2,
            "operation": "offline_native_validation",
            "outcome": serde_json::to_value(outcome)?,
            "error": Value::Null,
        }),
        None => json!({
            "schema_version": 2,
            "operation": "offline_native_validation",
            "outcome": Value::Null,
            "error": seed_error,
        }),
    };
    write_new_json(&directory.join("candidate.json"), &native_payload)?;

    let native_expectation = direct_native_expectation(fixture.expectation)?;
    let source_completed_expectation =
        source_matches_direct_expectation(&source_result, fixture.source_expectation);
    let native_completed_expectation =
        native_matches_direct_expectation(native_result.as_ref(), native_expectation);
    let native_receipts_complete =
        native_prepared_receipts_complete(native_result.as_ref(), native_expectation);
    let accepted_state_equal = match (&source_result, &native_result) {
        (
            Ok(CandidateOutcome::Accepted(report)),
            Some(OfflineValidationOutcome::Accepted { accepted }),
        ) => report
            .state_effects
            .as_ref()
            .map(|effects| state_equal(&effects.post_commit_state, &accepted.state))
            .unwrap_or(false),
        _ => false,
    };
    let expected_accept = matches!(fixture.expectation, FixtureExpectation::Accept);
    let worker_pipe_liveness = fixture.name == PIPE_LIVENESS_FIXTURE
        && matches!(&native_result, Some(OfflineValidationOutcome::Accepted { .. }));
    let executed = source_result.is_ok() && native_result.is_some();
    let passed = executed
        && source_completed_expectation
        && native_completed_expectation
        && native_receipts_complete
        && healthy_baseline_accepted
        && (!expected_accept || accepted_state_equal);

    let files = json!({
        "block": file_link(output, &directory.join("block.bin"))?,
        "seed": file_link(output, &directory.join("seed.json"))?,
        "prefix": file_link(output, &directory.join("prefix.json"))?,
        "source": file_link(output, &directory.join("source.json"))?,
        "candidate": file_link(output, &directory.join("candidate.json"))?,
    });
    let stages = source_stages(&source_result)?;
    let record = json!({
        "scope": fixture_scope(fixture.scope),
        "name": fixture.name,
        "profile_id": fixture.profile_id,
        "expected": {
            "source": fixture_expectation_value(fixture.source_expectation),
            "native": native_expectation_value(native_expectation),
        },
        "candidate_height": fixture.context.candidate_height,
        "context": {
            "profile_id": fixture.profile_id,
            "candidate_height": fixture.context.candidate_height,
            "parent_height": fixture.context.candidate_height.checked_sub(1),
            "received_at": received_at,
        },
        "seed_premise": {
            "declared_trusted": true,
            "authenticated": false,
            "scope": "seeded configured-NU7 offline validation only",
        },
        "executed": executed,
        "passed": passed,
        "accepted_state_equal": accepted_state_equal,
        "files": files,
        "source": source_payload,
        "native": native_payload,
        "checks": {
            "source_completed_expectation": source_completed_expectation,
            "native_completed_expectation": native_completed_expectation,
            "native_prepared_receipts_complete": native_receipts_complete,
            "source_full_commit_stages": stages,
            "worker_pipe_liveness": worker_pipe_liveness,
            "healthy_baseline_accepted": healthy_baseline_accepted,
        },
    });

    let cache = match native_result {
        Some(OfflineValidationOutcome::Accepted { accepted }) => Some(ReceiptCache {
            fixture: fixture.name,
            raw_block: fixture.raw_block.clone(),
            input: accepted.input,
            state: accepted.state,
            jobs: accepted
                .jobs
                .iter()
                .map(serde_json::to_value)
                .collect::<std::result::Result<_, _>>()?,
            results: accepted
                .results
                .iter()
                .map(serde_json::to_value)
                .collect::<std::result::Result<_, _>>()?,
        }),
        _ => None,
    };
    Ok(FixtureObservation { record, cache })
}

fn fixture_inventory(suite: &offline_native::FixtureSuite) -> Vec<FullBlockFixture> {
    vec![
        suite.transparent.clone(),
        suite.transparent_p2sh_spend.clone(),
        suite.invalid_transparent_p2sh_script.clone(),
        suite.sapling_orchard_ironwood.clone(),
        suite.sapling_orchard_v5.clone(),
        suite.invalid_v5_orchard_proof.clone(),
        suite.shielded_coinbase_sapling_ironwood.clone(),
        suite.invalid_shielded_coinbase_recovery.clone(),
        suite.invalid_sapling_spend_proof.clone(),
        suite.invalid_sapling_spend_authorizing_signature.clone(),
        suite.invalid_orchard_proof.clone(),
        suite.invalid_orchard_spend_authorizing_signature.clone(),
        suite.invalid_ironwood_proof.clone(),
        suite.invalid_ironwood_spend_authorizing_signature.clone(),
        suite.invalid_sapling_anchor.clone(),
        suite.invalid_orchard_anchor.clone(),
        suite.invalid_ironwood_anchor.clone(),
        suite.duplicate_sapling_nullifier.clone(),
        suite.duplicate_orchard_nullifier.clone(),
        suite.duplicate_ironwood_nullifier.clone(),
        suite.invalid_equihash.clone(),
        suite.invalid_ironwood_binding_signature.clone(),
        suite.invalid_chain_history_commitment.clone(),
    ]
}

fn named_fixture_baseline(name: &str) -> Option<&'static str> {
    match name {
        "nu7-invalid-transparent-p2sh-script" => Some("nu7-transparent-p2sh-spend-full-pow"),
        "nu7-v5-invalid-orchard-proof" => Some("nu7-v5-sapling-orchard-full-pow"),
        "nu7-invalid-shielded-coinbase-zero-ovk-recovery" => {
            Some("nu7-shielded-coinbase-sapling-ironwood-full-pow")
        }
        "nu7-invalid-sapling-spend-proof"
        | "nu7-invalid-sapling-spend-authorizing-signature"
        | "nu7-invalid-orchard-proof"
        | "nu7-invalid-orchard-spend-authorizing-signature"
        | "nu7-invalid-ironwood-proof"
        | "nu7-invalid-ironwood-spend-authorizing-signature"
        | "nu7-invalid-sapling-unpersisted-anchor"
        | "nu7-invalid-orchard-unpersisted-anchor"
        | "nu7-invalid-ironwood-unpersisted-anchor"
        | "nu7-duplicate-sapling-nullifier"
        | "nu7-duplicate-orchard-nullifier"
        | "nu7-duplicate-ironwood-nullifier"
        | "nu7-invalid-equihash-after-difficulty-filter"
        | "nu7-invalid-ironwood-binding-signature"
        | "nu7-invalid-chain-history-auth-commitment" => {
            Some("nu7-sapling-orchard-ironwood-full-pow")
        }
        _ => None,
    }
}

fn boundary_fixture_inventory(suite: &offline_native::FixtureSuite) -> Vec<FullBlockFixture> {
    vec![suite.outside_nu7_99.clone(), suite.activation_100.clone()]
}

async fn setup_fixtures() -> Result<Vec<FullBlockFixture>> {
    Ok(vec![
        FixtureFactory::build_transparent_with_context(
            "generated-102-source-time",
            FixtureScope::Setup,
            CandidateFixtureContext::source_time(102, 0xa2),
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?,
        FixtureFactory::build_transparent_with_context(
            "generated-103-plus-one-second",
            FixtureScope::Setup,
            CandidateFixtureContext {
                candidate_height: 103,
                domain: 0xa3,
                time_offset_seconds: 1,
            },
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?,
        FixtureFactory::build_transparent_with_context(
            "generated-104-remined-equihash",
            FixtureScope::Setup,
            CandidateFixtureContext::source_time(104, 0xa4),
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?,
    ])
}

async fn observe_continuation(
    output: &Path,
    worker: &Path,
    predecessor: &FullBlockFixture,
    predecessor_cache: &ReceiptCache,
    received_at: u64,
) -> Result<Value> {
    let fixture = FixtureFactory::build_transparent_continuation(
        predecessor,
        "nu7-activation-100-continuation-101",
        0xc1,
    )
    .await?;
    let mut native_seed = predecessor_cache.input.seed.clone();
    native_seed.state = predecessor_cache.state.clone();
    let native_seed = rebind_seed_snapshot(native_seed)?;
    let seed_state_bound = state_equal(&native_seed.state, &predecessor_cache.state);
    let source_prefix_bound = fixture
        .seed
        .raw_blocks()
        .last()
        .is_some_and(|raw| raw == &predecessor.raw_block);
    let observation = observe_fixture(
        output,
        worker,
        &fixture,
        received_at,
        Some(native_seed),
        true,
    )
    .await?;
    let mut record = observation.record;
    let predecessor_state = serde_json::to_value(&predecessor_cache.state)?;
    let predecessor_state_sha256 = hex::encode(sha256(&canonical_json_bytes(&predecessor_state)?));
    record["scope"] = json!("continuation");
    record["context"] = json!({
        "profile_id": fixture.profile_id,
        "candidate_height": fixture.context.candidate_height,
        "parent_height": fixture.context.candidate_height.checked_sub(1),
        "received_at": received_at,
        "predecessor_name": predecessor.name,
        "predecessor_height": predecessor.context.candidate_height,
        "predecessor_native_state_sha256": predecessor_state_sha256,
    });
    record["checks"]["accepted_predecessor_state_bound"] = json!(seed_state_bound);
    record["checks"]["source_prefix_continuation"] = json!(source_prefix_bound);
    let passed =
        record.get("passed") == Some(&Value::Bool(true)) && seed_state_bound && source_prefix_bound;
    record["passed"] = json!(passed);
    Ok(record)
}

fn fixture_scope(scope: FixtureScope) -> &'static str {
    match scope {
        FixtureScope::NamedFixture => "named_fixture",
        FixtureScope::BoundaryMatrix => "boundary_matrix",
        FixtureScope::Continuation => "continuation",
        FixtureScope::Setup => "setup",
        FixtureScope::Generated => "generated",
    }
}

#[derive(Clone, Copy)]
enum DirectNativeExpectation {
    Accepted,
    Unsupported,
    Primitive {
        stage: OfflinePrimitiveStage,
        code: OfflinePrimitiveErrorCode,
    },
    Lean {
        stage: OfflineWorkerStage,
        reason_code: OfflineLeanReasonCode,
    },
}

fn required_worker_path(path: PathBuf, expected_name: &str) -> Result<PathBuf> {
    let path = path.canonicalize()?;
    if !path.is_file() {
        return Err(format!(
            "{expected_name} must be a regular executable file: {}",
            path.display()
        )
        .into());
    }
    if path.file_name().and_then(|name| name.to_str()) != Some(expected_name) {
        return Err(format!(
            "expected executable named {expected_name}, got {}",
            path.display()
        )
        .into());
    }
    Ok(path)
}

fn ensure_fixture_inventory<'a>(
    label: &str,
    actual: impl Iterator<Item = &'a str>,
    expected: &[&str],
) -> Result<()> {
    let actual = actual.collect::<Vec<_>>();
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "{label} inventory changed: expected {:?}, observed {:?}",
            expected, actual
        )
        .into())
    }
}

fn fixture_expectation_value(expectation: FixtureExpectation) -> Value {
    match expectation {
        FixtureExpectation::Accept => json!({"outcome": "accepted"}),
        FixtureExpectation::Reject(target) => json!({"outcome": "rejected", "target": target}),
        FixtureExpectation::Unsupported(scope) => {
            json!({"outcome": "unsupported_profile_or_era", "scope": scope})
        }
    }
}

fn direct_native_expectation(
    expectation: FixtureExpectation,
) -> Result<DirectNativeExpectation> {
    let primitive = |stage, code| Ok(DirectNativeExpectation::Primitive { stage, code });
    let lean = |stage, reason_code| Ok(DirectNativeExpectation::Lean { stage, reason_code });
    match expectation {
        FixtureExpectation::Accept => Ok(DirectNativeExpectation::Accepted),
        FixtureExpectation::Unsupported(_) => Ok(DirectNativeExpectation::Unsupported),
        FixtureExpectation::Reject(target) => match target {
            "transparent_p2sh_script" => primitive(
                OfflinePrimitiveStage::TransparentScripts,
                OfflinePrimitiveErrorCode::Script,
            ),
            "v5_orchard_proof" | "orchard_proof" => primitive(
                OfflinePrimitiveStage::OrchardProofAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "coinbase_outputs_not_decryptable" => primitive(
                OfflinePrimitiveStage::CoinbaseRecovery,
                OfflinePrimitiveErrorCode::Coinbase,
            ),
            "sapling_spend_proof" => primitive(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "sapling_spend_authorizing_signature" => primitive(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "orchard_spend_authorizing_signature" => primitive(
                OfflinePrimitiveStage::OrchardProofAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "ironwood_proof" => primitive(
                OfflinePrimitiveStage::IronwoodProofAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "ironwood_spend_authorizing_signature" | "ironwood_binding_signature" => primitive(
                OfflinePrimitiveStage::IronwoodProofAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
            ),
            "unknown_sapling_anchor"
            | "unknown_orchard_anchor"
            | "unknown_ironwood_anchor" => lean(
                OfflineWorkerStage::LeanPrepare,
                OfflineLeanReasonCode::StateUnknownAnchor,
            ),
            "duplicate_sapling_nullifier"
            | "duplicate_orchard_nullifier"
            | "duplicate_ironwood_nullifier" => lean(
                OfflineWorkerStage::LeanPrepare,
                OfflineLeanReasonCode::StateDuplicateNullifier,
            ),
            "equihash_solution_is_valid" => {
                primitive(OfflinePrimitiveStage::Equihash, OfflinePrimitiveErrorCode::Proof)
            },
            "contextual_chain_history_commitment" => lean(
                OfflineWorkerStage::LeanFinalize,
                OfflineLeanReasonCode::InvalidCommitment,
            ),
            "compact_target_zero"
            | "compact_target_negative"
            | "compact_target_overflow"
            | "compact_target_unrepresentable_work" => {
                lean(OfflineWorkerStage::LeanPrepare, OfflineLeanReasonCode::HeaderArithmetic)
            },
            "header_time_median_equality" | "received_at_future_limit" => {
                lean(OfflineWorkerStage::LeanPrepare, OfflineLeanReasonCode::HeaderArithmetic)
            },
            _ => Err(format!("unrecognized direct native fixture target {target}").into()),
        },
    }
}

fn native_expectation_value(expectation: DirectNativeExpectation) -> Value {
    match expectation {
        DirectNativeExpectation::Accepted => json!({"outcome": "accepted"}),
        DirectNativeExpectation::Unsupported => {
            json!({"outcome": "unsupported_profile_or_era", "stage": "lean_prepare"})
        },
        DirectNativeExpectation::Primitive { stage, code } => json!({
            "outcome": "rejected",
            "source": "primitive",
            "stage": stage,
            "code": code,
        }),
        DirectNativeExpectation::Lean { stage, reason_code } => json!({
            "outcome": "rejected",
            "source": "lean",
            "stage": stage,
            "reason_code": reason_code,
        }),
    }
}

fn source_stages(
    source_result: &std::result::Result<CandidateOutcome, offline_native::ReferenceError>,
) -> Result<Value> {
    match source_result {
        Ok(CandidateOutcome::Accepted(report)) => Ok(serde_json::to_value(&report.stages)?),
        Ok(CandidateOutcome::Rejected { report, .. }) => Ok(serde_json::to_value(&report.stages)?),
        Err(_) => Ok(Value::Null),
    }
}

fn source_matches_direct_expectation(
    source_result: &std::result::Result<CandidateOutcome, offline_native::ReferenceError>,
    expectation: FixtureExpectation,
) -> bool {
    match (source_result, expectation) {
        (Ok(CandidateOutcome::Accepted(report)), FixtureExpectation::Accept) => {
            accepted_source_stages(report)
        }
        (
            Ok(CandidateOutcome::Rejected {
                report,
                source_rejection,
                ..
            }),
            FixtureExpectation::Reject(target),
        ) => {
            rejected_source_stages(report)
                && source_rejection_matches(
                    source_rejection.family,
                    source_rejection.precision,
                    target,
                )
        }
        _ => false,
    }
}

fn rejected_source_stages(report: &offline_native::ValidationReport) -> bool {
    report.stages.starts_with(&[
        SourceStage::ParsedRaw,
        SourceStage::CanonicalBytes,
        SourceStage::FullCommitRequested,
    ])
}

fn source_rejection_matches(
    observed_family: SourceRejectionFamily,
    observed_precision: SourceRejectionPrecision,
    target: &str,
) -> bool {
    let observed = (observed_family, observed_precision);
    // Zebra may emit an exact authorization error or its upstream batch error.
    // The granular provider still has to reject at the fixture's specific job.
    let signature = (SourceRejectionFamily::ShieldedSignature, SourceRejectionPrecision::Exact);
    let expected = match target {
        "transparent_p2sh_script" => Some((
            SourceRejectionFamily::TransparentScript,
            SourceRejectionPrecision::Exact,
        )),
        "v5_orchard_proof" | "orchard_proof" | "ironwood_proof" => Some((
            SourceRejectionFamily::OrchardOrIronwoodCryptographic,
            SourceRejectionPrecision::Batched,
        )),
        "coinbase_outputs_not_decryptable" => Some((
            SourceRejectionFamily::TransactionCoinbase,
            SourceRejectionPrecision::Exact,
        )),
        "sapling_spend_proof" => Some((
            SourceRejectionFamily::SaplingCryptographic,
            SourceRejectionPrecision::Batched,
        )),
        "sapling_spend_authorizing_signature" => {
            return observed == signature || observed == (
                SourceRejectionFamily::SaplingCryptographic, SourceRejectionPrecision::Batched);
        }
        "orchard_spend_authorizing_signature" | "ironwood_spend_authorizing_signature"
        | "ironwood_binding_signature" => {
            return observed == signature || observed == (
                SourceRejectionFamily::OrchardOrIronwoodCryptographic, SourceRejectionPrecision::Batched);
        }
        "unknown_sapling_anchor" => Some((
            SourceRejectionFamily::SaplingAnchor,
            SourceRejectionPrecision::Exact,
        )),
        "unknown_orchard_anchor" => Some((
            SourceRejectionFamily::OrchardAnchor,
            SourceRejectionPrecision::Exact,
        )),
        "unknown_ironwood_anchor" => Some((
            SourceRejectionFamily::IronwoodAnchor,
            SourceRejectionPrecision::Exact,
        )),
        "duplicate_sapling_nullifier" => Some((
            SourceRejectionFamily::SaplingNullifier,
            SourceRejectionPrecision::Exact,
        )),
        "duplicate_orchard_nullifier" => Some((
            SourceRejectionFamily::OrchardNullifier,
            SourceRejectionPrecision::Exact,
        )),
        "duplicate_ironwood_nullifier" => Some((
            SourceRejectionFamily::IronwoodNullifier,
            SourceRejectionPrecision::Exact,
        )),
        "equihash_solution_is_valid" => {
            Some((SourceRejectionFamily::Equihash, SourceRejectionPrecision::Exact))
        }
        "contextual_chain_history_commitment" => Some((
            SourceRejectionFamily::BlockCommitment,
            SourceRejectionPrecision::Exact,
        )),
        "header_difficulty" => Some((
            SourceRejectionFamily::HeaderDifficulty,
            SourceRejectionPrecision::Exact,
        )),
        "header_time" => {
            Some((SourceRejectionFamily::HeaderTime, SourceRejectionPrecision::Exact))
        }
        _ => None,
    };
    expected == Some(observed)
}

fn native_matches_direct_expectation(
    outcome: Option<&OfflineValidationOutcome>,
    expectation: DirectNativeExpectation,
) -> bool {
    match (outcome, expectation) {
        (Some(OfflineValidationOutcome::Accepted { .. }), DirectNativeExpectation::Accepted) => true,
        (
            Some(OfflineValidationOutcome::UnsupportedProfileOrEra { failure }),
            DirectNativeExpectation::Unsupported,
        ) => failure.stage == OfflineWorkerStage::LeanPrepare && !failure.reason.is_empty(),
        (
            Some(OfflineValidationOutcome::Rejected { rejection }),
            DirectNativeExpectation::Primitive { stage, code },
        ) => matches!(
            &rejection.source,
            OfflineRejectionSource::Primitive { error }
                if error.stage == stage && error.code == code
        ),
        (
            Some(OfflineValidationOutcome::Rejected { rejection }),
            DirectNativeExpectation::Lean { stage, reason_code },
        ) => matches!(
            &rejection.source,
            OfflineRejectionSource::Lean {
                stage: observed_stage,
                reason_code: observed_reason,
            } if *observed_stage == stage && *observed_reason == reason_code
        ),
        _ => false,
    }
}

fn native_prepared_receipts_complete(
    outcome: Option<&OfflineValidationOutcome>,
    expectation: DirectNativeExpectation,
) -> bool {
    match (outcome, expectation) {
        (Some(OfflineValidationOutcome::Accepted { accepted }), DirectNativeExpectation::Accepted) => {
            !accepted.jobs.is_empty() && accepted.jobs.len() == accepted.results.len()
        }
        (
            Some(OfflineValidationOutcome::Rejected { rejection }),
            DirectNativeExpectation::Primitive { .. },
        ) => rejection.results.len() < rejection.jobs.len()
            && rejection.jobs.get(rejection.results.len()).is_some(),
        (
            Some(OfflineValidationOutcome::Rejected { rejection }),
            DirectNativeExpectation::Lean {
                stage: OfflineWorkerStage::LeanPrepare,
                ..
            },
        ) => rejection.jobs.is_empty() && rejection.results.is_empty(),
        (
            Some(OfflineValidationOutcome::Rejected { rejection }),
            DirectNativeExpectation::Lean {
                stage: OfflineWorkerStage::LeanFinalize,
                ..
            },
        ) => !rejection.jobs.is_empty() && rejection.jobs.len() == rejection.results.len(),
        (
            Some(OfflineValidationOutcome::UnsupportedProfileOrEra { .. }),
            DirectNativeExpectation::Unsupported,
        ) => true,
        _ => false,
    }
}

fn accepted_source_stages(report: &offline_native::ValidationReport) -> bool {
    report.state_effects.is_some()
        && report.stages
            == vec![
                SourceStage::ParsedRaw,
                SourceStage::CanonicalBytes,
                SourceStage::FullCommitRequested,
                SourceStage::FullPowAndTransactionVerification,
                SourceStage::ContextualCommit,
            ]
}

fn state_equal(source: &OfflineStateDto, candidate: &OfflineStateDto) -> bool {
    canonical_state(source.clone()) == canonical_state(candidate.clone())
}

fn canonical_json_bytes(value: &Value) -> Result<Vec<u8>> {
    Ok(serde_json::to_vec(&canonical_json_value(value))?)
}

fn canonical_json_value(value: &Value) -> Value {
    match value {
        Value::Array(values) => Value::Array(values.iter().map(canonical_json_value).collect()),
        Value::Object(values) => {
            let mut entries = values.iter().collect::<Vec<_>>();
            entries.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
            let mut canonical = serde_json::Map::new();
            for (name, value) in entries {
                canonical.insert(name.clone(), canonical_json_value(value));
            }
            Value::Object(canonical)
        }
        _ => value.clone(),
    }
}

fn canonical_state(mut state: OfflineStateDto) -> OfflineStateDto {
    state.utxos.sort_by(|left, right| {
        (left.outpoint.txid, left.outpoint.index).cmp(&(right.outpoint.txid, right.outpoint.index))
    });
    for pool in [&mut state.sapling, &mut state.orchard, &mut state.ironwood] {
        pool.anchors.sort_unstable();
        pool.nullifiers.sort_unstable();
    }
    state
}

fn run_adversarial_controls(
    output: &Path,
    worker: &Path,
    received_at: u64,
    all_pool: &ReceiptCache,
    context: &ReceiptCache,
) -> Result<Vec<Value>> {
    let mut controls = Vec::new();
    let all_results = Value::Array(all_pool.results.clone());

    let material = [
        ("header_hash", "header_hash", Some("header")),
        ("equihash", "equihash", Some("header")),
        ("transaction_digests", "transaction_digests", None),
        (
            "transaction_merkle_root",
            "transaction_merkle_root",
            Some("header"),
        ),
        (
            "transparent_scripts_and_sigops",
            "transparent_scripts_and_sigops",
            Some("transparent"),
        ),
        ("sapling_bundle", "sapling_bundle", Some("sapling")),
        ("action_bundle_orchard", "action_bundle", Some("orchard")),
        ("action_bundle_ironwood", "action_bundle", Some("ironwood")),
        (
            "coinbase_recovery",
            "coinbase_recovery",
            Some("transparent"),
        ),
        (
            "note_commitment_append_sapling",
            "note_commitment_append",
            Some("sapling"),
        ),
        (
            "note_commitment_append_orchard",
            "note_commitment_append",
            Some("orchard"),
        ),
        (
            "note_commitment_append_ironwood",
            "note_commitment_append",
            Some("ironwood"),
        ),
        ("history_append", "history_append", Some("history")),
        ("auth_data_root", "auth_data_root", Some("auth_data")),
        ("block_commitment", "block_commitment", Some("header")),
    ];
    for (name, kind, pool) in material {
        let index = all_pool
            .jobs
            .iter()
            .position(|job| job_kind_matches(job, kind, pool))
            .ok_or_else(|| format!("all-pool receipt cache has no {name} required job"))?;
        let omitted = remove_result(&all_results, index)?;
        let protocol = direct_finalize(worker, &all_pool.input, received_at, omitted.clone(), None);
        controls.push(retain_protocol_control(
            output,
            &format!("omitted_kind_{name}"),
            "omitted_material",
            Some(kind),
            pool,
            json!({
                "cache": cache_provenance(all_pool),
                "omitted_job": all_pool.jobs[index],
                "receipt_execution": "genuine cached native receipt omitted; cryptography was not reexecuted",
            }),
            protocol,
        )?);
    }

    controls.push(retain_protocol_control(
        output,
        "omitted_actual_result",
        "omitted_result",
        None,
        None,
        json!({"cache": cache_provenance(all_pool), "omitted_result_index": 0}),
        direct_finalize(
            worker,
            &all_pool.input,
            received_at,
            remove_result(&all_results, 0)?,
            None,
        ),
    )?);

    let mut duplicate = result_array(&all_results)?.clone();
    duplicate.push(
        duplicate
            .first()
            .ok_or("empty all-pool result cache")?
            .clone(),
    );
    controls.push(retain_protocol_control(
        output,
        "duplicate_result",
        "duplicate_result",
        None,
        None,
        json!({"cache": cache_provenance(all_pool), "duplicate_result_index": 0}),
        direct_finalize(
            worker,
            &all_pool.input,
            received_at,
            Value::Array(duplicate),
            None,
        ),
    )?);

    let mut extra = result_array(&all_results)?.clone();
    let mut foreign = extra.first().ok_or("empty all-pool result cache")?.clone();
    flip_byte(value_at_mut(&mut foreign, &["binding", "seed_id"])?);
    extra.push(foreign);
    controls.push(retain_protocol_control(
        output,
        "extra_result",
        "extra_result",
        None,
        None,
        json!({"cache": cache_provenance(all_pool), "extra_result": "genuine receipt with foreign seed binding"}),
        direct_finalize(worker, &all_pool.input, received_at, Value::Array(extra), None),
    )?);

    let mut reordered = result_array(&all_results)?.clone();
    reordered.reverse();
    controls.push(retain_protocol_control(
        output,
        "reordered_results",
        "reordered_result",
        None,
        None,
        json!({"cache": cache_provenance(all_pool), "order": "reverse genuine receipt order"}),
        direct_finalize(
            worker,
            &all_pool.input,
            received_at,
            Value::Array(reordered),
            None,
        ),
    )?);

    controls.extend(metadata_controls(
        output,
        worker,
        received_at,
        all_pool,
        &all_results,
    )?);

    let auth_index = result_array(&all_results)?
        .iter()
        .position(has_auth_digest)
        .ok_or("all-pool receipt cache has no ZIP-244 auth digest")?;
    let mut wrong_auth = all_results.clone();
    flip_byte(value_at_mut(
        array_at_mut(&mut wrong_auth, auth_index)?,
        &["output", "data", "auth_digest"],
    )?);
    controls.push(retain_protocol_control(
        output,
        "altered_original_auth_digest",
        "original_auth_binding",
        Some("transaction_digests"),
        None,
        json!({"cache": cache_provenance(all_pool), "result_index": auth_index}),
        direct_finalize(worker, &all_pool.input, received_at, wrong_auth, None),
    )?);

    controls.push(retain_protocol_control(
        output,
        "replayed_genuine_receipt",
        "replay",
        None,
        None,
        json!({
            "request_cache": cache_provenance(all_pool),
            "replayed_receipt_cache": cache_provenance(context),
            "receipt_execution": "replayed genuine receipt cache; no cryptography reexecuted",
        }),
        direct_finalize(
            worker,
            &all_pool.input,
            received_at,
            Value::Array(context.results.clone()),
            None,
        ),
    )?);

    controls.push(context_binding_control(
        output,
        worker,
        received_at,
        context,
    )?);
    controls.extend(seed_frontier_controls(
        output,
        worker,
        received_at,
        all_pool,
    )?);
    controls.extend(transport_controls(
        output,
        worker,
        received_at,
        all_pool,
        &all_results,
    )?);
    controls.extend(native_prerequisite_controls(
        output,
        worker,
        received_at,
        all_pool,
    )?);
    Ok(controls)
}

#[derive(Clone, Copy)]
enum PrerequisiteOutcome {
    InputBoundary,
    IncompleteHeaderContext,
}

fn native_prerequisite_controls(
    root: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
) -> Result<Vec<Value>> {
    let mut controls = Vec::new();
    let base = cache.input.seed.clone();

    let mut empty_history = base.clone();
    empty_history.state.history.cache.clear();
    empty_history.state.history.size = 0;
    empty_history.state.history.current_height = None;
    empty_history.state.history.root = None;
    controls.push((
        "rebound_empty_history",
        "history_prerequisite",
        rebind_seed_snapshot(empty_history)?,
        PrerequisiteOutcome::InputBoundary,
    ));

    let mut malformed_history = base.clone();
    if malformed_history.state.history.cache.is_empty() {
        malformed_history.state.history.cache.push(0xff);
    } else {
        malformed_history.state.history.cache[0] ^= 1;
    }
    controls.push((
        "rebound_malformed_history",
        "history_prerequisite",
        rebind_seed_snapshot(malformed_history)?,
        PrerequisiteOutcome::InputBoundary,
    ));

    let mut inconsistent_history = base.clone();
    inconsistent_history.state.history.size =
        inconsistent_history.state.history.size.saturating_add(1);
    controls.push((
        "rebound_inconsistent_history_size",
        "history_prerequisite",
        rebind_seed_snapshot(inconsistent_history)?,
        PrerequisiteOutcome::InputBoundary,
    ));

    let mut invalid_compact = base.clone();
    let parent = invalid_compact
        .state
        .header_context
        .parents
        .first_mut()
        .ok_or("accepted offline seed has no parent header context")?;
    parent.difficulty_bits = 0;
    controls.push((
        "invalid_ancestor_compact_context",
        "native_prerequisite",
        rebind_seed_snapshot(invalid_compact)?,
        PrerequisiteOutcome::IncompleteHeaderContext,
    ));

    let mut invalid_work = base;
    let parent = invalid_work
        .state
        .header_context
        .parents
        .first_mut()
        .ok_or("accepted offline seed has no parent header context")?;
    parent.block_hash[0] ^= 1;
    controls.push((
        "invalid_work_binding_before_history",
        "native_prerequisite",
        rebind_seed_snapshot(invalid_work)?,
        PrerequisiteOutcome::InputBoundary,
    ));

    controls
        .into_iter()
        .map(|(name, category, seed, expectation)| {
            let outcome = OfflineValidator::new(worker).validate(
                cache.raw_block.clone(),
                seed.clone(),
                received_at,
            );
            retain_native_prerequisite_control(
                root,
                name,
                category,
                cache,
                &seed,
                &outcome,
                expectation,
            )
        })
        .collect()
}

fn retain_native_prerequisite_control(
    root: &Path,
    name: &str,
    category: &str,
    cache: &ReceiptCache,
    seed: &OfflineSeedDto,
    outcome: &OfflineValidationOutcome,
    expectation: PrerequisiteOutcome,
) -> Result<Value> {
    let directory = root.join("adversarial").join(name);
    fs::create_dir_all(&directory)?;
    let block_path = directory.join("block.bin");
    let seed_path = directory.join("seed.json");
    let outcome_path = directory.join("outcome.json");
    write_new_bytes(&block_path, &cache.raw_block)?;
    write_new_json(&seed_path, &serde_json::to_value(seed)?)?;
    write_new_json(&outcome_path, &serde_json::to_value(outcome)?)?;
    let controlled_operational = matches!(outcome, OfflineValidationOutcome::Operational { .. });
    let (expected_outcome, passed) = match expectation {
        PrerequisiteOutcome::InputBoundary => (
            "operational",
            matches!(outcome, OfflineValidationOutcome::Operational { failure }
                if matches!(failure.class, OfflineOperationalClass::InputBoundary)),
        ),
        PrerequisiteOutcome::IncompleteHeaderContext => (
            "incomplete_context",
            matches!(outcome, OfflineValidationOutcome::IncompleteContext { failure }
                if matches!(failure.stage, OfflineWorkerStage::LeanPrepare)
                    && failure.input.is_some()),
        ),
    };
    Ok(json!({
        "name": name,
        "category": category,
        "expected_outcome": expected_outcome,
        "provenance": {
            "source": "rebound accepted native seed with a deliberately malformed prerequisite",
            "cache": cache_provenance(cache),
            "candidate": "original genuine full-Commit candidate bytes",
        },
        "outcome": outcome,
        "executed": true,
        "completed_consensus_rejection": false,
        "operational": controlled_operational,
        "passed": passed,
        "files": {
            "block": file_link(root, &block_path)?,
            "seed": file_link(root, &seed_path)?,
            "outcome": file_link(root, &outcome_path)?,
        },
    }))
}

fn metadata_controls(
    output: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
    results: &Value,
) -> Result<Vec<Value>> {
    let transaction_index = cache
        .jobs
        .iter()
        .position(|job| {
            job.get("binding")
                .and_then(|binding| binding.get("coordinate"))
                .and_then(|coordinate| coordinate.get("transaction_index"))
                .and_then(Value::as_u64)
                .is_some()
        })
        .ok_or("all-pool jobs have no transaction-bound receipt")?;
    let transparent_index = cache
        .jobs
        .iter()
        .position(|job| job_kind_matches(job, "transparent_scripts_and_sigops", None))
        .ok_or("all-pool jobs have no transparent receipt")?;
    let raw_transaction_index = cache
        .jobs
        .iter()
        .position(|job| {
            job.get("binding")
                .and_then(|binding| binding.get("raw_transaction_sha256"))
                .is_some_and(Value::is_array)
        })
        .ok_or("all-pool jobs have no raw transaction binding")?;
    let mut controls = Vec::new();

    let mutations: Vec<(&str, usize, Vec<&str>, Value)> = vec![
        (
            "wrong_seed_id",
            0,
            vec!["binding", "seed_id"],
            changed_hash(results, 0, &["binding", "seed_id"])?,
        ),
        (
            "wrong_profile",
            0,
            vec!["binding", "profile", "profile_id"],
            json!("wrong-profile"),
        ),
        (
            "wrong_parent",
            0,
            vec!["binding", "parent", "block_hash"],
            changed_hash(results, 0, &["binding", "parent", "block_hash"])?,
        ),
        (
            "wrong_raw_block",
            0,
            vec!["binding", "raw_block_sha256"],
            changed_hash(results, 0, &["binding", "raw_block_sha256"])?,
        ),
        (
            "wrong_raw_transaction",
            raw_transaction_index,
            vec!["binding", "raw_transaction_sha256"],
            changed_hash(
                results,
                raw_transaction_index,
                &["binding", "raw_transaction_sha256"],
            )?,
        ),
        (
            "wrong_transaction_index",
            transaction_index,
            vec!["binding", "coordinate", "transaction_index"],
            json!(u64::MAX),
        ),
        (
            "wrong_pool",
            transparent_index,
            vec!["binding", "coordinate", "pool"],
            json!("sapling"),
        ),
        (
            "wrong_input_index",
            transparent_index,
            vec!["binding", "coordinate", "input_index"],
            json!(0),
        ),
        (
            "wrong_stage",
            transparent_index,
            vec!["coverage", "stages", "0"],
            json!("equihash"),
        ),
        (
            "wrong_count",
            transparent_index,
            vec!["coverage", "required"],
            json!(u64::MAX),
        ),
        (
            "zero_completed_coverage",
            transparent_index,
            vec!["coverage", "completed"],
            json!(0),
        ),
    ];
    for (name, index, path, replacement) in mutations {
        let mut changed = results.clone();
        set_json_path(array_at_mut(&mut changed, index)?, &path, replacement)?;
        let category = if name == "zero_completed_coverage" {
            "zero_completed_coverage"
        } else {
            "metadata_binding"
        };
        controls.push(retain_protocol_control(
            output,
            name,
            category,
            None,
            None,
            json!({"cache": cache_provenance(cache), "result_index": index, "changed_path": path}),
            direct_finalize(worker, &cache.input, received_at, changed, None),
        )?);
    }
    Ok(controls)
}

fn context_binding_control(
    output: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
) -> Result<Value> {
    let protocol = direct_finalize(
        worker,
        &cache.input,
        received_at,
        Value::Array(cache.results.clone()),
        None,
    );
    let prepared = protocol
        .responses
        .iter()
        .find(|response| response.get("phase").and_then(Value::as_str) == Some("prepared"))
        .cloned()
        .ok_or("genuine transparent-context prepare response was unavailable")?;
    let mut forged = prepared
        .get("transparent_spends")
        .cloned()
        .ok_or("genuine transparent-context response lacks contexts")?;
    let context = forged
        .as_array_mut()
        .and_then(|contexts| contexts.first_mut())
        .and_then(|value| value.get_mut("previous_outputs"))
        .and_then(Value::as_array_mut)
        .and_then(|outputs| outputs.first_mut())
        .and_then(|value| value.get_mut("output"))
        .and_then(|value| value.get_mut("value_zat"))
        .ok_or("genuine transparent-context response lacks a previous output")?;
    let amount = context
        .as_u64()
        .ok_or("transparent output amount is not unsigned JSON")?;
    *context = json!(amount
        .checked_add(1)
        .ok_or("transparent output amount overflowed")?);
    let forged_contexts = serde_json::from_value(forged.clone())?;
    let binding = CanonicalOfflineInput::from_raw(cache.raw_block.clone(), cache.input.seed.clone())
        .and_then(|canonical| canonical.bind_transparent_contexts(forged_contexts));
    let (phase, native_outcome, passed) = match binding {
        Err(error) => ("incomplete_context", serde_json::to_value(error)?, true),
        Ok(_) => (
            "accepted",
            json!({"error": "forged context unexpectedly bound"}),
            false,
        ),
    };
    let worker_exit_code = protocol
        .exit
        .get("exit_code")
        .cloned()
        .unwrap_or(Value::Null);
    let worker_exit_success = protocol
        .exit
        .get("exit_success")
        .cloned()
        .unwrap_or(Value::Null);
    retain_protocol_control_with_observed(
        output,
        ControlMetadata {
            name: "forged_transparent_previous_output_context",
            category: "transparent_context_binding",
            kind: None,
            pool: Some("transparent"),
        },
        json!({
            "cache": cache_provenance(cache),
            "worker_prepare": "actual worker prepare followed by genuine cached finalization",
            "native_context_api": "CanonicalOfflineInput::from_raw(...).bind_transparent_contexts(...)",
        }),
        protocol,
        json!({
            "phase": phase,
            "accepted": false,
            "native_outcome": native_outcome,
            "exit_code": worker_exit_code,
            "exit_success": worker_exit_success,
            "worker_exit": "retained in exit.json from the genuine prepare/finalize provenance operation",
        }),
        passed,
    )
}

fn seed_frontier_controls(
    output: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
) -> Result<Vec<Value>> {
    let valid_rebound = mutate_sapling_frontier(cache.input.seed.clone(), false)?;
    let invalid_rebound = mutate_sapling_frontier(cache.input.seed.clone(), true)?;
    Ok(vec![
        retain_seed_frontier_control(
            output,
            worker,
            received_at,
            cache,
            "rebound_sapling_frontier_root",
            valid_rebound,
            "different canonical scalar replaces the serialized cached Sapling root; claimed note-tree and parent roots plus canonical snapshot hash and seed ID are rebound",
        )?,
        retain_seed_frontier_control(
            output,
            worker,
            received_at,
            cache,
            "invalid_sapling_frontier_scalar",
            invalid_rebound,
            "invalid scalar bytes replace the serialized cached Sapling root; claimed roots plus canonical snapshot hash and seed ID are rebound",
        )?,
    ])
}

fn retain_seed_frontier_control(
    output: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
    name: &str,
    seed: OfflineSeedDto,
    mutation: &str,
) -> Result<Value> {
    let outcome =
        OfflineValidator::new(worker).validate(cache.raw_block.clone(), seed.clone(), received_at);
    let outcome_value = serde_json::to_value(&outcome)?;
    let passed = matches!(outcome, OfflineValidationOutcome::Operational { .. });
    let protocol = ProtocolRecord {
        request: json!({
            "operation": "offline_validator_seed_boundary",
            "raw_block_sha256": hex::encode(sha256(&cache.raw_block)),
            "mutated_seed": seed,
        }),
        results: None,
        responses: vec![json!({"native_outcome": outcome_value.clone()})],
        stdout: Vec::new(),
        stderr: Vec::new(),
        exit: json!({
            "exit_code": 0,
            "exit_success": true,
            "timed_out": false,
            "mode": "native_api_return_before_worker_spawn",
        }),
        transport_error: None,
        started: true,
    };
    retain_protocol_control_with_observed(
        output,
        ControlMetadata {
            name,
            category: "seed_frontier_binding",
            kind: Some("note_commitment_append"),
            pool: Some("sapling"),
        },
        json!({
            "cache": cache_provenance(cache),
            "mutation": mutation,
            "native_api": "OfflineValidator::validate with a fully rebound hostile seed",
            "expected": "operational native input-boundary failure, never consensus rejection or process panic",
        }),
        protocol,
        json!({
            "phase": "operational",
            "accepted": false,
            "native_outcome": outcome_value,
            "exit_code": 0,
            "exit_success": true,
        }),
        passed,
    )
}

fn mutate_sapling_frontier(mut seed: OfflineSeedDto, invalid_scalar: bool) -> Result<OfflineSeedDto> {
    let original = seed.state.sapling.note_tree.root;
    let mut canonical_scalar = [0_u8; 32];
    canonical_scalar[0] = if original == canonical_scalar { 1 } else { 0 };
    let replacement = if invalid_scalar {
        [0xff; 32]
    } else {
        canonical_scalar
    };
    replace_first_scalar(
        &mut seed.state.sapling.note_tree.frontier,
        &original,
        &replacement,
    )
    .ok_or("serialized Sapling frontier did not retain its cached root scalar")?;
    seed.state.sapling.note_tree.root = replacement;
    seed.state.parent.sapling_root = replacement;
    rebind_seed_snapshot(seed)
}

fn replace_first_scalar(
    bytes: &mut [u8],
    original: &[u8; 32],
    replacement: &[u8; 32],
) -> Option<()> {
    let end = bytes.len().checked_sub(original.len())?;
    for index in 0..=end {
        if bytes[index..index + original.len()] == original[..] {
            bytes[index..index + replacement.len()].copy_from_slice(replacement);
            return Some(());
        }
    }
    None
}

fn rebind_seed_snapshot(mut seed: OfflineSeedDto) -> Result<OfflineSeedDto> {
    let snapshot = serde_json::to_vec(&seed.state)?;
    let snapshot_digest = sha256(&snapshot);
    let profile_id_len = u32::try_from(seed.profile.profile_id.len())?;
    let mut hasher = Sha256::new();
    hasher.update(b"zpoon-offline-nu7-seed-id-v2");
    hasher.update(profile_id_len.to_le_bytes());
    hasher.update(seed.profile.profile_id.as_bytes());
    hasher.update(seed.profile.profile_digest);
    hasher.update(snapshot_digest);
    seed.raw_snapshot = snapshot;
    seed.provenance.raw_snapshot_sha256 = snapshot_digest;
    seed.seed_id = hasher.finalize().into();
    Ok(seed)
}

fn transport_controls(
    output: &Path,
    worker: &Path,
    received_at: u64,
    cache: &ReceiptCache,
    results: &Value,
) -> Result<Vec<Value>> {
    let prepared_input = empty_context_input(&cache.input);
    let prepare = prepare_request(&prepared_input, received_at);
    let finalize = finalize_request(results.clone());
    let mut controls = Vec::new();
    for (name, request) in [
        ("malformed_prepare_frame", b"{not-json}\n".to_vec()),
        ("truncated_prepare_frame", b"{\"schema_version\":2".to_vec()),
        ("wrong_order_frame", json_frame(&finalize)?),
    ] {
        controls.push(retain_protocol_control(
            output,
            name,
            "transport_frame",
            None,
            None,
            json!({"worker": "actual offline worker", "frame": name}),
            raw_protocol(
                worker,
                json!({"raw_frames": [hex::encode(&request)]}),
                None,
                vec![request],
            ),
        )?);
    }

    controls.push(retain_protocol_control(
        output,
        "malformed_finalize_frame",
        "transport_frame",
        None,
        None,
        json!({"worker": "actual offline worker", "frame": "malformed second request"}),
        second_frame_protocol(
            worker,
            &prepared_input,
            received_at,
            b"{bad-finalize}\n".to_vec(),
        ),
    )?);

    controls.push(retain_protocol_control(
        output,
        "extra_terminal_frame",
        "transport_frame",
        None,
        None,
        json!({"worker": "actual offline worker", "frame": "extra after terminal finalize response"}),
        direct_finalize(
            worker,
            &cache.input,
            received_at,
            results.clone(),
            Some(b"{\"schema_version\":2,\"command\":\"prepare\"}\n".to_vec()),
        ),
    )?);

    let mut bad_numeric = results.clone();
    set_json_path(
        array_at_mut(&mut bad_numeric, 0)?,
        &["binding", "coordinate", "height"],
        json!(4_294_967_296u64),
    )?;
    controls.push(retain_protocol_control(
        output,
        "bad_numeric_width",
        "numeric_or_byte_width",
        None,
        None,
        json!({"worker": "actual offline worker", "field": "binding.coordinate.height", "value": 4294967296u64}),
        direct_finalize(worker, &cache.input, received_at, bad_numeric, None),
    )?);

    let mut bad_bytes = results.clone();
    let seed = value_at_mut(array_at_mut(&mut bad_bytes, 0)?, &["binding", "seed_id"])?;
    let bytes = seed.as_array_mut().ok_or("seed_id is not an array")?;
    bytes.pop();
    controls.push(retain_protocol_control(
        output,
        "bad_byte_width",
        "numeric_or_byte_width",
        None,
        None,
        json!({"worker": "actual offline worker", "field": "binding.seed_id", "width": 31}),
        direct_finalize(worker, &cache.input, received_at, bad_bytes, None),
    )?);
    let _ = prepare;
    Ok(controls)
}

fn retain_protocol_control(
    root: &Path,
    name: &str,
    category: &str,
    kind: Option<&str>,
    pool: Option<&str>,
    provenance: Value,
    protocol: ProtocolRecord,
) -> Result<Value> {
    let observed = protocol_observed(&protocol);
    let passed = protocol.started
        && observed.get("phase").is_some_and(|phase| !phase.is_null())
        && observed
            .get("exit_code")
            .is_some_and(|code| !code.is_null())
        && observed.get("accepted") == Some(&Value::Bool(false));
    retain_protocol_control_with_observed(
        root,
        ControlMetadata {
            name,
            category,
            kind,
            pool,
        },
        provenance,
        protocol,
        observed,
        passed,
    )
}

struct ControlMetadata<'a> {
    name: &'a str,
    category: &'a str,
    kind: Option<&'a str>,
    pool: Option<&'a str>,
}

fn retain_protocol_control_with_observed(
    root: &Path,
    metadata: ControlMetadata<'_>,
    provenance: Value,
    protocol: ProtocolRecord,
    observed: Value,
    passed: bool,
) -> Result<Value> {
    let ControlMetadata {
        name,
        category,
        kind,
        pool,
    } = metadata;
    let results_sha256 = protocol
        .results
        .as_ref()
        .map(canonical_json_bytes)
        .transpose()?
        .map(|bytes| hex::encode(sha256(&bytes)));
    let directory = root.join("adversarial").join(name);
    fs::create_dir_all(&directory)?;
    let request_path = directory.join("request.json");
    let results_path = directory.join("results.json");
    let output_path = directory.join("output.json");
    let stdout_path = directory.join("stdout.bin");
    let stderr_path = directory.join("stderr.bin");
    let transcript_path = directory.join("transcript.json");
    let exit_path = directory.join("exit.json");
    write_new_json(&request_path, &protocol.request)?;
    match &protocol.results {
        Some(results) => write_new_json(&results_path, results)?,
        None => write_new_bytes(&results_path, &[])?,
    }
    write_new_json(
        &output_path,
        &json!({"responses": protocol.responses, "transport_error": protocol.transport_error}),
    )?;
    write_new_bytes(&stdout_path, &protocol.stdout)?;
    write_new_bytes(&stderr_path, &protocol.stderr)?;
    write_new_json(
        &transcript_path,
        &json!({
            "operation": "actual_worker_protocol",
            "request_sha256": hex::encode(sha256(&canonical_json_bytes(&protocol.request)?)),
            "results_sha256": results_sha256,
            "response_count": protocol.responses.len(),
            "transport_error": protocol.transport_error,
        }),
    )?;
    write_new_json(&exit_path, &protocol.exit)?;
    let files = json!({
        "request": file_link(root, &request_path)?,
        "results": file_link(root, &results_path)?,
        "output": file_link(root, &output_path)?,
        "stdout": file_link(root, &stdout_path)?,
        "stderr": file_link(root, &stderr_path)?,
        "transcript": file_link(root, &transcript_path)?,
        "exit": file_link(root, &exit_path)?,
    });
    Ok(json!({
        "name": name,
        "category": category,
        "kind": kind,
        "pool": pool,
        "expected": "fail_closed_nonacceptance",
        "executed": protocol.started,
        "passed": passed,
        "observed": observed,
        "operation_provenance": provenance,
        "files": files,
    }))
}

fn direct_finalize(
    worker: &Path,
    input: &OfflinePrimitiveInput,
    received_at: u64,
    results: Value,
    terminal_extra: Option<Vec<u8>>,
) -> ProtocolRecord {
    let prepared = empty_context_input(input);
    let prepare = prepare_request(&prepared, received_at);
    let finalize = finalize_request(results.clone());
    let request = json!({
        "prepare": prepare.clone(),
        "finalize": finalize.clone(),
        "terminal_extra": terminal_extra.as_ref().map(hex::encode),
    });
    let Ok(mut process) = WorkerSession::start(worker, DIRECT_TIMEOUT) else {
        return protocol_start_failure(request, Some(results), "starting actual worker failed");
    };
    let mut transport_error = None;
    if let Err(error) = send_json_frame(&mut process, &prepare) {
        transport_error = Some(error);
    } else {
        match process.receive_frame().map(frame_phase) {
            Ok(Some(phase)) if phase == "prepared" => {
                if let Err(error) = send_json_frame(&mut process, &finalize) {
                    transport_error = Some(error);
                } else if let Err(error) = process.receive_frame() {
                    transport_error = Some(error.to_string());
                } else if let Some(extra) = terminal_extra {
                    if let Err(error) = process.write_raw(&extra) {
                        transport_error = Some(error.to_string());
                    }
                }
            }
            Ok(_) => transport_error = Some("worker did not return a prepared response".to_owned()),
            Err(error) => transport_error = Some(error.to_string()),
        }
    }
    protocol_from_finish(request, Some(results), process.finish(), transport_error)
}

fn second_frame_protocol(
    worker: &Path,
    input: &OfflinePrimitiveInput,
    received_at: u64,
    second: Vec<u8>,
) -> ProtocolRecord {
    let prepared = empty_context_input(input);
    let prepare = prepare_request(&prepared, received_at);
    let request = json!({"prepare": prepare.clone(), "second_raw_frame": hex::encode(&second)});
    let Ok(mut process) = WorkerSession::start(worker, DIRECT_TIMEOUT) else {
        return protocol_start_failure(request, None, "starting actual worker failed");
    };
    let mut transport_error = None;
    if let Err(error) = send_json_frame(&mut process, &prepare) {
        transport_error = Some(error);
    } else {
        match process.receive_frame().map(frame_phase) {
            Ok(Some(phase)) if phase == "prepared" => {
                if let Err(error) = process.write_raw(&second) {
                    transport_error = Some(error.to_string());
                }
            }
            Ok(_) => transport_error = Some("worker did not return a prepared response".to_owned()),
            Err(error) => transport_error = Some(error.to_string()),
        }
    }
    protocol_from_finish(request, None, process.finish(), transport_error)
}

fn raw_protocol(
    worker: &Path,
    request: Value,
    results: Option<Value>,
    frames: Vec<Vec<u8>>,
) -> ProtocolRecord {
    let Ok(mut process) = WorkerSession::start(worker, DIRECT_TIMEOUT) else {
        return protocol_start_failure(request, results, "starting actual worker failed");
    };
    let mut transport_error = None;
    for frame in frames {
        if let Err(error) = process.write_raw(&frame) {
            transport_error = Some(error.to_string());
            break;
        }
    }
    protocol_from_finish(request, results, process.finish(), transport_error)
}

fn send_json_frame(session: &mut WorkerSession, value: &Value) -> std::result::Result<(), String> {
    let body = serde_json::to_vec(value).map_err(|error| error.to_string())?;
    session.send_frame(&body).map_err(|error| error.to_string())
}

fn protocol_start_failure(request: Value, results: Option<Value>, detail: &str) -> ProtocolRecord {
    ProtocolRecord {
        request,
        results,
        responses: Vec::new(),
        stdout: Vec::new(),
        stderr: Vec::new(),
        exit: json!({"exit_code": null, "exit_success": false, "timed_out": false, "detail": detail}),
        transport_error: Some(detail.to_owned()),
        started: false,
    }
}

fn protocol_from_finish(
    request: Value,
    results: Option<Value>,
    finish: WorkerFinish,
    transport_error: Option<String>,
) -> ProtocolRecord {
    let exit_success = finish.succeeded();
    let aborted = finish.aborted;
    let finish_error = finish.transport_error.map(|error| error.to_string());
    let observation = finish.observation;
    let responses = observation
        .frames
        .iter()
        .map(|frame| decode_frame(frame))
        .collect::<Vec<_>>();
    ProtocolRecord {
        request,
        results,
        responses,
        stdout: observation.stdout,
        stderr: observation.stderr,
        exit: json!({
            "exit_code": observation.exit_code,
            "signal": observation.signal,
            "exit_success": exit_success,
            "timed_out": finish_error.as_deref().is_some_and(|detail| detail.contains("deadline")),
            "aborted": aborted,
            "stdout_closed": observation.stdout_closed,
            "stderr_closed": observation.stderr_closed,
        }),
        transport_error: transport_error.or(finish_error),
        started: true,
    }
}

fn protocol_observed(protocol: &ProtocolRecord) -> Value {
    let phase = protocol
        .responses
        .last()
        .and_then(|response| response.get("phase"))
        .cloned()
        .unwrap_or(Value::Null);
    let exit_code = protocol
        .exit
        .get("exit_code")
        .cloned()
        .unwrap_or(Value::Null);
    let exit_success = protocol
        .exit
        .get("exit_success")
        .cloned()
        .unwrap_or(Value::Bool(false));
    let accepted =
        phase == Value::String("accepted".to_owned()) && exit_success == Value::Bool(true);
    json!({
        "phase": phase,
        "exit_code": exit_code,
        "exit_success": exit_success,
        "accepted": accepted,
        "transport_error": protocol.transport_error,
    })
}

fn empty_context_input(input: &OfflinePrimitiveInput) -> OfflinePrimitiveInput {
    let mut prepared = input.clone();
    prepared.transparent_spends.clear();
    prepared
}

fn prepare_request(input: &OfflinePrimitiveInput, received_at: u64) -> Value {
    json!({"schema_version": WORKER_SCHEMA_VERSION, "command": "prepare", "input": input, "received_at": received_at})
}

fn finalize_request(results: Value) -> Value {
    json!({"schema_version": WORKER_SCHEMA_VERSION, "command": "finalize", "results": results})
}

fn json_frame(value: &Value) -> Result<Vec<u8>> {
    let mut bytes = serde_json::to_vec(value)?;
    bytes.push(b'\n');
    Ok(bytes)
}

fn decode_frame(frame: &[u8]) -> Value {
    serde_json::from_slice(frame).unwrap_or_else(|_| json!({"raw_hex": hex::encode(frame)}))
}

fn frame_phase(frame: &[u8]) -> Option<String> {
    serde_json::from_slice::<Value>(frame)
        .ok()?
        .get("phase")?
        .as_str()
        .map(ToOwned::to_owned)
}

fn cache_provenance(cache: &ReceiptCache) -> Value {
    json!({
        "fixture": cache.fixture,
        "mode": "genuine_exact_bound_native_receipt_cache",
        "crypto_execution": "cached; not reexecuted by adversarial control",
        "jobs": cache.jobs.len(),
        "results": cache.results.len(),
    })
}

fn job_kind_matches(job: &Value, kind: &str, pool: Option<&str>) -> bool {
    let Some(request_kind) = job.get("kind") else {
        return false;
    };
    let Some(actual_kind) = request_kind.get("kind").and_then(Value::as_str) else {
        return false;
    };
    if actual_kind != kind {
        return false;
    }
    let actual_pool = request_kind
        .get("data")
        .and_then(|data| data.get("pool"))
        .and_then(Value::as_str)
        .or_else(|| {
            job.get("binding")
                .and_then(|binding| binding.get("coordinate"))
                .and_then(|coordinate| coordinate.get("pool"))
                .and_then(Value::as_str)
        });
    pool.is_none() || actual_pool == pool
}

fn result_array(value: &Value) -> Result<&Vec<Value>> {
    value
        .as_array()
        .ok_or_else(|| "cached results are not an array".into())
}

fn array_at_mut(value: &mut Value, index: usize) -> Result<&mut Value> {
    value
        .as_array_mut()
        .and_then(|items| items.get_mut(index))
        .ok_or_else(|| format!("result index {index} is unavailable").into())
}

fn remove_result(results: &Value, index: usize) -> Result<Value> {
    let mut items = result_array(results)?.clone();
    if index >= items.len() {
        return Err(format!("result index {index} is unavailable").into());
    }
    items.remove(index);
    Ok(Value::Array(items))
}

fn value_at_mut<'a>(value: &'a mut Value, path: &[&str]) -> Result<&'a mut Value> {
    let mut current = value;
    for part in path {
        current = match current {
            Value::Object(object) => object
                .get_mut(*part)
                .ok_or_else(|| format!("missing JSON key {part}"))?,
            Value::Array(items) => {
                let index = part.parse::<usize>()?;
                items
                    .get_mut(index)
                    .ok_or_else(|| format!("missing JSON array index {index}"))?
            }
            _ => return Err(format!("JSON path component {part} is not addressable").into()),
        };
    }
    Ok(current)
}

fn set_json_path(value: &mut Value, path: &[&str], replacement: Value) -> Result<()> {
    *value_at_mut(value, path)? = replacement;
    Ok(())
}

fn flip_byte(value: &mut Value) {
    if let Some(bytes) = value.as_array_mut() {
        if let Some(byte) = bytes.first().and_then(Value::as_u64) {
            bytes[0] = json!(byte ^ 1);
        }
    }
}

fn changed_hash(results: &Value, index: usize, path: &[&str]) -> Result<Value> {
    let mut candidate = results.clone();
    let value = value_at_mut(array_at_mut(&mut candidate, index)?, path)?;
    flip_byte(value);
    Ok(value.clone())
}

fn has_auth_digest(result: &Value) -> bool {
    result
        .get("output")
        .and_then(|output| output.get("kind"))
        .and_then(Value::as_str)
        == Some("transaction_digests")
        && result
            .get("output")
            .and_then(|output| output.get("data"))
            .and_then(|data| data.get("auth_digest"))
            .is_some_and(|digest| !digest.is_null())
}

fn file_link(root: &Path, path: &Path) -> Result<Value> {
    let bytes = fs::read(path)?;
    Ok(json!({
        "path": path.strip_prefix(root)?.to_string_lossy(),
        "sha256": hex::encode(sha256(&bytes)),
        "bytes": bytes.len(),
    }))
}

fn write_new_json(path: &Path, value: &Value) -> Result<()> {
    write_new_bytes(path, &serde_json::to_vec_pretty(value)?)
}

fn write_new_bytes(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

fn write_replace_json(path: &Path, value: &impl serde::Serialize) -> Result<()> {
    let temporary = path.with_extension(format!("tmp-{}", std::process::id()));
    let bytes = serde_json::to_vec_pretty(value)?;
    {
        let mut file = File::create(&temporary)?;
        file.write_all(&bytes)?;
        file.sync_all()?;
    }
    fs::rename(temporary, path)?;
    Ok(())
}
