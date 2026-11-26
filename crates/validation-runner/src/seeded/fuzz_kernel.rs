use super::{
    binaries, prepared_fixture, source_identities, state_model, Fixture, BASE_PROFILE_PATH,
};
use crate::{
    process::{self, Config, Invocation},
    tools,
};
use anyhow::{anyhow, bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Component, Path, PathBuf},
    time::{Duration, Instant},
};
use validation_core::seeded_wire;

const CASE_SCHEMA_VERSION: u32 = 2;
const LANE: &str = "native-kernel";

#[derive(Clone)]
struct Template {
    name: String,
    fixture: Fixture,
    coinbase: seeded_wire::Utxo,
}

#[derive(Clone)]
struct GeneratedCase {
    seed: u64,
    round: u64,
    family: String,
    operation: Option<u32>,
    payload: Vec<u8>,
    wire_request: Option<Vec<u8>>,
    input_present: bool,
    expected: ReplayExpectation,
    decoded_case: Value,
}

#[derive(Clone)]
struct Observation {
    request: Vec<u8>,
    response: Vec<u8>,
    outcome: u32,
    payload: Vec<u8>,
    invocation: Invocation,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct ProfileBinding {
    path: String,
    profile_id: String,
    sha256: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct RetainedWorker {
    original_path: String,
    retained_path: String,
    sha256: String,
    selector: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct ReplayExpectation {
    outcome: Option<u32>,
    error_code: Option<u32>,
    payload_sha256: Option<String>,
    exit_code: Option<i32>,
    output_present: Option<bool>,
    raw_invocation: bool,
    invocation_failure: Option<String>,
    predicate: Option<SemanticPredicate>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
enum SemanticPredicate {
    Prepare {
        input: seeded_wire::PreparationInput,
    },
    Finalize {
        transition: seeded_wire::AcceptedTransition,
    },
    Commit {
        parent: seeded_wire::ParentId,
        transition: seeded_wire::AcceptedTransition,
    },
    Undo {
        parent: seeded_wire::ParentId,
        committed: seeded_wire::ParentId,
        changes: Vec<seeded_wire::Change>,
    },
    Journal {
        entries: Vec<seeded_wire::ReadEntry>,
        changes: Vec<seeded_wire::Change>,
        reverse: bool,
    },
    EmptyPayload,
    Subsidy {
        height: u32,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct ReplayTarget {
    worker: RetainedWorker,
    expected: ReplayExpectation,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct SavedCase {
    kind: String,
    schema_version: u32,
    mode: String,
    seed: u64,
    round: u64,
    family: String,
    operation: Option<u32>,
    payload_hex: String,
    request_hex: String,
    input_present: bool,
    profile_binding: Option<ProfileBinding>,
    source_identities: Value,
    binary_identities: Value,
    decoded_case: Value,
    intended_expectation: ReplayExpectation,
    targets: Vec<ReplayTarget>,
    observed: Option<Value>,
    normalized_failure_class: Option<String>,
    replay_command: String,
}

#[derive(Default)]
struct Counters {
    generated: u64,
    passing: u64,
    failures: u64,
    setup: u64,
    families: BTreeMap<String, u64>,
    operations: BTreeMap<String, u64>,
    outcomes: BTreeMap<String, u64>,
    malformed_frames: BTreeMap<String, u64>,
}

impl Counters {
    fn passed(&mut self, case: &GeneratedCase, outcome: u32) -> Result<()> {
        self.generated += 1;
        self.passing += 1;
        *self.families.entry(case.family.clone()).or_default() += 1;
        if let Some(operation) = case.operation {
            *self
                .operations
                .entry(operation_name(operation)?.to_owned())
                .or_default() += 1;
            *self
                .outcomes
                .entry(outcome_name(outcome)?.to_owned())
                .or_default() += 1;
        }
        Ok(())
    }

    fn transport(&mut self, case: &GeneratedCase, class: &str) {
        self.generated += 1;
        self.passing += 1;
        *self.families.entry(case.family.clone()).or_default() += 1;
        *self.malformed_frames.entry(class.to_owned()).or_default() += 1;
    }
}

struct CampaignContext<'a> {
    config: &'a Config,
    lane_dir: PathBuf,
    replay_dir: PathBuf,
    profile: ProfileBinding,
    source_identities: Value,
    binary_identities: Value,
}

impl<'a> CampaignContext<'a> {
    fn new(
        config: &'a Config,
        lane_dir: PathBuf,
        expected_source_identities: &Value,
        expected_binary_identities: &Value,
    ) -> Result<Self> {
        ensure!(
            source_identities(config)?.value == *expected_source_identities,
            "seeded native campaign source/profile identities differ from its summary binding"
        );
        ensure!(
            binaries(config)? == *expected_binary_identities,
            "seeded native campaign binary identities differ from its summary binding"
        );
        let replay_dir = lane_dir.join("replay-workers");
        fs::create_dir_all(&replay_dir)?;
        let bytes = fs::read(config.root.join(BASE_PROFILE_PATH))?;
        Ok(Self {
            config,
            lane_dir,
            replay_dir,
            profile: ProfileBinding {
                path: BASE_PROFILE_PATH.to_owned(),
                profile_id: "zebra-7.1.0-seeded-regtest-v2".to_owned(),
                sha256: tools::hash_bytes(&bytes),
            },
            source_identities: expected_source_identities.clone(),
            binary_identities: expected_binary_identities.clone(),
        })
    }

    fn profile_digest(&self) -> Result<seeded_wire::Digest> {
        let bytes = fs::read(self.config.root.join(&self.profile.path))?;
        ensure!(
            tools::hash_bytes(&bytes) == self.profile.sha256,
            "seeded base profile changed during native campaign"
        );
        Ok(Sha256::digest(bytes).into())
    }

    fn request(&self, case: &GeneratedCase) -> Result<Vec<u8>> {
        match &case.wire_request {
            Some(request) => Ok(request.clone()),
            None => seeded_wire::request(
                &self.profile_digest()?,
                case.operation
                    .context("typed native case has no operation")?,
                &case.payload,
            )
            .map_err(anyhow::Error::msg),
        }
    }

    fn invoke_raw(
        &self,
        executable: &Path,
        selector: Option<&str>,
        request: Option<&[u8]>,
    ) -> Result<Invocation> {
        let directory = tempfile::tempdir()?;
        let input = directory.path().join("request.bin");
        let output = directory.path().join("response.bin");
        if let Some(request) = request {
            fs::write(&input, request)?;
        }
        let mut arguments = Vec::new();
        if let Some(selector) = selector {
            arguments.push(selector.to_owned());
        }
        arguments.extend([
            input.to_string_lossy().into_owned(),
            output.to_string_lossy().into_owned(),
        ]);
        Ok(process::supervise(
            self.config,
            executable,
            &arguments,
            Some(&output),
            seeded_wire::MAX_BYTES,
            self.config
                .worker_timeout(executable)
                .min(Duration::from_secs(10)),
        ))
    }

    fn invoke_semantic(
        &self,
        executable: &Path,
        selector: Option<&str>,
        case: &GeneratedCase,
    ) -> Result<Observation> {
        let request = self.request(case)?;
        let mut invocation = self.invoke_raw(
            executable,
            selector,
            case.input_present.then_some(request.as_slice()),
        )?;
        ensure!(
            invocation.success(),
            "native seeded infrastructure failure: {:?}; stdout={} stderr={}",
            invocation.detail,
            String::from_utf8_lossy(&invocation.stdout),
            String::from_utf8_lossy(&invocation.stderr)
        );
        let response = invocation
            .response
            .take()
            .context("native seeded worker did not create a response")?;
        let (outcome, payload) = seeded_wire::response(&response, &request).map_err(anyhow::Error::msg)?;
        let payload = payload.to_vec();
        Ok(Observation {
            request,
            response,
            outcome,
            payload,
            invocation,
        })
    }

    fn observe_generated(&self, case: &GeneratedCase) -> Result<Observation> {
        let request = match self.request(case) {
            Ok(request) => request,
            Err(error) => {
                return Err(self.failure(case, None, "request-construction", &error.to_string()));
            }
        };
        let mut invocation = match self.invoke_raw(
            &self.config.candidate,
            None,
            case.input_present.then_some(request.as_slice()),
        ) {
            Ok(invocation) => invocation,
            Err(error) => {
                return Err(self.failure(case, None, "infrastructure", &error.to_string()));
            }
        };
        if !invocation.success() {
            return Err(self.raw_failure(
                case,
                &request,
                &invocation,
                invocation.response.as_deref(),
                "infrastructure",
                &format!(
                    "{:?}; stdout={} stderr={}",
                    invocation.detail,
                    String::from_utf8_lossy(&invocation.stdout),
                    String::from_utf8_lossy(&invocation.stderr)
                ),
            ));
        }
        let response = match invocation.response.take() {
            Some(response) => response,
            None => {
                return Err(self.raw_failure(
                    case,
                    &request,
                    &invocation,
                    None,
                    "protocol-missing-response",
                    "native seeded worker did not create a response",
                ));
            }
        };
        let (outcome, payload) = match seeded_wire::response(&response, &request) {
            Ok(value) => value,
            Err(error) => {
                return Err(self.raw_failure(
                    case,
                    &request,
                    &invocation,
                    Some(&response),
                    "protocol-malformed-response",
                    &error,
                ));
            }
        };
        let payload = payload.to_vec();
        let observation = Observation {
            request,
            response,
            outcome,
            payload,
            invocation,
        };
        if let Err(error) = assert_expectation(&observation, &case.expected) {
            return Err(self.failure(
                case,
                Some(&observation),
                "semantic-mismatch",
                &error.to_string(),
            ));
        }
        Ok(observation)
    }

    fn failure(
        &self,
        case: &GeneratedCase,
        observed: Option<&Observation>,
        class: &str,
        detail: &str,
    ) -> anyhow::Error {
        match self.save_failure(case, observed, class, detail) {
            Ok(path) => anyhow!(
                "seeded generated {} case failed: {detail}; retained {}",
                case.family,
                path.display()
            ),
            Err(capture) => anyhow!(
                "seeded generated {} case failed: {detail}; failure capture also failed: {capture:#}",
                case.family
            ),
        }
    }

    fn raw_failure(
        &self,
        case: &GeneratedCase,
        request: &[u8],
        invocation: &Invocation,
        response: Option<&[u8]>,
        class: &str,
        detail: &str,
    ) -> anyhow::Error {
        match self.save_raw_failure(case, request, invocation, response, class, detail) {
            Ok(path) => anyhow!(
                "seeded generated {} case failed: {detail}; retained {}",
                case.family,
                path.display()
            ),
            Err(capture) => anyhow!(
                "seeded generated {} case failed: {detail}; failure capture also failed: {capture:#}",
                case.family
            ),
        }
    }

    fn retain_worker(
        &self,
        source: &Path,
        label: &str,
        selector: Option<&str>,
    ) -> Result<RetainedWorker> {
        let sha256 = tools::hash_file(source)?;
        let destination = self.replay_dir.join(format!("{label}-{sha256}"));
        if destination.exists() {
            ensure!(
                tools::hash_file(&destination)? == sha256,
                "retained seeded {label} worker identity changed"
            );
        } else {
            fs::copy(source, &destination)
                .with_context(|| format!("retaining seeded {label} worker {}", source.display()))?;
            fs::set_permissions(&destination, fs::metadata(source)?.permissions())?;
            ensure!(
                tools::hash_file(&destination)? == sha256,
                "retained seeded {label} worker copy hash mismatch"
            );
        }
        Ok(RetainedWorker {
            original_path: display_path(self.config, source),
            retained_path: destination.file_name().and_then(|name| name.to_str())
                .context("non-Unicode retained worker filename")?.to_owned(),
            sha256,
            selector: selector.map(str::to_owned),
        })
    }

    fn saved_case(
        &self,
        path: &Path,
        mode: &str,
        case: &GeneratedCase,
        targets: Vec<ReplayTarget>,
        observed: Option<Value>,
        normalized_failure_class: Option<String>,
    ) -> Result<SavedCase> {
        Ok(SavedCase {
            kind: "seeded-native-v2".to_owned(),
            schema_version: CASE_SCHEMA_VERSION,
            mode: mode.to_owned(),
            seed: case.seed,
            round: case.round,
            family: case.family.clone(),
            operation: case.operation,
            payload_hex: hex::encode(&case.payload),
            request_hex: hex::encode(self.request(case)?),
            input_present: case.input_present,
            profile_binding: Some(self.profile.clone()),
            source_identities: self.source_identities.clone(),
            binary_identities: self.binary_identities.clone(),
            decoded_case: case.decoded_case.clone(),
            intended_expectation: case.expected.clone(),
            targets,
            observed,
            normalized_failure_class,
            replay_command: format!(
                "cargo xtask seeded-replay --output FRESH_DIRECTORY --case {}",
                display_path(self.config, path)
            ),
        })
    }

    fn save_failure(
        &self,
        case: &GeneratedCase,
        observed: Option<&Observation>,
        class: &str,
        detail: &str,
    ) -> Result<PathBuf> {
        let path = self.lane_dir.join(format!(
            "failure-seed-{}-round-{}-{}.json",
            case.seed, case.round, case.family
        ));
        let worker = self.retain_worker(&self.config.candidate, "production", None)?;
        let expected = observed
            .map(observation_expectation)
            .unwrap_or_else(|| case.expected.clone());
        let target = ReplayTarget { worker, expected };
        let observed = observed.map(|value| {
            json!({
                "request_hex":hex::encode(&value.request),
                "response_hex":hex::encode(&value.response),
                "outcome":value.outcome,
                "payload_hex":hex::encode(&value.payload),
                "invocation":value.invocation,
                "failure_detail":detail,
            })
        });
        let saved = self.saved_case(
            &path,
            "single",
            case,
            vec![target],
            observed,
            Some(class.to_owned()),
        )?;
        fs::write(&path, serde_json::to_vec_pretty(&saved)?)?;
        Ok(path)
    }

    fn save_raw_failure(
        &self,
        case: &GeneratedCase,
        request: &[u8],
        invocation: &Invocation,
        response: Option<&[u8]>,
        class: &str,
        detail: &str,
    ) -> Result<PathBuf> {
        let path = self.lane_dir.join(format!(
            "failure-seed-{}-round-{}-{}.json",
            case.seed, case.round, case.family
        ));
        let worker = self.retain_worker(&self.config.candidate, "production", None)?;
        let response = response.or(invocation.response.as_deref());
        let expected = ReplayExpectation {
            outcome: None,
            error_code: None,
            payload_sha256: None,
            exit_code: invocation.exit_code,
            output_present: Some(response.is_some()),
            raw_invocation: true,
            invocation_failure: invocation
                .failure
                .as_ref()
                .map(|value| format!("{value:?}")),
            predicate: None,
        };
        let saved = self.saved_case(
            &path,
            "single",
            case,
            vec![ReplayTarget { worker, expected }],
            Some(json!({
                "request_hex":hex::encode(request),
                "response_hex":response.map(hex::encode),
                "invocation":invocation,
                "failure_detail":detail,
            })),
            Some(class.to_owned()),
        )?;
        fs::write(&path, serde_json::to_vec_pretty(&saved)?)?;
        Ok(path)
    }
}

/// Run the generated native typed-kernel and protocol campaign.
pub(super) fn run(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
    budget: Duration,
    seed: u64,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<Value> {
    ensure!(!budget.is_zero(), "seeded native fuzz budget must be nonzero");
    let lane_dir = artifacts.join(LANE);
    fs::create_dir_all(&lane_dir)?;
    let context = CampaignContext::new(
        config,
        lane_dir.clone(),
        source_identities,
        binary_identities,
    )?;
    let templates = templates(fixtures)?;
    let started = Instant::now();
    let mut counters = Counters::default();
    let mut random = SplitMix64::new(seed);
    let mut round = 0u64;

    while started.elapsed() < budget {
        if !run_round(
            &context,
            &templates,
            &mut counters,
            &mut random,
            seed,
            round,
            started,
            budget,
        )? {
            break;
        }
        round = round.checked_add(1).context("seeded fuzz round overflow")?;
    }

    let elapsed = started.elapsed();
    ensure!(
        elapsed >= budget,
        "seeded native fuzz generation stopped before its selected budget"
    );
    ensure!(counters.generated > 0, "seeded native fuzz generated no cases");
    ensure!(
        counters.passing == counters.generated && counters.failures == 0,
        "seeded native fuzz has failed generated cases"
    );

    let io_control = io_control(&context)?;
    *counters
        .malformed_frames
        .entry("io".to_owned())
        .or_default() += 1;
    for operation in 1..=8 {
        let name = operation_name(operation)?;
        ensure!(
            counters.operations.get(name).copied().unwrap_or_default() > 0,
            "seeded native fuzz omitted operation {name}"
        );
    }
    for outcome in ["accepted", "rejected", "missing-context", "unsupported"] {
        ensure!(
            counters.outcomes.get(outcome).copied().unwrap_or_default() > 0,
            "seeded native fuzz omitted normalized outcome {outcome}"
        );
    }
    for class in ["protocol", "io"] {
        ensure!(
            counters
                .malformed_frames
                .get(class)
                .copied()
                .unwrap_or_default()
                > 0,
            "seeded native fuzz omitted malformed {class} observation"
        );
    }

    ensure!(
        super::source_identities(config)?.value == context.source_identities,
        "seeded native campaign source/profile identities changed during generation"
    );
    ensure!(
        binaries(config)? == context.binary_identities,
        "seeded native campaign binary identities changed during generation"
    );

    let replay_control = replay_control(&context, &templates[0], seed, round)?;
    let excluded_from_generated = json!({
        "fixtures":templates.len(),
        "mutants":1,
        "setup":counters.setup,
        "controls":4,
    });
    let report = json!({
        "schema_version":CASE_SCHEMA_VERSION,
        "lane":LANE,
        "instrumentation":"black-box-native-lean",
        "executed":true,
        "executed_cases":counters.generated,
        "status":"passed",
        "generated_scope":"generated-inputs-only",
        "excluded_from_generated":excluded_from_generated,
        "seed":seed,
        "budget_seconds":budget.as_secs_f64(),
        "generation_elapsed_seconds":elapsed.as_secs_f64(),
        "generated":counters.generated,
        "passing":counters.passing,
        "failures":counters.failures,
        "families":counters.families,
        "operations":counters.operations,
        "outcomes":counters.outcomes,
        "malformed_frames":counters.malformed_frames,
        "io_control":io_control,
        "replay_control":replay_control,
        "source_identities":context.source_identities,
        "binary_identities":context.binary_identities,
        "case_directory":display_path(config, &lane_dir),
    });
    fs::write(
        lane_dir.join("report.json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(report)
}

/// Replay a self-contained retained native kernel case against its bound worker copies.
pub(super) fn replay(config: &Config, case_path: &Path) -> Result<Value> {
    let saved: SavedCase = serde_json::from_slice(&fs::read(case_path)?)
        .with_context(|| format!("decoding seeded native replay case {}", case_path.display()))?;
    ensure!(saved.kind == "seeded-native-v2", "not a seeded native replay case");
    ensure!(
        saved.schema_version == CASE_SCHEMA_VERSION,
        "unsupported seeded native replay case schema"
    );
    let binding = saved
        .profile_binding
        .as_ref()
        .context("seeded native replay case has no profile binding")?;
    verify_profile_binding(config, binding)?;
    ensure!(
        source_identities(config)?.value == saved.source_identities,
        "seeded native replay source identity changed"
    );
    ensure!(
        binaries(config)? == saved.binary_identities,
        "seeded native replay configured binary identity changed"
    );
    ensure!(
        !saved.targets.is_empty(),
        "seeded native replay case has no retained worker target"
    );
    if saved.normalized_failure_class.is_some() {
        ensure!(
            saved.mode == "single" && saved.targets.len() == 1,
            "seeded failure replay requires one original worker"
        );
    }
    let payload = hex::decode(&saved.payload_hex).context("seeded native replay payload hex")?;
    let request = hex::decode(&saved.request_hex).context("seeded native replay request hex")?;
    let profile_bytes = fs::read(config.root.join(&binding.path))?;
    let profile: seeded_wire::Digest = Sha256::digest(profile_bytes).into();
    if let Some(operation) = saved.operation {
        let reconstructed =
            seeded_wire::request(&profile, operation, &payload).map_err(anyhow::Error::msg)?;
        ensure!(
            reconstructed == request,
            "seeded native replay request does not bind its saved operation/payload/profile"
        );
    }

    let context = CampaignContext::new(
        config,
        case_path.parent().unwrap_or(&config.root).to_path_buf(),
        &saved.source_identities,
        &saved.binary_identities,
    )?;
    let mut observations = Vec::with_capacity(saved.targets.len());
    for target in &saved.targets {
        let executable = resolve_saved_path(case_path, &target.worker.retained_path)?;
        ensure!(executable.is_file(), "retained seeded replay worker is missing");
        ensure!(
            tools::hash_file(&executable)? == target.worker.sha256,
            "retained seeded replay worker identity changed"
        );
        let mut invocation = context.invoke_raw(
            &executable,
            target.worker.selector.as_deref(),
            saved.input_present.then_some(request.as_slice()),
        )?;
        if target.expected.raw_invocation {
            ensure!(
                invocation.exit_code == target.expected.exit_code,
                "seeded native failure replay exit changed from {:?} to {:?}",
                target.expected.exit_code,
                invocation.exit_code
            );
            if let Some(output_present) = target.expected.output_present {
                ensure!(
                    invocation.response.is_some() == output_present,
                    "seeded native failure replay output-presence changed"
                );
            }
            ensure!(
                invocation
                    .failure
                    .as_ref()
                    .map(|value| format!("{value:?}"))
                    == target.expected.invocation_failure,
                "seeded native failure replay classification changed from {:?} to {:?}",
                target.expected.invocation_failure,
                invocation.failure
            );
            let actual_class = if saved.intended_expectation.exit_code.is_some() {
                (invocation.exit_code != saved.intended_expectation.exit_code
                    || saved.intended_expectation.output_present
                        != Some(invocation.response.is_some()))
                .then_some("protocol-or-io-mismatch")
            } else if !invocation.success() {
                Some("infrastructure")
            } else {
                match invocation.response.as_deref() {
                    None => Some("protocol-missing-response"),
                    Some(response) if seeded_wire::response(response, &request).is_err() => {
                        Some("protocol-malformed-response")
                    }
                    Some(_) => None,
                }
            };
            ensure!(actual_class.is_some(), "seeded native replay completed without the saved failure predicate; refusing to fabricate a replay result");
            ensure!(
                actual_class == saved.normalized_failure_class.as_deref(),
                "seeded native replay failure classification changed"
            );
            observations.push(json!({"worker":target.worker,"invocation":invocation}));
            continue;
        }

        if let Some(expected_exit) = target.expected.exit_code {
            ensure!(
                saved.normalized_failure_class.is_none(),
                "seeded failure replay requires rechecking the raw invocation predicate"
            );
            ensure!(
                invocation.exit_code == Some(expected_exit),
                "seeded native transport replay exit changed from {expected_exit} to {:?}",
                invocation.exit_code
            );
            if let Some(output_present) = target.expected.output_present {
                ensure!(
                    invocation.response.is_some() == output_present,
                    "seeded native transport replay output-presence changed"
                );
            }
            observations.push(json!({"worker":target.worker,"invocation":invocation}));
            continue;
        }
        ensure!(
            invocation.success(),
            "seeded native replay worker infrastructure failure: {:?}; stdout={} stderr={}",
            invocation.detail,
            String::from_utf8_lossy(&invocation.stdout),
            String::from_utf8_lossy(&invocation.stderr)
        );
        let response = invocation
            .response
            .take()
            .context("seeded native replay worker omitted response")?;
        let (outcome, payload) = seeded_wire::response(&response, &request).map_err(anyhow::Error::msg)?;
        let payload = payload.to_vec();
        let payload_sha256 = hex::encode(Sha256::digest(&payload));
        let observation = Observation {
            request: request.clone(),
            response,
            outcome,
            payload,
            invocation,
        };
        assert_expectation(&observation, &target.expected)?;
        // Recorded output signatures establish repeatability, never the failure predicate.
        let predicate_failure = if saved.normalized_failure_class.is_some() {
            let error = assert_expectation(&observation, &saved.intended_expectation).err()
                .context("seeded native replay completed without the saved failure predicate; refusing to fabricate a replay result")?;
            ensure!(
                saved.normalized_failure_class.as_deref() == Some("semantic-mismatch"),
                "seeded native replay failure classification changed"
            );
            Some(error.to_string())
        } else {
            None
        };
        observations.push(json!({
            "worker":target.worker,
            "outcome":outcome,
            "payload_sha256":payload_sha256,
            "invocation":observation.invocation,
            "predicate_failure":predicate_failure,
        }));
    }
    let status = if saved.normalized_failure_class.is_some() {
        "reproduced"
    } else {
        "passed"
    };
    Ok(json!({
        "schema_version":CASE_SCHEMA_VERSION,
        "kind":"seeded-native-v2",
        "executed":true,
        "status":status,
        "normalized_failure_class":saved.normalized_failure_class,
        "predicate_checked":saved.normalized_failure_class.is_some(),
        "case":display_path(config, case_path),
        "mode":saved.mode,
        "observations":observations,
    }))
}

fn templates(fixtures: &[Fixture]) -> Result<Vec<Template>> {
    let mut result = Vec::new();
    // Script fixtures can spend ordinary outputs. The standalone maturity
    // cases instead draw a genuine coinbase row from the whole seed pool.
    let coinbase = fixtures
        .iter()
        .flat_map(|fixture| &fixture.seed)
        .find_map(|entry| entry.value.as_ref().filter(|utxo| utxo.coinbase))
        .context("seeded fixture pool lacks a genuine coinbase UTXO")?;
    for fixture in fixtures
        .iter()
        .filter(|fixture| matches!(fixture.expected.as_str(), "accept" | "accept_zero_fee"))
        .take(3)
    {
        result.push(Template {
            name: fixture.name.clone(),
            fixture: fixture.clone(),
            coinbase: coinbase.clone(),
        });
    }
    ensure!(
        result
            .first()
            .is_some_and(|template| template.name == "signed-same-block-a-to-b"),
        "seeded native fuzz lacks the genuine same-block dependency fixture"
    );
    Ok(result)
}

#[allow(clippy::too_many_arguments)]
fn run_round(
    context: &CampaignContext<'_>,
    templates: &[Template],
    counters: &mut Counters,
    random: &mut SplitMix64,
    seed: u64,
    round: u64,
    started: Instant,
    budget: Duration,
) -> Result<bool> {
    macro_rules! next_case {
        () => {
            if started.elapsed() >= budget {
                return Ok(false);
            }
        };
    }
    let round_u32 = u32::try_from(round).context("seeded fuzz round does not fit a height")?;

    let template = &templates[usize::try_from(round % u64::try_from(templates.len())?)?];
    let mut generated_fixture = template.fixture.clone();
    let epoch_jitter = 1 + random.bounded(1_000)?;
    let epoch_offset = round
        .checked_mul(1_024)
        .and_then(|offset| offset.checked_add(epoch_jitter))
        .context("seeded generated parent epoch overflow")?;
    generated_fixture.parent.generation = generated_fixture
        .parent
        .generation
        .checked_add(epoch_offset)
        .context("seeded generated parent generation overflow")?;
    let preparation_label = format!("fuzz-kernel-generated-{round}-{}", template.name);
    next_case!();
    let prepared = prepared_fixture(
        context.config,
        &context.lane_dir,
        &generated_fixture,
        &preparation_label,
    )?;
    counters.setup = counters
        .setup
        .checked_add(3)
        .context("seeded generated setup counter overflow")?;
    next_case!();
    let accepted_input = varied_preparation(&prepared.input, random)?;
    let prepare_case = typed_case(
        seed,
        round,
        "prepare-semantic-state-plan-epoch",
        seeded_wire::PREPARE,
        seeded_wire::encode_preparation(&accepted_input).map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Prepare {
            input: accepted_input.clone(),
        }),
        json!({"fixture":template.name,"input":accepted_input}),
    );
    generated_semantic(context, counters, &prepare_case)?;

    if let Some(reordered) = reverse_same_block_dependency(&prepared.input)? {
        next_case!();
        let case = typed_case(
            seed,
            round,
            "prepare-same-block-ordering",
            seeded_wire::PREPARE,
            seeded_wire::encode_preparation(&reordered).map_err(anyhow::Error::msg)?,
            error_expectation(seeded_wire::KernelError::MissingUtxo),
            json!({"fixture":template.name,"input":reordered}),
        );
        generated_semantic(context, counters, &case)?;
    }

    next_case!();
    let mut missing_context = prepared.input.clone();
    let spent = ordinary_spend(&missing_context)?;
    let position = missing_context
        .snapshot
        .entries
        .iter()
        .position(|entry| entry.point == spent)
        .context("genuine seeded preparation lacks spent footprint")?;
    missing_context.snapshot.entries.remove(position);
    let case = typed_case(
        seed,
        round,
        "prepare-explicit-missing-row-outpoint",
        seeded_wire::PREPARE,
        seeded_wire::encode_preparation(&missing_context).map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::MissingContext),
        json!({"fixture":template.name,"input":missing_context}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mut collision = prepared.input.clone();
    let created = seeded_wire::OutPoint {
        hash: collision
            .block
            .transactions
            .first()
            .context("genuine seeded preparation lacks coinbase")?
            .id,
        index: 0,
    };
    let vacancy = collision
        .snapshot
        .entries
        .iter_mut()
        .find(|entry| entry.point == created)
        .context("genuine seeded preparation lacks output vacancy")?;
    ensure!(
        vacancy.value.is_none(),
        "genuine seeded output witness is not vacant"
    );
    vacancy.value = Some(template.coinbase.clone());
    let case = typed_case(
        seed,
        round,
        "prepare-explicit-vacancy-collision",
        seeded_wire::PREPARE,
        seeded_wire::encode_preparation(&collision).map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::OutputCollision),
        json!({"fixture":template.name,"input":collision}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mut unsupported = prepared.input.clone();
    unsupported.package = 2;
    let case = typed_case(
        seed,
        round,
        "prepare-package-unsupported",
        seeded_wire::PREPARE,
        seeded_wire::encode_preparation(&unsupported).map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::Unsupported),
        json!({"fixture":template.name,"input":unsupported}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let finalize = typed_case(
        seed,
        round,
        "finalize-genuine-sdk-receipts",
        seeded_wire::FINALIZE,
        seeded_wire::finalize_payload(
            &prepared.input,
            &prepared.plan,
            &prepared.transition.results,
        )
        .map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Finalize {
            transition: prepared.transition.clone(),
        }),
        json!({"fixture":template.name,"input":prepared.input,"plan":prepared.plan,"results":prepared.transition.results}),
    );
    generated_semantic(context, counters, &finalize)?;

    next_case!();
    let mut duplicate = prepared.transition.results.clone();
    duplicate.push(
        duplicate
            .first()
            .context("genuine seeded transition lacks primitive receipts")?
            .clone(),
    );
    let case = typed_case(
        seed,
        round,
        "finalize-result-multiplicity",
        seeded_wire::FINALIZE,
        seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &duplicate)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::DuplicateResult),
        json!({"fixture":template.name,"results":duplicate}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mut failed_script = prepared.transition.results.clone();
    let script = failed_script
        .iter_mut()
        .find(|result| result.job.kind == 1)
        .context("genuine seeded transition lacks script receipt")?;
    script.output = vec![1, random.byte()];
    let case = typed_case(
        seed,
        round,
        "finalize-result-output-authentication",
        seeded_wire::FINALIZE,
        seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &failed_script)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::PrimitiveFailed),
        json!({"fixture":template.name,"results":failed_script}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mut unexpected = prepared.transition.results.clone();
    let mut stray = unexpected
        .first()
        .context("genuine seeded transition lacks primitive receipts")?
        .clone();
    stray.job.id = stray
        .job
        .id
        .saturating_add(1_000 + random.bounded(1_000)? as u32);
    unexpected.push(stray);
    let case = typed_case(
        seed,
        round,
        "finalize-result-identity",
        seeded_wire::FINALIZE,
        seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &unexpected)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::UnexpectedResult),
        json!({"fixture":template.name,"results":unexpected}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let commit_case = typed_case(
        seed,
        round,
        "commit-genuine-transition-fresh-epoch",
        seeded_wire::COMMIT,
        seeded_wire::commit_payload(
            &prepared.input.snapshot.identity,
            &prepared.input,
            &prepared.transition,
        )
        .map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Commit {
            parent: prepared.input.snapshot.identity.clone(),
            transition: prepared.transition.clone(),
        }),
        json!({"fixture":template.name,"parent":prepared.input.snapshot.identity,"transition":prepared.transition}),
    );
    let committed = generated_semantic(context, counters, &commit_case)?;
    let record = seeded_wire::decode_commit(&committed.payload).map_err(anyhow::Error::msg)?;

    next_case!();
    let mut stale_parent = prepared.input.snapshot.identity.clone();
    stale_parent.generation = stale_parent
        .generation
        .saturating_add(1 + random.bounded(7)?);
    let case = typed_case(
        seed,
        round,
        "commit-stale-parent-epoch",
        seeded_wire::COMMIT,
        seeded_wire::commit_payload(&stale_parent, &prepared.input, &prepared.transition)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::StaleParent),
        json!({"fixture":template.name,"current":stale_parent,"transition":prepared.transition}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let undo_case = typed_case(
        seed,
        round,
        "undo-independent-reverse-journal",
        seeded_wire::UNDO,
        seeded_wire::undo_payload(&record.committed, &prepared.input, &record)
            .map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Undo {
            parent: prepared.input.snapshot.identity.clone(),
            committed: record.committed.clone(),
            changes: reverse_changes(&prepared.plan.changes),
        }),
        json!({"fixture":template.name,"current":record.committed,"record":record}),
    );
    generated_semantic(context, counters, &undo_case)?;

    next_case!();
    let mut journal_entries = prepared.input.snapshot.entries.clone();
    let journal_noise = loop {
        let mut hash = random.digest();
        hash[..8].copy_from_slice(&round.to_le_bytes());
        let point = seeded_wire::OutPoint {
            hash,
            index: random.next() as u32,
        };
        if journal_entries.iter().all(|entry| entry.point != point) {
            break point;
        }
    };
    journal_entries.push(seeded_wire::ReadEntry {
        point: journal_noise.clone(),
        value: None,
    });
    journal_entries.sort_by(|left, right| left.point.cmp(&right.point));
    let mut journal_changes = prepared.plan.changes.clone();
    let generated_after = journal_changes
        .iter()
        .find_map(|change| change.after.clone())
        .context("genuine seeded journal lacks a created UTXO")?;
    journal_changes.push(seeded_wire::Change {
        point: journal_noise,
        before: None,
        after: Some(generated_after),
    });
    let after = canonical_entries(&journal_entries, &journal_changes)?;
    let case = typed_case(
        seed,
        round,
        "apply-forward-independent-journal",
        seeded_wire::APPLY_JOURNAL,
        seeded_wire::journal_payload(&journal_entries, &journal_changes).map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Journal {
            entries: journal_entries.clone(),
            changes: journal_changes.clone(),
            reverse: false,
        }),
        json!({"fixture":template.name,"entries":journal_entries,"changes":journal_changes}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let case = typed_case(
        seed,
        round,
        "reverse-independent-journal",
        seeded_wire::REVERSE_JOURNAL,
        seeded_wire::journal_payload(&after, &journal_changes).map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::Journal {
            entries: after.clone(),
            changes: journal_changes.clone(),
            reverse: true,
        }),
        json!({"fixture":template.name,"entries":after,"changes":journal_changes}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mature_jitter = random.bounded(5)? as u32;
    let mature_offset = round_u32
        .checked_mul(8)
        .and_then(|offset| offset.checked_add(mature_jitter))
        .and_then(|offset| offset.checked_add(100))
        .context("seeded generated maturity offset overflow")?;
    let mature_height = template
        .coinbase
        .height
        .checked_add(mature_offset)
        .context("seeded generated mature height overflow")?;
    let case = typed_case(
        seed,
        round,
        "coinbase-maturity-height-package",
        seeded_wire::COINBASE_SPEND,
        seeded_wire::coinbase_spend_payload(2, 0, mature_height, &template.coinbase, false)
            .map_err(anyhow::Error::msg)?,
        predicate_expectation(SemanticPredicate::EmptyPayload),
        json!({"fixture":template.name,"height":mature_height,"package":0,"utxo":template.coinbase}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let private_jitter = random.bounded(1_000)? as u32;
    let private_height = 200u32
        .checked_add(
            round_u32
                .checked_mul(1_024)
                .and_then(|offset| offset.checked_add(private_jitter))
                .context("seeded private maturity offset overflow")?,
        )
        .context("seeded private maturity height overflow")?;
    let mut activation_utxo = template.coinbase.clone();
    activation_utxo.height = private_height - 100;
    let case = typed_case(
        seed,
        round,
        "coinbase-private-package-boundary",
        seeded_wire::COINBASE_SPEND,
        seeded_wire::coinbase_spend_payload(2, 1, private_height, &activation_utxo, false)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::ImmatureCoinbase),
        json!({"fixture":template.name,"height":private_height,"package":1,"utxo":activation_utxo}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let height = round_u32;
    let case = typed_case(
        seed,
        round,
        "subsidy-regtest-height",
        seeded_wire::SUBSIDY,
        height.to_le_bytes().to_vec(),
        predicate_expectation(SemanticPredicate::Subsidy { height }),
        json!({"height":height}),
    );
    generated_semantic(context, counters, &case)?;

    next_case!();
    let mut hostile_frame = context.request(&typed_case(
        seed,
        round,
        "transport-source",
        seeded_wire::SUBSIDY,
        height.to_le_bytes().to_vec(),
        accepted_expectation(),
        json!({}),
    ))?;
    let hostile_mode = random.bounded(5)?;
    let expected_exit = match hostile_mode {
        0 => {
            let magic = 2 + usize::try_from(random.bounded(4)?)?;
            hostile_frame[..magic]
                .iter_mut()
                .for_each(|byte| *byte ^= random.byte() | 1);
            2
        }
        1 => {
            hostile_frame[4..8].copy_from_slice(&(random.next() as u32 | 2).to_le_bytes());
            2
        }
        2 => 2,
        3 => {
            hostile_frame.extend_from_slice(&random.next().to_le_bytes());
            2
        }
        4 => {
            hostile_frame[40..44].copy_from_slice(&0u32.to_le_bytes());
            2
        }
        _ => 2,
    };
    if hostile_mode == 2 {
        let trim = 1 + usize::try_from(random.bounded(u64::try_from(hostile_frame.len() - 1)?)?)?;
        hostile_frame.truncate(hostile_frame.len() - trim);
    }
    let case = transport_case(
        seed,
        round,
        "hostile-outer-protocol-frame",
        hostile_frame,
        true,
        expected_exit,
        false,
    );
    generated_transport(context, counters, &case, "protocol")?;

    next_case!();
    let mut truncated_height = round_u32.to_le_bytes()[..3].to_vec();
    truncated_height[0] ^= random.byte();
    let truncated_payload = seeded_wire::request(&context.profile_digest()?, seeded_wire::SUBSIDY, &truncated_height)
        .map_err(anyhow::Error::msg)?;
    let case = transport_case(
        seed,
        round,
        "hostile-truncated-operation-payload",
        truncated_payload,
        true,
        2,
        false,
    );
    generated_transport(context, counters, &case, "protocol")?;

    Ok(true)
}

fn generated_semantic(
    context: &CampaignContext<'_>,
    counters: &mut Counters,
    case: &GeneratedCase,
) -> Result<Observation> {
    let observation = context.observe_generated(case)?;
    counters.passed(case, observation.outcome)?;
    Ok(observation)
}

fn generated_transport(
    context: &CampaignContext<'_>,
    counters: &mut Counters,
    case: &GeneratedCase,
    class: &str,
) -> Result<()> {
    let request = context.request(case)?;
    let invocation = context.invoke_raw(
        &context.config.candidate,
        None,
        case.input_present.then_some(request.as_slice()),
    )?;
    let expected_exit = case
        .expected
        .exit_code
        .context("transport case has no expected exit")?;
    if invocation.exit_code != Some(expected_exit)
        || case.expected.output_present != Some(invocation.response.is_some())
    {
        return Err(context.raw_failure(
            case,
            &request,
            &invocation,
            invocation.response.as_deref(),
            "protocol-or-io-mismatch",
            &format!(
                "expected exit {expected_exit} with output {:?}, observed exit {:?} with output {}",
                case.expected.output_present,
                invocation.exit_code,
                invocation.response.is_some()
            ),
        ));
    }
    counters.transport(case, class);
    Ok(())
}

fn io_control(context: &CampaignContext<'_>) -> Result<Value> {
    let invocation = context.invoke_raw(&context.config.candidate, None, None)?;
    ensure!(
        invocation.exit_code == Some(3) && invocation.response.is_none(),
        "seeded native missing-input control was not classified as IO: {invocation:?}"
    );
    Ok(json!({
        "executed":true,
        "status":"passed",
        "classification":"io",
        "invocation":invocation,
    }))
}

fn replay_control(
    context: &CampaignContext<'_>,
    template: &Template,
    seed: u64,
    round: u64,
) -> Result<Value> {
    let mutant = context
        .config
        .root
        .join("lean/.lake/build/bin/seeded_control");
    ensure!(mutant.is_file(), "seeded control executable is missing");
    let height = template.coinbase.height.saturating_add(99);
    let case = typed_case(
        seed,
        round,
        "replay-control-ignore-maturity",
        seeded_wire::COINBASE_SPEND,
        seeded_wire::coinbase_spend_payload(2, 0, height, &template.coinbase, false)
            .map_err(anyhow::Error::msg)?,
        error_expectation(seeded_wire::KernelError::ImmatureCoinbase),
        json!({"fixture":template.name,"height":height,"package":0,"utxo":template.coinbase}),
    );
    let case_path = context.lane_dir.join("replay-control-ignore-maturity.json");
    let production = context.retain_worker(&context.config.candidate, "production", None)?;
    let mutant_worker =
        context.retain_worker(&mutant, "ignore-maturity-mutant", Some("ignore-maturity"))?;
    let mutant_expectation = ReplayExpectation {
        outcome: Some(0),
        error_code: None,
        payload_sha256: Some(hex::encode(Sha256::digest(b""))),
        exit_code: None,
        output_present: None,
        raw_invocation: false,
        invocation_failure: None,
        predicate: None,
    };
    let mut saved = context.saved_case(
        &case_path,
        "production-reject-mutant-accept-control",
        &case,
        vec![
            ReplayTarget {
                worker: production.clone(),
                expected: case.expected.clone(),
            },
            ReplayTarget {
                worker: mutant_worker.clone(),
                expected: mutant_expectation.clone(),
            },
        ],
        None,
        None,
    )?;
    fs::write(&case_path, serde_json::to_vec_pretty(&saved)?)?;

    let production_observation = context.invoke_semantic(&context.config.candidate, None, &case)?;
    assert_expectation(&production_observation, &case.expected)?;
    let mutant_observation = context.invoke_semantic(&mutant, Some("ignore-maturity"), &case)?;
    assert_expectation(&mutant_observation, &mutant_expectation)?;
    ensure!(
        mutant_observation.payload.is_empty(),
        "ignore-maturity mutant did not produce an empty successful payload"
    );
    saved.observed = Some(json!({
        "production":{
            "request_hex":hex::encode(&production_observation.request),
            "response_hex":hex::encode(&production_observation.response),
            "outcome":production_observation.outcome,
            "payload_hex":hex::encode(&production_observation.payload),
            "invocation":production_observation.invocation,
        },
        "mutant":{
            "request_hex":hex::encode(&mutant_observation.request),
            "response_hex":hex::encode(&mutant_observation.response),
            "outcome":mutant_observation.outcome,
            "payload_hex":hex::encode(&mutant_observation.payload),
            "invocation":mutant_observation.invocation,
        },
    }));
    fs::write(&case_path, serde_json::to_vec_pretty(&saved)?)?;

    let replay_result = replay(context.config, &case_path)?;
    ensure!(
        replay_result["status"] == "passed" && replay_result["executed"] == true,
        "seeded maturity control did not replay in the same semantic classes"
    );

    let semantic_path = context
        .lane_dir
        .join("replay-control-semantic-failure.json");
    let semantic_case = context.saved_case(
        &semantic_path,
        "single",
        &case,
        vec![ReplayTarget {
            worker: mutant_worker,
            expected: observation_expectation(&mutant_observation),
        }],
        saved.observed.clone(),
        Some("semantic-mismatch".to_owned()),
    )?;
    fs::write(&semantic_path, serde_json::to_vec_pretty(&semantic_case)?)?;
    let semantic_replay = replay(context.config, &semantic_path)?;
    ensure!(
        semantic_replay["status"] == "reproduced" && semantic_replay["predicate_checked"] == true,
        "seeded semantic discrepancy did not recheck its intended rejection"
    );

    let passing_case = typed_case(
        seed,
        round,
        "replay-control-passing-subsidy",
        seeded_wire::SUBSIDY,
        0u32.to_le_bytes().to_vec(),
        predicate_expectation(SemanticPredicate::Subsidy { height: 0 }),
        json!({"height":0}),
    );
    let passing_observation =
        context.invoke_semantic(&context.config.candidate, None, &passing_case)?;
    assert_expectation(&passing_observation, &passing_case.expected)?;
    let passing_path = context.lane_dir.join("replay-control-passing-failure.json");
    let passing_saved = context.saved_case(
        &passing_path,
        "single",
        &passing_case,
        vec![ReplayTarget {
            worker: production,
            expected: observation_expectation(&passing_observation),
        }],
        None,
        Some("semantic-mismatch".to_owned()),
    )?;
    fs::write(&passing_path, serde_json::to_vec_pretty(&passing_saved)?)?;
    let passing_rejection = replay(context.config, &passing_path).err().context(
        "seeded native replay fabricated a reproduced failure for a passing independent predicate",
    )?;
    ensure!(
        passing_rejection
            .to_string()
            .contains("without the saved failure predicate"),
        "seeded native passing-failure control failed for an unrelated reason: {passing_rejection:#}"
    );

    let mut missing_profile: Value = serde_json::from_slice(&fs::read(&case_path)?)?;
    missing_profile
        .as_object_mut()
        .context("saved seeded maturity replay control is not an object")?
        .remove("profile_binding");
    let missing_profile_path = context.lane_dir.join("replay-control-missing-profile.json");
    fs::write(
        &missing_profile_path,
        serde_json::to_vec_pretty(&missing_profile)?,
    )?;
    ensure!(
        replay(context.config, &missing_profile_path).is_err(),
        "seeded native replay accepted a control case with its profile binding removed"
    );

    Ok(json!({
        "executed":true,
        "status":"passed",
        "baseline_production_rejection":{
            "outcome":production_observation.outcome,
            "error_code":seeded_wire::KernelError::ImmatureCoinbase as u32,
        },
        "mutant_acceptance":{
            "outcome":mutant_observation.outcome,
            "payload_sha256":hex::encode(Sha256::digest(&mutant_observation.payload)),
        },
        "case_path":display_path(context.config, &case_path),
        "case_sha256":tools::hash_file(&case_path)?,
        "same_class_replay":replay_result,
        "semantic_failure_replay":{
            "executed":true,"status":"passed",
            "case_path":display_path(context.config, &semantic_path),
            "case_sha256":tools::hash_file(&semantic_path)?,
            "replay":semantic_replay,
        },
        "passing_failure_rejection":{
            "executed":true,"status":"passed",
            "case_path":display_path(context.config, &passing_path),
            "case_sha256":tools::hash_file(&passing_path)?,
            "detail":passing_rejection.to_string(),
        },
        "missing_profile_rejection":{
            "executed":true,
            "status":"passed",
            "case_path":display_path(context.config, &missing_profile_path),
            "case_sha256":tools::hash_file(&missing_profile_path)?,
        },
    }))
}

fn typed_case(
    seed: u64,
    round: u64,
    family: &str,
    operation: u32,
    payload: Vec<u8>,
    expected: ReplayExpectation,
    decoded_case: Value,
) -> GeneratedCase {
    GeneratedCase {
        seed,
        round,
        family: family.to_owned(),
        operation: Some(operation),
        payload,
        wire_request: None,
        input_present: true,
        expected,
        decoded_case,
    }
}

fn transport_case(
    seed: u64,
    round: u64,
    family: &str,
    request: Vec<u8>,
    input_present: bool,
    exit_code: i32,
    output_present: bool,
) -> GeneratedCase {
    GeneratedCase {
        seed,
        round,
        family: family.to_owned(),
        operation: None,
        payload: Vec::new(),
        wire_request: Some(request),
        input_present,
        expected: ReplayExpectation {
            outcome: None,
            error_code: None,
            payload_sha256: None,
            exit_code: Some(exit_code),
            output_present: Some(output_present),
            raw_invocation: false,
            invocation_failure: None,
            predicate: None,
        },
        decoded_case: json!({"transport":family}),
    }
}

fn accepted_expectation() -> ReplayExpectation {
    ReplayExpectation {
        outcome: Some(0),
        error_code: None,
        payload_sha256: None,
        exit_code: None,
        output_present: None,
        raw_invocation: false,
        invocation_failure: None,
        predicate: None,
    }
}

fn error_expectation(error: seeded_wire::KernelError) -> ReplayExpectation {
    ReplayExpectation {
        outcome: Some(error.outcome()),
        error_code: Some(error as u32),
        payload_sha256: Some(hex::encode(Sha256::digest((error as u32).to_le_bytes()))),
        exit_code: None,
        output_present: None,
        raw_invocation: false,
        invocation_failure: None,
        predicate: None,
    }
}

fn observation_expectation(observation: &Observation) -> ReplayExpectation {
    let error_code = if observation.outcome == 0 {
        None
    } else {
        let bytes: Option<[u8; 4]> = observation.payload.as_slice().try_into().ok();
        bytes.map(u32::from_le_bytes)
    };
    ReplayExpectation {
        outcome: Some(observation.outcome),
        error_code,
        payload_sha256: Some(hex::encode(Sha256::digest(&observation.payload))),
        exit_code: None,
        output_present: None,
        raw_invocation: false,
        invocation_failure: None,
        predicate: None,
    }
}

fn assert_expectation(observation: &Observation, expected: &ReplayExpectation) -> Result<()> {
    let outcome = expected
        .outcome
        .context("semantic replay expectation has no outcome")?;
    ensure!(
        observation.outcome == outcome,
        "seeded outcome {} did not match expected {outcome}",
        observation.outcome
    );
    if let Some(error_code) = expected.error_code {
        let bytes: [u8; 4] = observation
            .payload
            .as_slice()
            .try_into()
            .context("seeded rejection did not carry exactly one error code")?;
        ensure!(
            u32::from_le_bytes(bytes) == error_code,
            "seeded error code {} did not match expected {error_code}",
            u32::from_le_bytes(bytes)
        );
    }
    if let Some(payload_sha256) = &expected.payload_sha256 {
        ensure!(
            hex::encode(Sha256::digest(&observation.payload)) == *payload_sha256,
            "seeded payload identity changed"
        );
    }
    if let Some(predicate) = &expected.predicate {
        assert_semantic_predicate(predicate, observation)?;
    }
    Ok(())
}

fn predicate_expectation(predicate: SemanticPredicate) -> ReplayExpectation {
    let mut expected = accepted_expectation();
    expected.predicate = Some(predicate);
    expected
}

fn assert_semantic_predicate(
    predicate: &SemanticPredicate,
    observation: &Observation,
) -> Result<()> {
    match predicate {
        SemanticPredicate::Prepare { input } => {
            let plan = seeded_wire::decode_plan(&observation.payload).map_err(anyhow::Error::msg)?;
            let model = state_model::check(input, &plan)?;
            ensure!(
                model["status"] == "passed",
                "independent prepare model did not pass"
            );
            ensure!(
                plan.binding.parent == input.snapshot.identity
                    && plan.binding.block_id == input.block.id,
                "prepared plan did not retain original parent and block identity"
            );
        }
        SemanticPredicate::Finalize { transition } => {
            ensure!(
                seeded_wire::decode_transition(&observation.payload).map_err(anyhow::Error::msg)?
                    == *transition,
                "finalize did not preserve genuine prepared SDK receipts"
            );
        }
        SemanticPredicate::Commit { parent, transition } => {
            let record = seeded_wire::decode_commit(&observation.payload).map_err(anyhow::Error::msg)?;
            ensure!(
                record.transition == *transition,
                "commit changed transition"
            );
            ensure!(
                record.committed.network == parent.network
                    && record.committed.block_hash == transition.plan.binding.block_id
                    && record.committed.height == transition.plan.height
                    && record.committed.commitment == transition.commitment
                    && record.committed.generation == parent.generation + 1,
                "commit did not create independently expected fresh parent epoch"
            );
        }
        SemanticPredicate::Undo {
            parent,
            committed,
            changes,
        } => {
            let undo = seeded_wire::decode_undo(&observation.payload).map_err(anyhow::Error::msg)?;
            ensure!(
                undo.changes == *changes,
                "undo did not reverse journal order"
            );
            ensure!(
                undo.restored.network == parent.network
                    && undo.restored.block_hash == parent.block_hash
                    && undo.restored.height == parent.height
                    && undo.restored.commitment == parent.commitment
                    && undo.restored.generation == committed.generation + 1,
                "undo did not restore parent under a fresh epoch"
            );
        }
        SemanticPredicate::Journal {
            entries,
            changes,
            reverse,
        } => {
            let expected = if *reverse {
                canonical_entries(entries, &reverse_changes(changes))?
            } else {
                canonical_entries(entries, changes)?
            };
            ensure!(
                seeded_wire::decode_entries(&observation.payload).map_err(anyhow::Error::msg)? == expected,
                "journal disagrees with independent finite-map model"
            );
        }
        SemanticPredicate::EmptyPayload => {
            ensure!(
                observation.payload.is_empty(),
                "accepted coinbase spend carried a payload"
            );
        }
        SemanticPredicate::Subsidy { height } => {
            let bytes: [u8; 8] = observation
                .payload
                .as_slice()
                .try_into()
                .context("subsidy result is not i64")?;
            ensure!(
                i64::from_le_bytes(bytes) == subsidy(*height),
                "subsidy result disagrees with independent regtest schedule"
            );
        }
    }
    Ok(())
}

fn varied_preparation(
    input: &seeded_wire::PreparationInput,
    random: &mut SplitMix64,
) -> Result<seeded_wire::PreparationInput> {
    let mut varied = input.clone();
    varied.snapshot.identity.generation = varied
        .snapshot
        .identity
        .generation
        .checked_add(1 + random.bounded(1_000)?)
        .context("seeded parent epoch overflow")?;
    varied.block.id[0] ^= random.byte() | 1;
    let output = varied
        .block
        .transactions
        .first_mut()
        .and_then(|transaction| transaction.outputs.first_mut())
        .context("genuine seeded preparation lacks coinbase output")?;
    if output.value > 0 {
        output.value -= 1;
    }
    if output.script.is_empty() {
        output.script.push(random.byte());
    } else {
        output.script[0] ^= random.byte() | 1;
    }
    seeded_wire::bind_input(&mut varied).map_err(anyhow::Error::msg)?;
    Ok(varied)
}

fn reverse_same_block_dependency(
    input: &seeded_wire::PreparationInput,
) -> Result<Option<seeded_wire::PreparationInput>> {
    for consumer_index in 2..input.block.transactions.len() {
        let consumer = &input.block.transactions[consumer_index];
        if let Some(producer_index) = (1..consumer_index).find(|producer_index| {
            let producer = &input.block.transactions[*producer_index];
            consumer
                .inputs
                .iter()
                .any(|input| input.point.hash == producer.id)
        }) {
            let mut reordered = input.clone();
            reordered
                .block
                .transactions
                .swap(producer_index, consumer_index);
            seeded_wire::bind_input(&mut reordered).map_err(anyhow::Error::msg)?;
            return Ok(Some(reordered));
        }
    }
    Ok(None)
}

fn ordinary_spend(input: &seeded_wire::PreparationInput) -> Result<seeded_wire::OutPoint> {
    input
        .block
        .transactions
        .iter()
        .skip(1)
        .flat_map(|transaction| transaction.inputs.iter())
        .next()
        .map(|input| input.point.clone())
        .context("genuine seeded preparation lacks an ordinary transparent input")
}

fn canonical_entries(
    entries: &[seeded_wire::ReadEntry],
    changes: &[seeded_wire::Change],
) -> Result<Vec<seeded_wire::ReadEntry>> {
    let mut map = BTreeMap::new();
    for entry in entries {
        ensure!(
            map.insert(entry.point.clone(), entry.clone()).is_none(),
            "independent journal model saw duplicate footprint point"
        );
    }
    for change in changes {
        let entry = map
            .get_mut(&change.point)
            .context("independent journal model lacks changed point")?;
        ensure!(
            entry.value == change.before,
            "independent journal predecessor differs"
        );
        entry.value = change.after.clone();
    }
    Ok(map.into_values().collect())
}

fn reverse_changes(changes: &[seeded_wire::Change]) -> Vec<seeded_wire::Change> {
    changes
        .iter()
        .rev()
        .map(|change| seeded_wire::Change {
            point: change.point.clone(),
            before: change.after.clone(),
            after: change.before.clone(),
        })
        .collect()
}

fn subsidy(height: u32) -> i64 {
    let halvings = (u64::from(height) + 1) / 288;
    if height == 0 || halvings >= 30 {
        0
    } else {
        625_000_000 / (1_i64 << halvings)
    }
}

fn operation_name(operation: u32) -> Result<&'static str> {
    Ok(match operation {
        seeded_wire::PREPARE => "prepare",
        seeded_wire::FINALIZE => "finalize",
        seeded_wire::COMMIT => "commit",
        seeded_wire::UNDO => "undo",
        seeded_wire::APPLY_JOURNAL => "apply-journal",
        seeded_wire::REVERSE_JOURNAL => "reverse-journal",
        seeded_wire::COINBASE_SPEND => "coinbase-spend",
        seeded_wire::SUBSIDY => "subsidy",
        _ => bail!("unknown seeded operation {operation}"),
    })
}

fn outcome_name(outcome: u32) -> Result<&'static str> {
    Ok(match outcome {
        0 => "accepted",
        1 => "rejected",
        2 => "missing-context",
        3 => "unsupported",
        _ => bail!("unknown seeded normalized outcome {outcome}"),
    })
}

fn verify_profile_binding(config: &Config, binding: &ProfileBinding) -> Result<()> {
    let path = Path::new(&binding.path);
    ensure!(
        !path.is_absolute()
            && path
                .components()
                .all(|component| matches!(component, Component::Normal(_))),
        "unsafe seeded replay profile path"
    );
    ensure!(
        binding.path == BASE_PROFILE_PATH,
        "seeded native replay profile is not the immutable baseline profile"
    );
    ensure!(
        binding.profile_id == "zebra-7.1.0-seeded-regtest-v2",
        "seeded native replay profile ID changed"
    );
    let bytes = fs::read(config.root.join(path)).context("seeded replay profile binding is missing")?;
    ensure!(
        tools::hash_bytes(&bytes) == binding.sha256,
        "seeded native replay profile identity changed"
    );
    Ok(())
}

fn resolve_saved_path(case_path: &Path, stored: &str) -> Result<PathBuf> {
    let mut components = Path::new(stored).components();
    let (Some(Component::Normal(filename)), None) = (components.next(), components.next()) else {
        bail!("retained seeded worker must be a filename in the case bundle");
    };
    let directory = case_path.parent().context("seeded replay case has no parent")?.join("replay-workers");
    ensure!(fs::symlink_metadata(&directory)?.is_dir(), "seeded replay workers directory must be local to the case");
    let executable = directory.join(filename);
    ensure!(fs::symlink_metadata(&executable)?.is_file(), "retained seeded worker is not a regular file");
    Ok(executable)
}

fn display_path(config: &Config, path: &Path) -> String {
    path.strip_prefix(&config.root)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned()
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn digest(&mut self) -> seeded_wire::Digest {
        let mut digest = [0; 32];
        for chunk in digest.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        digest
    }

    fn bounded(&mut self, upper: u64) -> Result<u64> {
        ensure!(upper > 0, "seeded fuzz random upper bound is zero");
        Ok(self.next() % upper)
    }

    fn byte(&mut self) -> u8 {
        self.next() as u8
    }
}
