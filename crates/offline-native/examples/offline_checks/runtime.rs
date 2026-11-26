use std::{
    collections::BTreeMap,
    fs,
    io::Read,
    path::Path,
};

use offline_native::{profile::ConfigurationAgreement, PROFILE_ID};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use super::{generated, write_replace_json, Result, PIPE_LIVENESS_FIXTURE};

#[derive(Serialize)]
pub(super) struct WorkerIdentity {
    path: String,
    sha256: String,
}

#[derive(Serialize)]
pub(super) struct WorkerIdentities {
    offline_worker: WorkerIdentity,
    offline_context_probe: WorkerIdentity,
}

impl WorkerIdentities {
    pub(super) fn from_paths(worker: &Path, context_probe: &Path) -> Result<Self> {
        Ok(Self {
            offline_worker: worker_identity(worker)?,
            offline_context_probe: worker_identity(context_probe)?,
        })
    }
}

fn worker_identity(path: &Path) -> Result<WorkerIdentity> {
    let mut file = fs::File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buffer = [0_u8; 64 * 1024];
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Ok(WorkerIdentity {
        path: path.display().to_string(),
        sha256: hex::encode(hasher.finalize()),
    })
}

#[derive(Default, Serialize)]
pub(super) struct RuntimeObservations {
    pub configuration: Option<ConfigurationAgreement>,
    pub configuration_probe: Option<Value>,
    pub configuration_controls: Vec<Value>,
    pub cases: Vec<Value>,
    pub boundary_matrix: Vec<Value>,
    pub setup_cases: Vec<Value>,
    pub generated_campaign: Vec<Value>,
    pub continuations: Vec<Value>,
    pub context_arithmetic: Vec<Value>,
    pub generation: Option<GenerationStatistics>,
    pub adversarial: Vec<Value>,
    pub operational_errors: Vec<String>,
}

#[derive(Default, Serialize)]
struct OutcomeCounts {
    accepted: usize,
    completed_rejections: usize,
    operational: usize,
    incomplete_context: usize,
    unsupported_profile_or_era: usize,
}

impl OutcomeCounts {
    fn observe(&mut self, outcome: Option<&str>) {
        match outcome {
            Some("accepted") => self.accepted += 1,
            Some("rejected") => self.completed_rejections += 1,
            Some("incomplete_context") => self.incomplete_context += 1,
            Some("unsupported_profile_or_era") => self.unsupported_profile_or_era += 1,
            _ => self.operational += 1,
        }
    }
}

#[derive(Serialize)]
pub(super) struct GenerationStatistics {
    algorithm: &'static str,
    seed_hex: String,
    population_budget: usize,
    generated_inputs: usize,
    observed_inputs: usize,
    generation_elapsed_seconds: f64,
    plans: Vec<Value>,
    native_outcomes: OutcomeCounts,
    source_outcomes: OutcomeCounts,
    reached_native_stages: BTreeMap<String, usize>,
    reached_source_stages: BTreeMap<String, usize>,
    native_lean_rejection_codes: BTreeMap<String, usize>,
    source_rejection_families: BTreeMap<String, usize>,
}

impl GenerationStatistics {
    pub fn new(population: &generated::GeneratedPopulation) -> Self {
        Self {
            algorithm: generated::GENERATED_PRNG_ALGORITHM,
            seed_hex: format!("{:016x}", generated::GENERATED_PRNG_SEED),
            population_budget: generated::GENERATED_POPULATION_BUDGET,
            generated_inputs: population.fixtures.len(),
            observed_inputs: 0,
            generation_elapsed_seconds: population.generation_elapsed.as_secs_f64(),
            plans: population
                .rows
                .iter()
                .map(|row| {
                    json!({
                        "name": row.name,
                        "candidate_height": row.context.candidate_height,
                        "domain": row.context.domain,
                        "time_offset_seconds": row.context.time_offset_seconds,
                        "healthy_baseline": row.healthy_baseline,
                        "invalid_equihash": row.invalid_equihash,
                    })
                })
                .collect(),
            native_outcomes: OutcomeCounts::default(),
            source_outcomes: OutcomeCounts::default(),
            reached_native_stages: BTreeMap::new(),
            reached_source_stages: BTreeMap::new(),
            native_lean_rejection_codes: BTreeMap::new(),
            source_rejection_families: BTreeMap::new(),
        }
    }

    pub fn observe(&mut self, case: &Value) {
        self.observed_inputs += 1;
        self.native_outcomes.observe(
            case.pointer("/native/outcome/outcome")
                .and_then(Value::as_str),
        );
        self.source_outcomes.observe(
            case.pointer("/source/outcome/outcome")
                .and_then(Value::as_str),
        );
        let native = case.pointer("/native/outcome");
        if let Some(results) = native
            .and_then(|outcome| outcome.get("accepted").or_else(|| outcome.get("rejection")))
            .and_then(|outcome| outcome.get("results"))
            .and_then(Value::as_array)
        {
            for result in results {
                if let Some(stages) = result.pointer("/coverage/stages").and_then(Value::as_array) {
                    for stage in stages.iter().filter_map(Value::as_str) {
                        increment(&mut self.reached_native_stages, stage);
                    }
                }
            }
        }
        if let Some(stage) = case
            .pointer("/native/outcome/rejection/source/error/stage")
            .and_then(Value::as_str)
        {
            increment(&mut self.reached_native_stages, stage);
        }
        if let Some(code) = case
            .pointer("/native/outcome/rejection/source/reason_code")
            .and_then(Value::as_str)
        {
            increment(&mut self.native_lean_rejection_codes, code);
        }
        if let Some(stages) = case
            .pointer("/checks/source_full_commit_stages")
            .and_then(Value::as_array)
        {
            for stage in stages.iter().filter_map(Value::as_str) {
                increment(&mut self.reached_source_stages, stage);
            }
        }
        if let Some(family) = case
            .pointer("/source/outcome/details/source_rejection/family")
            .and_then(Value::as_str)
        {
            increment(&mut self.source_rejection_families, family);
        }
    }

    fn complete(&self) -> bool {
        self.population_budget == self.generated_inputs
            && self.observed_inputs == self.generated_inputs
            && self.generation_elapsed_seconds > 0.0
            && self.native_outcomes.operational == 0
            && self.native_outcomes.incomplete_context == 0
            && self.native_outcomes.unsupported_profile_or_era == 0
            && self.source_outcomes.operational == 0
    }
}

fn increment(counts: &mut BTreeMap<String, usize>, stage: &str) {
    *counts.entry(stage.to_owned()).or_default() += 1;
}

#[derive(Default, Serialize)]
struct CategoryCounts {
    observed: usize,
    executed: usize,
    passed: usize,
    failed: usize,
}

impl CategoryCounts {
    fn from_records(records: &[Value]) -> Self {
        let observed = records.len();
        let executed = records
            .iter()
            .filter(|record| record.get("executed") == Some(&Value::Bool(true)))
            .count();
        let passed = records
            .iter()
            .filter(|record| record.get("passed") == Some(&Value::Bool(true)))
            .count();
        Self {
            observed,
            executed,
            passed,
            failed: observed.saturating_sub(passed),
        }
    }

    fn complete(&self) -> bool {
        self.observed > 0
            && self.executed == self.observed
            && self.passed == self.observed
            && self.failed == 0
    }
}

#[derive(Default, Serialize)]
struct CheckCounts {
    observed: usize,
    executed: usize,
    passed: usize,
    failed: usize,
    by_category: BTreeMap<&'static str, CategoryCounts>,
}

impl CheckCounts {
    fn from_observations(observations: &RuntimeObservations) -> Self {
        let mut by_category = BTreeMap::new();
        for (category, records) in [
            ("configuration", &observations.configuration_controls),
            ("fixtures", &observations.cases),
            ("boundaries", &observations.boundary_matrix),
            ("setup", &observations.setup_cases),
            ("generated", &observations.generated_campaign),
            ("continuations", &observations.continuations),
            ("context_arithmetic", &observations.context_arithmetic),
            ("adversarial", &observations.adversarial),
        ] {
            by_category.insert(category, CategoryCounts::from_records(records));
        }
        let observed = by_category.values().map(|count| count.observed).sum();
        let executed = by_category.values().map(|count| count.executed).sum();
        let passed = by_category.values().map(|count| count.passed).sum();
        Self {
            observed,
            executed,
            passed,
            failed: observed.saturating_sub(passed),
            by_category,
        }
    }

    fn complete(&self) -> bool {
        self.executed > 0 && self.by_category.values().all(CategoryCounts::complete)
    }
}

#[derive(Serialize)]
struct RuntimeReport<'a> {
    schema_version: u32,
    check: &'static str,
    profile_id: &'static str,
    received_at: u64,
    workers: &'a WorkerIdentities,
    premises: Value,
    outcome: &'static str,
    counts: CheckCounts,
    worker_pipe_liveness: bool,
    #[serde(flatten)]
    observations: &'a RuntimeObservations,
}

impl RuntimeObservations {
    fn worker_pipe_liveness(&self) -> bool {
        self.cases.iter().any(|case| {
            case.get("name").and_then(Value::as_str) == Some(PIPE_LIVENESS_FIXTURE)
                && case.pointer("/checks/worker_pipe_liveness") == Some(&Value::Bool(true))
        })
    }

    pub(super) fn is_complete(&self) -> bool {
        self.configuration.is_some()
            && self
                .configuration_probe
                .as_ref()
                .is_some_and(|receipt| receipt.get("passed") == Some(&Value::Bool(true)))
            && self.operational_errors.is_empty()
            && self.worker_pipe_liveness()
            && CheckCounts::from_observations(self).complete()
            && self
                .generation
                .as_ref()
                .is_some_and(GenerationStatistics::complete)
    }

    pub fn persist(
        &self,
        output: &Path,
        received_at: u64,
        workers: &WorkerIdentities,
    ) -> Result<()> {
        let worker_pipe_liveness = self.worker_pipe_liveness();
        let counts = CheckCounts::from_observations(self);
        write_replace_json(
            &output.join("runtime.json"),
            &RuntimeReport {
                schema_version: 2,
                check: "offline_checks",
                profile_id: PROFILE_ID,
                received_at,
                workers,
                premises: json!({
                    "trusted_seed_scope": "Each case starts from an explicit declared-trusted, unauthenticated Zebra snapshot. This check does not establish genesis reachability or authenticate that imported state.",
                    "source_oracle": "The source result is a separate actual full-Commit observation against the pinned Zebra state for the exact raw candidate and seed prefix.",
                    "native_premise": "The offline worker's acceptance is conditional on the retained projection, native primitive receipts, and provider behavior; those receipts are exercised and retained here, not proved by this harness.",
                }),
                outcome: if self.is_complete() { "passed" } else { "failed" },
                counts,
                worker_pipe_liveness,
                observations: self,
            },
        )
    }
}
