//! Generated real-host SQLite state-machine campaign for seeded.
//!
//! This driver deliberately treats the host as an opaque durable process.  The
//! shadow model derives UTXO effects from the original transaction projection
//! before a native plan is accepted, and keeps immutable views and ticket state
//! independently from SQLite.
use super::{binaries, helper_agreement, state_model, Fixture};
use crate::process::{self, Config, Invocation};
use anyhow::{anyhow, bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use validation_core::seeded_wire::{
    self, AcceptedTransition, Block, Change, CommitRecord, Digest, OutPoint, ParentId, Plan,
    PreparationInput, ReadEntry, Utxo,
};

const STOP_GENERATION: &str = "seeded state campaign generation budget reached";
const HOST_TIMEOUT: Duration = Duration::from_secs(10);
const EXTENDED_STATE_FUZZ_SECONDS: u64 = 225;

#[derive(Clone, Serialize, Deserialize)]
struct SavedAction {
    action: String,
    family: String,
    request: Value,
    expected: Value,
    response: Value,
    invocation: Invocation,
}

#[derive(Serialize, Deserialize)]
struct SavedCase {
    schema_version: u32,
    kind: String,
    outcome: String,
    seed: u64,
    initial_parent: ParentId,
    initial_seed: Vec<ReadEntry>,
    blocks: Vec<Block>,
    actions: Vec<SavedAction>,
    expected_model: Value,
    observations: Value,
    failure_class: Option<String>,
    failure: Value,
    source_identities: Value,
    binary_identities: Value,
    replay_command: String,
}

#[derive(Clone, Eq, PartialEq)]
struct ShadowView {
    parent: ParentId,
    rows: BTreeMap<OutPoint, Option<Utxo>>,
    depth: u64,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum TicketState {
    Prepared,
    Finalized,
    Consumed,
}

#[derive(Clone)]
struct Ticket {
    input: PreparationInput,
    plan: Plan,
    derived: state_model::DerivedState,
    transition: Option<AcceptedTransition>,
    state: TicketState,
}

#[derive(Clone)]
struct CommitInfo {
    previous: ShadowView,
    previous_token: Option<Digest>,
    committed: ShadowView,
    changes: Vec<Change>,
}

struct Shadow {
    active: ShadowView,
    active_token: Option<Digest>,
    immutable: BTreeMap<Digest, ShadowView>,
    tickets: BTreeMap<Digest, Ticket>,
    commits: BTreeMap<Digest, CommitInfo>,
}

struct Episode {
    seed: u64,
    id: u64,
    db: PathBuf,
    initial_parent: ParentId,
    initial_seed: Vec<ReadEntry>,
    shadow: Shadow,
    blocks: Vec<Block>,
    actions: Vec<SavedAction>,
    source_identities: Value,
    binary_identities: Value,
    infrastructure_failure: bool,
}

struct GeneratedChains<'a> {
    state_a: &'a Fixture,
    state_b: &'a Fixture,
    state_fork: &'a Fixture,
    private_before: &'a Fixture,
    private_after: &'a Fixture,
}

#[derive(Default)]
struct Counters {
    generated: u64,
    fixtures: u64,
    setup: u64,
    controls: u64,
    action_counts: BTreeMap<String, u64>,
    outcome_counts: BTreeMap<String, u64>,
    families: BTreeMap<String, u64>,
    primitive_counts: BTreeMap<String, u64>,
    episode_counts: BTreeMap<String, u64>,
    independent_effect_checks: u64,
    independent_state_observations: u64,
    generated_chain_sequences: u64,
    generated_ancestor_undos: u64,
    stale_prepared_plan_rejections: u64,
    max_generated_chain_depth: u64,
    max_generated_undo_depth: u64,
    generated_fork_origin_depths: BTreeMap<u64, u64>,
    max_generated_fork_depth: u64,
    generated_fork_snapshot_depths: BTreeMap<u64, u64>,
    private_activation_crossings: BTreeMap<String, u64>,
}

impl Counters {
    fn action(&mut self, action: &str, family: &str, status: &str) {
        self.generated += 1;
        *self.action_counts.entry(action.into()).or_default() += 1;
        *self.outcome_counts.entry(status.into()).or_default() += 1;
        *self.families.entry(family.into()).or_default() += 1;
    }

    fn fixture(&mut self) {
        self.fixtures += 1;
    }

    fn control(&mut self, family: &str) {
        self.controls += 1;
        *self.families.entry(family.into()).or_default() += 1;
    }

    fn primitive(&mut self, kind: u8) {
        *self
            .primitive_counts
            .entry(match kind {
                0 => "sha256".into(),
                1 => "transparent_script".into(),
                other => format!("unknown-{other}"),
            })
            .or_default() += 1;
    }

    fn episode(&mut self, family: &str) {
        *self.episode_counts.entry(family.into()).or_default() += 1;
    }

    fn effect_check(&mut self) {
        self.independent_effect_checks += 1;
    }

    fn state_observation(&mut self) {
        self.independent_state_observations += 1;
    }

    fn generated_commit(&mut self, depth: u64) {
        self.max_generated_chain_depth = self.max_generated_chain_depth.max(depth);
    }

    fn generated_undo(&mut self, depth: u64, ancestor_epoch: bool) {
        self.max_generated_undo_depth = self.max_generated_undo_depth.max(depth);
        if ancestor_epoch {
            self.generated_ancestor_undos += 1;
        }
    }

    fn generated_fork(&mut self, origin_depth: u64, depth: u64) {
        *self
            .generated_fork_origin_depths
            .entry(origin_depth)
            .or_default() += 1;
        self.max_generated_fork_depth = self.max_generated_fork_depth.max(depth);
    }

    fn generated_fork_snapshot(&mut self, depth: u64) {
        *self
            .generated_fork_snapshot_depths
            .entry(depth)
            .or_default() += 1;
    }

    fn private_activation_crossing(&mut self, direction: &str) {
        *self
            .private_activation_crossings
            .entry(direction.into())
            .or_default() += 1;
    }
}

struct Budget {
    deadline: Instant,
}

impl Budget {
    fn generated_action(&self) -> Result<()> {
        if Instant::now() >= self.deadline {
            bail!(STOP_GENERATION);
        }
        Ok(())
    }
}

/// A small reproducible PRNG.  It is used only to select substantive real-host
/// operation histories; no cryptographic result is synthesized from it.
struct Generator(u64);

impl Generator {
    fn new(seed: u64) -> Self {
        Self(seed | 1)
    }

    fn next(&mut self) -> u64 {
        let mut value = self.0;
        value ^= value << 7;
        value ^= value >> 9;
        value ^= value << 8;
        self.0 = value;
        value
    }

    fn index(&mut self, len: usize) -> usize {
        debug_assert!(len > 0);
        (self.next() as usize) % len
    }

    fn choose<'a, T>(&mut self, values: &'a [T]) -> &'a T {
        &values[self.index(values.len())]
    }
}

pub(super) fn run(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
    budget: Duration,
    seed: u64,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<Value> {
    ensure!(!budget.is_zero(), "seeded state fuzz budget must be positive");
    let eligibility = Instant::now();
    if config
        .deadline
        .is_some_and(|deadline| deadline < eligibility + budget)
    {
        bail!("seeded aggregate deadline cannot honor the supplied state fuzz budget");
    }
    ensure!(
        super::source_identities(config)?.value == *source_identities,
        "seeded state fuzz source/profile identities differ from the parent campaign"
    );
    ensure!(
        binaries(config)? == *binary_identities,
        "seeded state fuzz binary identities differ from the parent campaign"
    );
    let source_identities = source_identities.clone();
    let binary_identities = binary_identities.clone();
    let chains = GeneratedChains {
        state_a: fixture(fixtures, "generated-state-chain-a")?,
        state_b: fixture(fixtures, "generated-state-chain-b")?,
        state_fork: fixture(fixtures, "generated-state-chain-fork")?,
        private_before: fixture(fixtures, "generated-private-chain-before")?,
        private_after: fixture(fixtures, "generated-private-chain-after")?,
    };
    for (name, fixture) in [
        ("generated-state-chain-a", chains.state_a),
        ("generated-state-chain-b", chains.state_b),
        ("generated-state-chain-fork", chains.state_fork),
        ("generated-private-chain-before", chains.private_before),
        ("generated-private-chain-after", chains.private_after),
    ] {
        ensure!(
            fixture.expected == "scenario_only",
            "seeded generated SDK chain fixture {name} has the wrong scenario marker"
        );
    }
    let boundary = fixtures
        .iter()
        .find(|candidate| candidate.expected == "baseline_accept_private_reject_maturity")
        .context("seeded fixture export lacks the private-activation boundary")?;
    let rejected = fixtures
        .iter()
        .filter(|candidate| candidate.expected.starts_with("reject_"))
        .collect::<Vec<_>>();
    ensure!(
        !rejected.is_empty(),
        "seeded fixture export has no real semantic-rejection fixture"
    );
    fs::create_dir_all(artifacts).context("creating seeded fuzz artifact root")?;
    let lane = tempfile::Builder::new()
        .prefix("sqlite-state-machine-")
        .tempdir_in(artifacts)?
        .keep();

    let mut generator = Generator::new(seed);
    let mut counters = Counters::default();
    let mut campaign = Budget {
        deadline: Instant::now(),
    };
    let mut episode = 0u64;
    let full_reachability = budget >= Duration::from_secs(EXTENDED_STATE_FUZZ_SECONDS);

    // Three bounded controls establish each required semantic family. They
    // remain excluded from generated-input accounting; generation below is
    // solely the seeded stateful action walk.
    for family in ["lifecycle", "rejection_nonmutation", "private_activation"] {
        let result = match family {
            "lifecycle" => lifecycle_episode(
                config,
                &lane,
                &chains,
                episode,
                seed,
                &mut generator,
                &campaign,
                &mut counters,
                &source_identities,
                &binary_identities,
            ),
            "rejection_nonmutation" => rejection_episode(
                config,
                &lane,
                generator.choose::<&Fixture>(&rejected),
                episode,
                seed,
                &campaign,
                &mut counters,
                &source_identities,
                &binary_identities,
            ),
            "private_activation" => boundary_episode(
                config,
                &lane,
                boundary,
                episode,
                seed,
                &mut generator,
                &campaign,
                &mut counters,
                &source_identities,
                &binary_identities,
            ),
            _ => unreachable!("fixed seeded state episode family"),
        };
        if let Err(error) = result {
            if is_budget_stop(&error) {
                break;
            }
            return Err(error);
        }
        episode += 1;
    }

    let started = Instant::now();
    if config
        .deadline
        .is_some_and(|deadline| deadline < started + budget)
    {
        bail!("seeded aggregate deadline cannot honor the supplied state fuzz budget");
    }
    campaign = Budget {
        deadline: started + budget,
    };

    if full_reachability {
        for kind in ["state_chain", "private_activation"] {
            let result = match kind {
                "state_chain" => action_walk_episode(
                    config,
                    &lane,
                    &chains,
                    episode,
                    seed,
                    &mut generator,
                    &campaign,
                    &mut counters,
                    &source_identities,
                    &binary_identities,
                ),
                "private_activation" => private_activation_walk_episode(
                    config,
                    &lane,
                    &chains,
                    episode,
                    seed,
                    &campaign,
                    &mut counters,
                    &source_identities,
                    &binary_identities,
                ),
                _ => unreachable!("generated seeded state episode"),
            };
            match result {
                Ok(()) => episode += 1,
                Err(error) if is_budget_stop(&error) => break,
                Err(error) => return Err(error),
            }
        }
        while Instant::now() < campaign.deadline {
            let result = action_walk_episode(
                config,
                &lane,
                &chains,
                episode,
                seed,
                &mut generator,
                &campaign,
                &mut counters,
                &source_identities,
                &binary_identities,
            );
            match result {
                Ok(()) => episode += 1,
                Err(error) if is_budget_stop(&error) => break,
                Err(error) => return Err(error),
            }
        }
    } else {
        while Instant::now() < campaign.deadline {
            let result = smoke_action_episode(
                config,
                &lane,
                &chains,
                episode,
                seed,
                &campaign,
                &mut counters,
                &source_identities,
                &binary_identities,
            );
            match result {
                Ok(()) => episode += 1,
                Err(error) if is_budget_stop(&error) => break,
                Err(error) => return Err(error),
            }
        }
    }

    let elapsed = started.elapsed();
    ensure!(
        elapsed >= budget,
        "seeded state fuzz generation stopped before its selected budget"
    );
    ensure!(
        counters.generated > 0,
        "seeded state fuzz generated no host actions"
    );
    let generated_actions: &[&str] = if full_reachability {
        &[
            "prepare", "finalize", "commit", "undo", "snapshot", "reopen",
        ]
    } else {
        &["prepare", "finalize", "commit", "undo"]
    };
    for action in generated_actions {
        ensure!(
            counters
                .action_counts
                .get(*action)
                .copied()
                .unwrap_or_default()
                > 0,
            "seeded state fuzz did not exercise generated {action} actions"
        );
    }
    for family in [
        "lifecycle",
        "rejection_nonmutation",
        "private_activation",
        "sibling_fork",
        "stale_duplicate",
        "immutable_view",
        "action_walk",
    ] {
        ensure!(
            counters.families.get(family).copied().unwrap_or_default() > 0,
            "seeded state fuzz did not exercise {family}"
        );
    }
    ensure!(
        counters
            .primitive_counts
            .get("transparent_script")
            .copied()
            .unwrap_or_default()
            > 0,
        "seeded state fuzz did not execute a real transparent script primitive"
    );
    ensure!(
        counters
            .primitive_counts
            .get("sha256")
            .copied()
            .unwrap_or_default()
            > 0,
        "seeded state fuzz did not execute a real SHA-256 primitive"
    );
    if full_reachability {
        ensure!(
            counters.generated_chain_sequences > 0,
            "seeded state fuzz did not complete generated commit-A/commit-B/undo-B/undo-A"
        );
        ensure!(
            counters.max_generated_chain_depth > 1,
            "seeded state fuzz did not reach a generated descendant chain"
        );
        ensure!(
            counters.max_generated_undo_depth > 1 && counters.generated_ancestor_undos > 0,
            "seeded state fuzz did not validate generated ancestor undo with a newer epoch"
        );
        ensure!(
            counters.stale_prepared_plan_rejections > 0,
            "seeded state fuzz did not reject a stale generated prepared plan"
        );
        ensure!(
            counters
                .generated_fork_origin_depths
                .get(&1)
                .copied()
                .unwrap_or_default()
                > 0
                && counters.max_generated_fork_depth > 1,
            "seeded state fuzz did not commit a generated fork beyond the root"
        );
        ensure!(
            counters
                .generated_fork_snapshot_depths
                .get(&1)
                .copied()
                .unwrap_or_default()
                > 0,
            "seeded state fuzz did not observe a generated fork snapshot beyond the root"
        );
        for direction in ["baseline_to_private", "private_to_baseline"] {
            ensure!(
                counters
                    .private_activation_crossings
                    .get(direction)
                    .copied()
                    .unwrap_or_default()
                    > 0,
                "seeded state fuzz did not traverse generated private activation {direction}"
            );
        }
    }
    ensure!(
        super::source_identities(config)?.value == source_identities,
        "seeded state fuzz source/profile identities changed during generation"
    );
    ensure!(
        binaries(config)? == binary_identities,
        "seeded state fuzz binary identities changed during generation"
    );
    let pass_trace = lane.join("pass-trace.json");
    ensure!(
        pass_trace.is_file(),
        "seeded state fuzz did not retain an original passing action trace"
    );
    let pass_trace = pass_trace
        .strip_prefix(&config.root)
        .unwrap_or(&pass_trace)
        .to_string_lossy()
        .into_owned();

    Ok(json!({
        "schema_version": 1,
        "lane": "sqlite-state-machine",
        "instrumentation": "actual-native-host-sqlite",
        "executed": true,
        "status": "passed",
        "seed": seed,
        "budget_seconds": budget.as_secs(),
        "generation_elapsed_seconds": elapsed.as_secs_f64(),
        "generated_scope": "generated-inputs-only",
        "profile": if full_reachability {"extended"} else {"smoke"},
        "full_reachability_required": full_reachability,
        "excluded_from_generated": {
            "fixtures": counters.fixtures,
            "mutants": 0,
            "setup": counters.setup,
            "controls": counters.controls,
        },
        "generated": counters.generated,
        "passing": counters.generated,
        "failures": 0,
        "families": counters.families,
        "action_counts": counters.action_counts,
        "outcome_counts": counters.outcome_counts,
        "primitive_counts": counters.primitive_counts,
        "episode_counts": counters.episode_counts,
        "independent_state_observations": counters.independent_state_observations,
        "generated_chain_sequences": counters.generated_chain_sequences,
        "generated_ancestor_undos": counters.generated_ancestor_undos,
        "stale_prepared_plan_rejections": counters.stale_prepared_plan_rejections,
        "max_generated_chain_depth": counters.max_generated_chain_depth,
        "max_generated_undo_depth": counters.max_generated_undo_depth,
        "generated_fork_origin_depths": counters.generated_fork_origin_depths,
        "max_generated_fork_depth": counters.max_generated_fork_depth,
        "generated_fork_snapshot_depths": counters.generated_fork_snapshot_depths,
        "private_activation_crossings": counters.private_activation_crossings,
        "independent_effect_checks": counters.independent_effect_checks,
        "source_identities": source_identities,
        "binary_identities": binary_identities,
        "retained_failures": [],
        "replay_control": {
            "kind": "seeded-state-v2",
            "path": pass_trace,
            "outcome": "passing-control",
            "replay_requires_saved_failure": true,
        },
    }))
}

pub(super) fn replay(config: &Config, case_path: &Path) -> Result<Value> {
    let saved: SavedCase = serde_json::from_slice(&fs::read(case_path)?)
        .with_context(|| format!("decoding saved seeded state case {}", case_path.display()))?;
    ensure!(
        saved.schema_version == 1,
        "unsupported seeded state case schema"
    );
    ensure!(
        saved.kind == "seeded-state-v2",
        "not a seeded SQLite state replay case"
    );
    ensure!(
        saved.source_identities == super::source_identities(config)?.value,
        "saved seeded state case source/profile identity changed"
    );
    ensure!(
        saved.binary_identities == binaries(config)?,
        "saved seeded state case binary identity changed"
    );
    ensure!(
        !saved.actions.is_empty() && saved.actions[0].action == "init",
        "saved seeded state case lacks its original initialization"
    );

    let parent = case_path.parent().context("saved seeded state case parent")?;
    let replay = tempfile::Builder::new()
        .prefix("seeded-state-v2-replay-")
        .tempdir_in(parent)?;
    let db = replay.path().join("fresh.sqlite");
    let artifacts = replay.path().join("invocations");
    fs::create_dir_all(&artifacts)?;
    let mut episode = replay_episode(&saved, db);
    let mut counters = Counters::default();
    for (index, action) in saved.actions.iter().enumerate() {
        let (response, invocation) = replay_host(
            config,
            &episode.db,
            &action.request,
            &format!("replay-{index}-{}", action.action),
            &artifacts,
        )?;
        let result = if !invocation.success() {
            episode.infrastructure_failure = true;
            Err(anyhow!(
                "seeded state infrastructure failure during {}: {:?}; {}",
                action.action,
                invocation.detail,
                String::from_utf8_lossy(&invocation.stderr)
            ))
        } else if response.is_null() {
            episode.infrastructure_failure = true;
            Err(anyhow!(
                "seeded state infrastructure failure: malformed or absent host JSON response"
            ))
        } else if response["status"].as_str().is_none() {
            episode.infrastructure_failure = true;
            Err(anyhow!(
                "seeded state infrastructure failure: host JSON response lacks status"
            ))
        } else if host_infrastructure_status(&response) {
            episode.infrastructure_failure = true;
            Err(anyhow!(
                "seeded state infrastructure failure returned by host: {response}"
            ))
        } else {
            interpret_replay_action(&mut episode, action, &response, &mut counters)
        };
        match result {
            Ok(()) => {}
            Err(error) => {
                let actual_class = replay_failure_class(&episode);
                ensure!(
                    saved.outcome == "failure",
                    "seeded state replay found a new {actual_class} at action {index}; saved trace was a passing control"
                );
                let expected_index = saved.failure["action_index"]
                    .as_u64()
                    .context("saved seeded state failure lacks action index")?;
                ensure!(
                    expected_index == index as u64,
                    "seeded state replay failed at action {index}, not saved failing action {expected_index}"
                );
                ensure!(
                    json_matches(&saved.failure["action"], &action.action)?,
                    "seeded state replay failure action label changed"
                );
                ensure!(
                    saved.failure_class.as_deref() == Some(actual_class),
                    "seeded state replay failure class changed from {:?} to {actual_class}",
                    saved.failure_class
                );
                let predicate = error.to_string();
                ensure!(
                    saved.failure["predicate"].as_str() == Some(predicate.as_str()),
                    "seeded state replay did not re-observe the saved failing predicate"
                );
                ensure!(
                    saved.failure["expected"] == action.expected,
                    "seeded state replay saved failing predicate inputs changed"
                );
                ensure!(
                    saved.expected_model == model_snapshot(&episode),
                    "seeded state replay independent shadow state differs at the saved failing action"
                );
                return Ok(json!({
                    "schema_version": 1,
                    "kind": "seeded-state-v2",
                    "executed": true,
                    "status": "same-failure-reproduced",
                    "failure_class": actual_class,
                    "same_failure_class": true,
                    "failure_action_index": index,
                    "failure_action": action.action,
                    "actions_replayed": index + 1,
                    "fresh_database": true,
                    "source_identities": saved.source_identities,
                    "binary_identities": saved.binary_identities,
                }));
            }
        }
    }
    bail!(
        "seeded state replay completed all {} original actions without the saved failure predicate; refusing to fabricate a replay result",
        saved.actions.len()
    )
}

fn replay_episode(saved: &SavedCase, db: PathBuf) -> Episode {
    let rows = saved
        .initial_seed
        .iter()
        .map(|entry| (entry.point.clone(), entry.value.clone()))
        .collect();
    Episode {
        seed: saved.seed,
        id: 0,
        db,
        initial_parent: saved.initial_parent.clone(),
        initial_seed: saved.initial_seed.clone(),
        shadow: Shadow {
            active: ShadowView {
                parent: saved.initial_parent.clone(),
                rows,
                depth: 0,
            },
            active_token: None,
            immutable: BTreeMap::new(),
            tickets: BTreeMap::new(),
            commits: BTreeMap::new(),
        },
        blocks: Vec::new(),
        actions: Vec::new(),
        source_identities: saved.source_identities.clone(),
        binary_identities: saved.binary_identities.clone(),
        infrastructure_failure: false,
    }
}

fn interpret_replay_action(
    episode: &mut Episode,
    action: &SavedAction,
    response: &Value,
    counters: &mut Counters,
) -> Result<()> {
    let operation = action.request["op"]
        .as_str()
        .context("saved seeded state action lacks operation")?;
    let expected_status = action.expected["status"]
        .as_str()
        .context("saved seeded state action lacks expected status")?;
    match operation {
        "init" => {
            ensure!(
                action.action == "init",
                "saved seeded init action label changed"
            );
            let parent: ParentId = serde_json::from_value(action.request["parent"].clone())
                .context("decoding saved seeded init parent")?;
            let seed: Vec<ReadEntry> = serde_json::from_value(action.request["utxos"].clone())
                .context("decoding saved seeded init UTXOs")?;
            ensure!(
                json_matches(&action.expected["parent"], &parent)?
                    && json_matches(&action.expected["utxos"], &seed)?,
                "saved seeded init predicate differs from its original request"
            );
            observe_initialized(episode, &parent, &seed, response)
        }
        "prepare" => {
            ensure!(
                action.action == "prepare",
                "saved seeded prepare action label changed"
            );
            let block: Block = serde_json::from_value(action.request["block"].clone())
                .context("decoding saved seeded prepare block")?;
            let package: u8 = serde_json::from_value(action.request["package"].clone())
                .context("decoding saved seeded prepare package")?;
            if expected_status == "prepared" {
                let footprint = block_footprint(&block);
                let entries = entries_for_points(&episode.shadow.active, &footprint);
                ensure!(
                    json_matches(&action.expected["input"]["block"], &block)?
                        && action.expected["input"]["package"] == package
                        && json_matches(
                            &action.expected["input"]["parent"],
                            &episode.shadow.active.parent,
                        )?
                        && json_matches(&action.expected["input"]["snapshot_entries"], &entries)?,
                    "saved seeded prepare predicate differs from independent original input"
                );
                observe_prepared(episode, &block, package, response, counters).map(|_| ())
            } else {
                require_rejection(response, expected_status, expected_error_code(action)?)
            }
        }
        "finalize" => {
            ensure!(
                action.action == "finalize",
                "saved seeded finalize action label changed"
            );
            let token: Digest = serde_json::from_value(action.request["token"].clone())
                .context("decoding saved seeded finalize token")?;
            if expected_status == "finalized" {
                let ticket = episode
                    .shadow
                    .tickets
                    .get(&token)
                    .context("saved seeded finalize token is not prepared")?;
                ensure!(
                    json_matches(&action.expected["token"], &token)?
                        && json_matches(&action.expected["input"], &ticket.input)?
                        && json_matches(&action.expected["plan"], &ticket.plan)?
                        && action.expected["first_finalization"] == ticket.transition.is_none(),
                    "saved seeded finalize predicate differs from independent ticket state"
                );
                observe_finalized(episode, token, response, counters)
            } else {
                require_rejection(response, expected_status, expected_error_code(action)?)
            }
        }
        "commit" => {
            ensure!(
                action.action == "commit",
                "saved seeded commit action label changed"
            );
            let token: Digest = serde_json::from_value(action.request["token"].clone())
                .context("decoding saved seeded commit token")?;
            let expected_success = expected_status == "committed";
            ensure!(
                json_matches(&action.expected["token"], &token)?
                    && json_matches(
                        &action.expected["active_parent"],
                        &episode.shadow.active.parent
                    )?,
                "saved seeded commit predicate differs from independent active state"
            );
            if !expected_success {
                ensure!(
                    expected_status == "stale_parent"
                        && expected_error_code(action)? == seeded_wire::KernelError::StaleParent as u32,
                    "saved seeded stale commit predicate is malformed"
                );
            }
            observe_committed(episode, token, expected_success, response)
        }
        "undo" => {
            ensure!(
                action.action == "undo",
                "saved seeded undo action label changed"
            );
            let token: Digest = serde_json::from_value(action.request["token"].clone())
                .context("decoding saved seeded undo token")?;
            let expected_success = expected_status == "undone";
            ensure!(
                json_matches(&action.expected["token"], &token)?
                    && json_matches(
                        &action.expected["active_parent"],
                        &episode.shadow.active.parent
                    )?,
                "saved seeded undo predicate differs from independent active state"
            );
            if !expected_success {
                ensure!(
                    expected_status == "stale_parent"
                        && expected_error_code(action)? == seeded_wire::KernelError::StaleParent as u32,
                    "saved seeded stale undo predicate is malformed"
                );
            }
            observe_undone(episode, token, expected_success, response)
        }
        "snapshot" => {
            ensure!(
                matches!(action.action.as_str(), "snapshot" | "reopen"),
                "saved seeded snapshot action label changed"
            );
            let view: Option<Digest> = serde_json::from_value(action.request["view"].clone())
                .context("decoding saved seeded snapshot view")?;
            let points: Vec<OutPoint> = serde_json::from_value(action.request["points"].clone())
                .context("decoding saved seeded snapshot points")?;
            let expected = expected_snapshot_view(episode, view)?;
            ensure!(
                expected_status == "snapshot"
                    && json_matches(&action.expected["view"], &view)?
                    && json_matches(&action.expected["parent"], &expected.parent)?
                    && json_matches(
                        &action.expected["entries"],
                        &entries_for_points(&expected, &points),
                    )?,
                "saved seeded snapshot predicate differs from independent state"
            );
            observe_snapshot(episode, view, &points, response, counters)
        }
        other => bail!("unknown saved seeded state operation {other}"),
    }
}

fn json_matches<T: Serialize>(actual: &Value, expected: &T) -> Result<bool> {
    Ok(actual == &serde_json::to_value(expected)?)
}

fn expected_error_code(action: &SavedAction) -> Result<u32> {
    action.expected["error_code"]
        .as_u64()
        .context("saved seeded rejection predicate lacks error code")?
        .try_into()
        .context("saved seeded rejection error code exceeds u32")
}

fn replay_failure_class(episode: &Episode) -> &'static str {
    if episode.infrastructure_failure {
        "state-infrastructure-failure"
    } else {
        "state-semantic-mismatch"
    }
}

#[allow(clippy::too_many_arguments)]
fn lifecycle_episode(
    config: &Config,
    artifacts: &Path,
    chains: &GeneratedChains<'_>,
    id: u64,
    seed: u64,
    _generator: &mut Generator,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        chains.state_a,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("lifecycle");
        let token_a = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_a.block.clone(),
            0,
            "lifecycle",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_a,
            "lifecycle",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_a,
            "duplicate_finalization",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_a,
            true,
            "lifecycle",
            budget,
            counters,
        )?;
        let token_b = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_b.block.clone(),
            0,
            "sibling_fork",
            budget,
            counters,
        )?;
        let stale_fork = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_fork.block.clone(),
            0,
            "sibling_fork",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_b,
            "lifecycle",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            stale_fork,
            "sibling_fork",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_b,
            true,
            "lifecycle",
            budget,
            counters,
        )?;
        let active_points = episode_points(&episode);
        snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            active_points,
            "snapshot",
            "lifecycle",
            budget,
            counters,
        )?;
        let committed_b = episode
            .shadow
            .commits
            .get(&token_b)
            .context("seeded shadow lost successful descendant commit")?
            .committed
            .parent
            .commitment;
        undo(
            config,
            artifacts,
            &mut episode,
            token_b,
            true,
            "lifecycle",
            budget,
            counters,
        )?;
        let historic_points = episode_points(&episode);
        snapshot(
            config,
            artifacts,
            &mut episode,
            Some(committed_b),
            historic_points,
            "snapshot",
            "immutable_view",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            stale_fork,
            false,
            "stale_duplicate",
            budget,
            counters,
        )?;
        let fresh_fork = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_fork.block.clone(),
            0,
            "sibling_fork",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            "sibling_fork",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            true,
            "sibling_fork",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_b,
            false,
            "stale_duplicate",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            true,
            "sibling_fork",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_a,
            true,
            "lifecycle",
            budget,
            counters,
        )?;
        let restored_points = episode_points(&episode);
        snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            restored_points,
            "reopen",
            "immutable_view",
            budget,
            counters,
        )?;
        Ok(())
    })();
    match result {
        Ok(()) => {
            save_passing_trace(config, artifacts, &episode)?;
            Ok(())
        }
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn smoke_action_episode(
    config: &Config,
    artifacts: &Path,
    chains: &GeneratedChains<'_>,
    id: u64,
    seed: u64,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        chains.state_a,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("smoke_action_walk");
        let token = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_a.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        Ok(())
    })();
    match result {
        Ok(()) => {
            save_passing_trace(config, artifacts, &episode)?;
            Ok(())
        }
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn action_walk_episode(
    config: &Config,
    artifacts: &Path,
    chains: &GeneratedChains<'_>,
    id: u64,
    seed: u64,
    generator: &mut Generator,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        chains.state_a,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("action_walk");
        let token_a = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_a.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_a,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_a,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let token_b = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_b.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        let stale_fork = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_fork.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_b,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            stale_fork,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_b,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let a_commitment = episode
            .shadow
            .commits
            .get(&token_a)
            .context("seeded shadow lost generated commit A")?
            .committed
            .parent
            .commitment;
        let historic_points = random_snapshot_points(&episode, generator);
        snapshot(
            config,
            artifacts,
            &mut episode,
            Some(a_commitment),
            historic_points,
            "snapshot",
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_b,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            stale_fork,
            false,
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_a,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        counters.generated_chain_sequences += 1;

        let token_a_again = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_a.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_a_again,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_a_again,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let token_b_again = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_b.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            token_b_again,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            token_b_again,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_b_again,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let fresh_fork = prepare(
            config,
            artifacts,
            &mut episode,
            chains.state_fork.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let a_again_commitment = episode
            .shadow
            .commits
            .get(&token_a_again)
            .context("seeded shadow lost generated second commit A")?
            .committed
            .parent
            .commitment;
        let fork_points = random_snapshot_points(&episode, generator);
        snapshot(
            config,
            artifacts,
            &mut episode,
            Some(a_again_commitment),
            fork_points,
            "snapshot",
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_b_again,
            false,
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            fresh_fork,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        undo(
            config,
            artifacts,
            &mut episode,
            token_a_again,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let points = random_snapshot_points(&episode, generator);
        snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points,
            "reopen",
            "action_walk",
            budget,
            counters,
        )?;
        Ok(())
    })();
    match result {
        Ok(()) => {
            save_passing_trace(config, artifacts, &episode)?;
            Ok(())
        }
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn private_activation_walk_episode(
    config: &Config,
    artifacts: &Path,
    chains: &GeneratedChains<'_>,
    id: u64,
    seed: u64,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        chains.private_before,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("generated_private_activation");
        let before = prepare(
            config,
            artifacts,
            &mut episode,
            chains.private_before.block.clone(),
            0,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            before,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            before,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        ensure!(
            episode.shadow.active.parent.height < 200,
            "seeded generated private-activation predecessor did not remain below activation"
        );
        let after = prepare(
            config,
            artifacts,
            &mut episode,
            chains.private_after.block.clone(),
            1,
            "action_walk",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            after,
            "action_walk",
            budget,
            counters,
        )?;
        commit(
            config,
            artifacts,
            &mut episode,
            after,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        ensure!(
            episode.shadow.active.parent.height >= 200,
            "seeded generated private-activation successor did not reach activation"
        );
        counters.private_activation_crossing("baseline_to_private");
        undo(
            config,
            artifacts,
            &mut episode,
            after,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        ensure!(
            episode.shadow.active.parent.height < 200,
            "seeded generated private activation undo did not return below activation"
        );
        counters.private_activation_crossing("private_to_baseline");
        undo(
            config,
            artifacts,
            &mut episode,
            before,
            true,
            "action_walk",
            budget,
            counters,
        )?;
        let mut private_generator = Generator::new(seed ^ id);
        let points = random_snapshot_points(&episode, &mut private_generator);
        snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points,
            "reopen",
            "action_walk",
            budget,
            counters,
        )?;
        Ok(())
    })();
    match result {
        Ok(()) => Ok(()),
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn rejection_episode(
    config: &Config,
    artifacts: &Path,
    fixture: &Fixture,
    id: u64,
    seed: u64,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        fixture,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("rejection_nonmutation");
        let points = episode_points(&episode);
        let before = snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points.clone(),
            "snapshot",
            "rejection_nonmutation",
            budget,
            counters,
        )?;
        let block = fixture.block.clone();
        if fixture.expected == "reject_script" {
            let token = prepare(
                config,
                artifacts,
                &mut episode,
                block.clone(),
                0,
                "rejection_nonmutation",
                budget,
                counters,
            )?;
            finalize_rejected(
                config,
                artifacts,
                &mut episode,
                token,
                seeded_wire::KernelError::PrimitiveFailed as u32,
                budget,
                counters,
            )?;
        } else {
            let (status, code) = rejection_status(fixture)?;
            episode.blocks.push(block.clone());
            let response = call_host(
                config,
                artifacts,
                &mut episode,
                "prepare",
                "rejection_nonmutation",
                json!({"op":"prepare","block":block,"package":0}),
                json!({"status":status,"error_code":code}),
                true,
                budget,
                counters,
            )?;
            require_rejection(&response, status, code)?;
        }
        let after = snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points,
            "reopen",
            "rejection_nonmutation",
            budget,
            counters,
        )?;
        ensure!(
            before == after,
            "semantic rejection changed a real SQLite active snapshot"
        );
        Ok(())
    })();
    match result {
        Ok(()) => {
            save_passing_trace(config, artifacts, &episode)?;
            Ok(())
        }
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn boundary_episode(
    config: &Config,
    artifacts: &Path,
    fixture: &Fixture,
    id: u64,
    seed: u64,
    _generator: &mut Generator,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<()> {
    let mut episode = initialize(
        config,
        artifacts,
        fixture,
        id,
        seed,
        budget,
        counters,
        source_identities,
        binary_identities,
    )?;
    let result = (|| -> Result<()> {
        counters.episode("private_activation");
        let points = episode_points(&episode);
        let before = snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points.clone(),
            "snapshot",
            "private_activation",
            budget,
            counters,
        )?;
        let block = fixture.block.clone();
        let baseline = prepare(
            config,
            artifacts,
            &mut episode,
            block.clone(),
            0,
            "baseline",
            budget,
            counters,
        )?;
        finalize(
            config,
            artifacts,
            &mut episode,
            baseline,
            "baseline",
            budget,
            counters,
        )?;
        let response = call_host(
            config,
            artifacts,
            &mut episode,
            "prepare",
            "private_activation",
            json!({"op":"prepare","block":block,"package":1}),
            json!({"status":"rejected","error_code":seeded_wire::KernelError::ImmatureCoinbase as u32}),
            true,
            budget,
            counters,
        )?;
        require_rejection(
            &response,
            "rejected",
            seeded_wire::KernelError::ImmatureCoinbase as u32,
        )?;
        let after = snapshot(
            config,
            artifacts,
            &mut episode,
            None,
            points,
            "reopen",
            "private_activation",
            budget,
            counters,
        )?;
        ensure!(
            before == after,
            "private activation boundary rejection changed active SQLite state"
        );
        Ok(())
    })();
    match result {
        Ok(()) => {
            save_passing_trace(config, artifacts, &episode)?;
            Ok(())
        }
        Err(error) if is_budget_stop(&error) => Err(error),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

#[allow(clippy::too_many_arguments)]
fn initialize(
    config: &Config,
    artifacts: &Path,
    fixture: &Fixture,
    id: u64,
    seed: u64,
    budget: &Budget,
    counters: &mut Counters,
    source_identities: &Value,
    binary_identities: &Value,
) -> Result<Episode> {
    let rows = fixture
        .seed
        .iter()
        .map(|entry| (entry.point.clone(), entry.value.clone()))
        .collect();
    let initial_parent = fixture.parent.clone();
    let mut episode = Episode {
        seed,
        id,
        db: artifacts.join(format!("episode-{id}.sqlite")),
        initial_parent: initial_parent.clone(),
        initial_seed: fixture.seed.clone(),
        shadow: Shadow {
            active: ShadowView {
                parent: initial_parent,
                rows,
                depth: 0,
            },
            active_token: None,
            immutable: BTreeMap::new(),
            tickets: BTreeMap::new(),
            commits: BTreeMap::new(),
        },
        blocks: Vec::new(),
        actions: Vec::new(),
        source_identities: source_identities.clone(),
        binary_identities: binary_identities.clone(),
        infrastructure_failure: false,
    };
    counters.fixture();
    let result = (|| -> Result<()> {
        let response = call_host(
            config,
            artifacts,
            &mut episode,
            "init",
            "setup",
            json!({"op":"init","parent":fixture.parent,"utxos":fixture.seed}),
            json!({"status":"initialized","parent":fixture.parent,"utxos":fixture.seed}),
            false,
            budget,
            counters,
        )?;
        observe_initialized(&mut episode, &fixture.parent, &fixture.seed, &response)?;
        Ok(())
    })();
    match result {
        Ok(()) => Ok(episode),
        Err(error) => Err(retain_episode_failure(config, artifacts, &episode, error)),
    }
}

fn observe_initialized(
    episode: &mut Episode,
    requested_parent: &ParentId,
    requested_seed: &[ReadEntry],
    response: &Value,
) -> Result<()> {
    ensure!(
        requested_parent == &episode.initial_parent
            && requested_seed == episode.initial_seed.as_slice(),
        "seeded replay initialization differs from its saved original seed"
    );
    require_status(response, "initialized")?;
    let parent: ParentId = serde_json::from_value(response["parent"].clone())
        .context("decoding initialized seeded parent")?;
    ensure!(
        parent.network == requested_parent.network
            && parent.block_hash == requested_parent.block_hash
            && parent.height == requested_parent.height
            && parent.generation == 0,
        "seeded initialization changed the logical parent or seed epoch"
    );
    episode.shadow.active.parent = parent.clone();
    let active = episode.shadow.active.clone();
    ensure!(
        episode
            .shadow
            .immutable
            .insert(parent.commitment, active)
            .is_none(),
        "seeded initialization reused an immutable seed view"
    );
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn prepare(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    block: Block,
    package: u8,
    family: &str,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<Digest> {
    let footprint = block_footprint(&block);
    let expected_entries = entries_for_points(&episode.shadow.active, &footprint);
    let response = call_host(
        config,
        artifacts,
        episode,
        "prepare",
        family,
        json!({"op":"prepare","block":block.clone(),"package":package}),
        json!({
            "status":"prepared",
            "input":{
                "block":block.clone(),
                "package":package,
                "parent":episode.shadow.active.parent.clone(),
                "snapshot_entries":expected_entries.clone(),
            },
        }),
        true,
        budget,
        counters,
    )?;
    observe_prepared(episode, &block, package, &response, counters)
}

fn observe_prepared(
    episode: &mut Episode,
    requested_block: &Block,
    requested_package: u8,
    response: &Value,
    counters: &mut Counters,
) -> Result<Digest> {
    require_status(response, "prepared")?;
    let token: Digest = serde_json::from_value(response["token"].clone())
        .context("decoding seeded prepared ticket token")?;
    let input: PreparationInput =
        serde_json::from_value(response["input"].clone()).context("decoding seeded prepared input")?;
    let plan: Plan =
        serde_json::from_value(response["plan"].clone()).context("decoding seeded prepared plan")?;
    ensure!(
        input.block == *requested_block && input.package == requested_package,
        "seeded prepare changed the original requested block projection or package"
    );
    ensure!(
        input.snapshot.identity == episode.shadow.active.parent,
        "seeded prepare did not bind the current independent logical parent"
    );
    let footprint = block_footprint(requested_block);
    let expected_entries = entries_for_points(&episode.shadow.active, &footprint);
    ensure!(
        input.snapshot.entries == expected_entries,
        "seeded prepare footprint differs from independent active UTXO state"
    );
    let derived = state_model::derive(&input)?;
    state_model::check(&input, &plan)?;
    counters.effect_check();
    let ticket = Ticket {
        input: input.clone(),
        plan: plan.clone(),
        derived,
        transition: None,
        state: TicketState::Prepared,
    };
    match episode.shadow.tickets.get(&token) {
        Some(existing) => ensure!(
            existing.input == ticket.input && existing.plan == ticket.plan,
            "identical seeded ticket token resolved to different prepare bytes"
        ),
        None => {
            episode.shadow.tickets.insert(token, ticket);
        }
    }
    episode.blocks.push(input.block);
    Ok(token)
}

#[allow(clippy::too_many_arguments)]
fn finalize(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    token: Digest,
    family: &str,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<()> {
    let ticket = episode
        .shadow
        .tickets
        .get(&token)
        .cloned()
        .context("finalizing untracked seeded ticket")?;
    let first_finalization = ticket.transition.is_none();
    let response = call_host(
        config,
        artifacts,
        episode,
        "finalize",
        family,
        json!({"op":"finalize","token":token}),
        json!({
            "status":"finalized",
            "token":token,
            "input":ticket.input,
            "plan":ticket.plan,
            "first_finalization":first_finalization,
        }),
        true,
        budget,
        counters,
    )?;
    observe_finalized(episode, token, &response, counters)
}

fn observe_finalized(
    episode: &mut Episode,
    token: Digest,
    response: &Value,
    counters: &mut Counters,
) -> Result<()> {
    let ticket = episode
        .shadow
        .tickets
        .get(&token)
        .cloned()
        .context("finalizing untracked seeded ticket")?;
    let first_finalization = ticket.transition.is_none();
    require_status(response, "finalized")?;
    let transition: AcceptedTransition = serde_json::from_value(response["transition"].clone())
        .context("decoding seeded finalized transition")?;
    ensure!(
        transition.plan == ticket.plan,
        "seeded finalized transition did not preserve the prepared plan"
    );
    state_model::check(&ticket.input, &transition.plan)?;
    counters.effect_check();
    helper_agreement(&response["source_observations"], &transition.plan)?;
    ensure!(
        transition.results.len() == transition.plan.jobs.len()
            && transition
                .results
                .iter()
                .zip(&transition.plan.jobs)
                .all(|(result, job)| result.job == *job),
        "seeded finalize primitive receipts do not exactly cover the prepared jobs"
    );
    if first_finalization {
        for result in &transition.results {
            counters.primitive(result.job.kind);
        }
    }
    let stored = episode
        .shadow
        .tickets
        .get_mut(&token)
        .context("seeded ticket disappeared while finalizing")?;
    match &stored.transition {
        Some(first) => ensure!(
            first == &transition,
            "duplicate seeded finalization replaced a stored transition"
        ),
        None => stored.transition = Some(transition),
    }
    if stored.state == TicketState::Prepared {
        stored.state = TicketState::Finalized;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn finalize_rejected(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    token: Digest,
    code: u32,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<()> {
    let response = call_host(
        config,
        artifacts,
        episode,
        "finalize",
        "rejection_nonmutation",
        json!({"op":"finalize","token":token}),
        json!({"status":"rejected","error_code":code}),
        true,
        budget,
        counters,
    )?;
    require_rejection(&response, "rejected", code)
}

#[allow(clippy::too_many_arguments)]
fn commit(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    token: Digest,
    expected_success: bool,
    family: &str,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<()> {
    let eligible = commit_eligible(episode, token)?;
    ensure!(
        expected_success == eligible,
        "seeded generated commit expectation does not use full ParentId CAS"
    );
    let origin_token = episode.shadow.active_token;
    let origin_depth = episode.shadow.active.depth;
    let is_fork = episode
        .shadow
        .commits
        .values()
        .any(|commit| commit.previous_token == origin_token);
    let stale_prepared = episode.shadow.tickets.get(&token).is_some_and(|ticket| {
        ticket.state == TicketState::Finalized
            && same_logical_parent(
                &ticket.input.snapshot.identity,
                &episode.shadow.active.parent,
            )
            && ticket.input.snapshot.identity.generation < episode.shadow.active.parent.generation
    });
    let response = call_host(
        config,
        artifacts,
        episode,
        "commit",
        family,
        json!({"op":"commit","token":token}),
        if expected_success {
            json!({
                "status":"committed",
                "token":token,
                "active_parent":episode.shadow.active.parent,
            })
        } else {
            json!({
                "status":"stale_parent",
                "token":token,
                "active_parent":episode.shadow.active.parent,
                "error_code":seeded_wire::KernelError::StaleParent as u32,
            })
        },
        true,
        budget,
        counters,
    )?;
    observe_committed(episode, token, expected_success, &response)?;
    if family == "action_walk" {
        if expected_success {
            counters.generated_commit(episode.shadow.active.depth);
            if is_fork {
                counters.generated_fork(origin_depth, episode.shadow.active.depth);
            }
        } else if stale_prepared {
            counters.stale_prepared_plan_rejections += 1;
        }
    }
    Ok(())
}

fn observe_committed(
    episode: &mut Episode,
    token: Digest,
    expected_success: bool,
    response: &Value,
) -> Result<()> {
    let before = episode.shadow.active.clone();
    let previous_token = episode.shadow.active_token;
    let ticket = episode
        .shadow
        .tickets
        .get(&token)
        .cloned()
        .context("committing untracked seeded ticket")?;
    ensure!(
        expected_success == commit_eligible(episode, token)?,
        "seeded commit result expectation differs from the independent full ParentId CAS"
    );
    if !expected_success {
        require_rejection(
            response,
            "stale_parent",
            seeded_wire::KernelError::StaleParent as u32,
        )?;
        ensure!(
            before == episode.shadow.active,
            "independent state changed after a stale seeded commit"
        );
        return Ok(());
    }
    require_status(response, "committed")?;
    let record: CommitRecord = serde_json::from_value(response["record"].clone())
        .context("decoding seeded committed record")?;
    let transition = ticket
        .transition
        .as_ref()
        .context("finalized seeded ticket lacks a transition")?;
    ensure!(
        record.transition == *transition,
        "seeded commit record does not preserve accepted transition"
    );
    ensure!(
        record.committed.network == before.parent.network
            && record.committed.block_hash == ticket.input.block.id
            && record.committed.height == ticket.derived.height
            && record.committed.generation
                == before
                    .parent
                    .generation
                    .checked_add(1)
                    .context("independent seeded epoch overflow")?,
        "seeded commit record does not advance the independent parent/epoch"
    );
    let mut rows = before.rows.clone();
    apply_changes(&mut rows, &ticket.derived.changes)?;
    let committed = ShadowView {
        parent: record.committed,
        rows,
        depth: before
            .depth
            .checked_add(1)
            .context("independent seeded chain depth overflow")?,
    };
    ensure!(
        episode
            .shadow
            .immutable
            .insert(committed.parent.commitment, committed.clone())
            .is_none(),
        "seeded commit reused an immutable view commitment"
    );
    ensure!(
        episode
            .shadow
            .commits
            .insert(
                token,
                CommitInfo {
                    previous: before,
                    previous_token,
                    committed: committed.clone(),
                    changes: ticket.derived.changes.clone(),
                },
            )
            .is_none(),
        "seeded commit reused an independent token"
    );
    episode.shadow.active = committed;
    episode.shadow.active_token = Some(token);
    episode
        .shadow
        .tickets
        .get_mut(&token)
        .context("seeded ticket disappeared while committing")?
        .state = TicketState::Consumed;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn undo(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    token: Digest,
    expected_success: bool,
    family: &str,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<()> {
    let eligible = undo_eligible(episode, token)?;
    ensure!(
        expected_success == eligible,
        "seeded generated undo expectation does not use active immutable view/token and epoch eligibility"
    );
    let undo_depth = episode.shadow.active.depth;
    let ancestor_epoch = episode.shadow.commits.get(&token).is_some_and(|commit| {
        commit.committed.parent.generation < episode.shadow.active.parent.generation
    });
    let response = call_host(
        config,
        artifacts,
        episode,
        "undo",
        family,
        json!({"op":"undo","token":token}),
        if expected_success {
            json!({
                "status":"undone",
                "token":token,
                "active_parent":episode.shadow.active.parent,
            })
        } else {
            json!({
                "status":"stale_parent",
                "token":token,
                "active_parent":episode.shadow.active.parent,
                "error_code":seeded_wire::KernelError::StaleParent as u32,
            })
        },
        true,
        budget,
        counters,
    )?;
    observe_undone(episode, token, expected_success, &response)?;
    if family == "action_walk" && expected_success {
        counters.generated_undo(undo_depth, ancestor_epoch);
    }
    Ok(())
}

fn observe_undone(
    episode: &mut Episode,
    token: Digest,
    expected_success: bool,
    response: &Value,
) -> Result<()> {
    let before = episode.shadow.active.clone();
    let info = episode.shadow.commits.get(&token).cloned();
    ensure!(
        expected_success == undo_eligible(episode, token)?,
        "seeded undo result expectation differs from independent active view/token and epoch eligibility"
    );
    if !expected_success {
        require_rejection(
            response,
            "stale_parent",
            seeded_wire::KernelError::StaleParent as u32,
        )?;
        ensure!(
            before == episode.shadow.active,
            "independent state changed after stale seeded undo"
        );
        return Ok(());
    }
    let info = info.context("undoing a seeded token without an independent commit")?;
    require_status(response, "undone")?;
    let restored: ParentId =
        serde_json::from_value(response["restored"].clone()).context("decoding seeded undo parent")?;
    ensure!(
        same_logical_parent(&restored, &info.previous.parent)
            && restored.generation
                == before
                    .parent
                    .generation
                    .checked_add(1)
                    .context("independent seeded undo epoch overflow")?,
        "seeded undo did not restore the active logical parent with the next epoch"
    );
    let changes: Vec<Change> =
        serde_json::from_value(response["changes"].clone()).context("decoding seeded undo changes")?;
    ensure!(
        changes == reverse_changes(&info.changes),
        "seeded undo changes differ from the independent reverse journal"
    );
    let mut active = info.previous;
    active.parent = restored;
    episode.shadow.active = active;
    episode.shadow.active_token = info.previous_token;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn snapshot(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    view: Option<Digest>,
    points: Vec<OutPoint>,
    action: &str,
    family: &str,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<Value> {
    let expected = expected_snapshot_view(episode, view)?;
    let expected_entries = entries_for_points(&expected, &points);
    let response = call_host(
        config,
        artifacts,
        episode,
        action,
        family,
        json!({"op":"snapshot","view":view,"points":points.clone()}),
        json!({
            "status":"snapshot",
            "view":view,
            "parent":expected.parent.clone(),
            "entries":expected_entries.clone(),
        }),
        true,
        budget,
        counters,
    )?;
    observe_snapshot(episode, view, &points, &response, counters)?;
    if family == "action_walk" && view.is_some() {
        counters.generated_fork_snapshot(expected.depth);
    }
    Ok(response)
}

fn expected_snapshot_view(episode: &Episode, view: Option<Digest>) -> Result<ShadowView> {
    match view {
        Some(commitment) => episode
            .shadow
            .immutable
            .get(&commitment)
            .cloned()
            .context("snapshot requested an untracked immutable view"),
        None => Ok(episode.shadow.active.clone()),
    }
}

fn observe_snapshot(
    episode: &Episode,
    view: Option<Digest>,
    points: &[OutPoint],
    response: &Value,
    counters: &mut Counters,
) -> Result<()> {
    let expected = expected_snapshot_view(episode, view)?;
    require_status(response, "snapshot")?;
    let parent: ParentId = serde_json::from_value(response["parent"].clone())
        .context("decoding seeded snapshot parent")?;
    ensure!(
        parent == expected.parent,
        "seeded snapshot parent differs from independent active/immutable view"
    );
    let entries: Vec<ReadEntry> = serde_json::from_value(response["entries"].clone())
        .context("decoding seeded snapshot entries")?;
    ensure!(
        entries == entries_for_points(&expected, points),
        "seeded snapshot entries differ from independent active/immutable state"
    );
    counters.state_observation();
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn call_host(
    config: &Config,
    artifacts: &Path,
    episode: &mut Episode,
    action: &str,
    family: &str,
    request: Value,
    expected: Value,
    generated: bool,
    budget: &Budget,
    counters: &mut Counters,
) -> Result<Value> {
    let generated_input = generated && family == "action_walk";
    if generated_input {
        budget.generated_action()?;
    }
    let input = artifacts.join(format!(
        "state-{}-{action}-{}-request.json",
        episode.id,
        super::uuid()
    ));
    let output = artifacts.join(format!(
        "state-{}-{action}-{}-response.json",
        episode.id,
        super::uuid()
    ));
    fs::write(&input, serde_json::to_vec(&request)?)?;
    let arguments = vec![
        config.root.to_string_lossy().into_owned(),
        config.candidate.to_string_lossy().into_owned(),
        episode.db.to_string_lossy().into_owned(),
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let invocation = process::supervise(
        config,
        &config.target.join("release/seeded-provider"),
        &arguments,
        Some(&output),
        super::FIXTURE_CAP,
        HOST_TIMEOUT,
    );
    let response = if invocation.success() {
        match invocation.response.as_deref() {
            Some(bytes) => match serde_json::from_slice(bytes) {
                Ok(value) => value,
                Err(_) => Value::Null,
            },
            None => Value::Null,
        }
    } else {
        Value::Null
    };
    episode.actions.push(SavedAction {
        action: action.into(),
        family: family.into(),
        request,
        expected,
        response: response.clone(),
        invocation: invocation.clone(),
    });
    if !invocation.success() {
        episode.infrastructure_failure = true;
        bail!(
            "seeded state infrastructure failure during {action}: {:?}; {}",
            invocation.detail,
            String::from_utf8_lossy(&invocation.stderr)
        );
    }
    if response.is_null() {
        episode.infrastructure_failure = true;
        bail!("seeded state infrastructure failure: malformed or absent host JSON response");
    }
    let status = match response["status"].as_str() {
        Some(status) => status,
        None => {
            episode.infrastructure_failure = true;
            bail!("seeded state infrastructure failure: host JSON response lacks status");
        }
    };
    if host_infrastructure_status(&response) {
        episode.infrastructure_failure = true;
        bail!("seeded state infrastructure failure returned by host: {response}");
    }
    if generated_input {
        counters.action(action, family, status);
    } else if generated {
        counters.control(family);
    } else {
        counters.setup += 1;
    }
    Ok(response)
}

fn replay_host(
    config: &Config,
    db: &Path,
    request: &Value,
    label: &str,
    artifacts: &Path,
) -> Result<(Value, Invocation)> {
    let input = artifacts.join(format!("{label}-request.json"));
    let output = artifacts.join(format!("{label}-response.json"));
    fs::write(&input, serde_json::to_vec(request)?)?;
    let arguments = vec![
        config.root.to_string_lossy().into_owned(),
        config.candidate.to_string_lossy().into_owned(),
        db.to_string_lossy().into_owned(),
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let invocation = process::supervise(
        config,
        &config.target.join("release/seeded-provider"),
        &arguments,
        Some(&output),
        super::FIXTURE_CAP,
        HOST_TIMEOUT,
    );
    let response = if invocation.success() {
        invocation
            .response
            .as_deref()
            .and_then(|bytes| serde_json::from_slice(bytes).ok())
            .unwrap_or(Value::Null)
    } else {
        Value::Null
    };
    Ok((response, invocation))
}

fn entries_for_points(view: &ShadowView, points: &[OutPoint]) -> Vec<ReadEntry> {
    points
        .iter()
        .map(|point| ReadEntry {
            point: point.clone(),
            value: view.rows.get(point).cloned().flatten(),
        })
        .collect()
}

fn apply_changes(rows: &mut BTreeMap<OutPoint, Option<Utxo>>, changes: &[Change]) -> Result<()> {
    for change in changes {
        let current = rows.get(&change.point).cloned().flatten();
        ensure!(
            current == change.before,
            "independent UTXO state differs before an accepted seeded journal effect"
        );
        rows.insert(change.point.clone(), change.after.clone());
    }
    Ok(())
}

fn reverse_changes(changes: &[Change]) -> Vec<Change> {
    changes
        .iter()
        .rev()
        .map(|change| Change {
            point: change.point.clone(),
            before: change.after.clone(),
            after: change.before.clone(),
        })
        .collect()
}

fn same_logical_parent(left: &ParentId, right: &ParentId) -> bool {
    left.network == right.network
        && left.block_hash == right.block_hash
        && left.height == right.height
        && left.commitment == right.commitment
}

fn commit_eligible(episode: &Episode, token: Digest) -> Result<bool> {
    let ticket = episode
        .shadow
        .tickets
        .get(&token)
        .context("committing untracked seeded ticket")?;
    Ok(ticket.state == TicketState::Finalized
        && ticket.input.snapshot.identity == episode.shadow.active.parent)
}

fn undo_eligible(episode: &Episode, token: Digest) -> Result<bool> {
    let Some(commit) = episode.shadow.commits.get(&token) else {
        return Ok(false);
    };
    Ok(episode.shadow.active_token == Some(token)
        && same_logical_parent(&episode.shadow.active.parent, &commit.committed.parent)
        && commit.committed.parent.generation <= episode.shadow.active.parent.generation)
}

fn episode_points(episode: &Episode) -> Vec<OutPoint> {
    let mut points = BTreeSet::new();
    points.extend(episode.shadow.active.rows.keys().cloned());
    for block in &episode.blocks {
        points.extend(block_footprint(block));
    }
    points.into_iter().collect()
}

fn block_footprint(block: &Block) -> Vec<OutPoint> {
    let mut points = BTreeSet::new();
    for (transaction_index, transaction) in block.transactions.iter().enumerate() {
        points.extend(
            transaction
                .inputs
                .iter()
                .filter(|input| {
                    !(transaction_index == 0
                        && input.point.hash == [0; 32]
                        && input.point.index == u32::MAX)
                })
                .map(|input| input.point.clone()),
        );
        points.extend(
            transaction
                .outputs
                .iter()
                .enumerate()
                .map(|(index, _)| OutPoint {
                    hash: transaction.id,
                    index: index as u32,
                }),
        );
    }
    points.into_iter().collect()
}

fn random_snapshot_points(episode: &Episode, generator: &mut Generator) -> Vec<OutPoint> {
    let points = episode_points(episode);
    if points.is_empty() {
        return points;
    }
    let mut selected = points
        .iter()
        .filter(|_| generator.next() & 1 == 0)
        .cloned()
        .collect::<Vec<_>>();
    if selected.is_empty() {
        selected.push(points[generator.index(points.len())].clone());
    }
    selected
}

fn rejection_status(fixture: &Fixture) -> Result<(&'static str, u32)> {
    if fixture.expected == "reject_missing_context" {
        return Ok(("missing_context", seeded_wire::KernelError::MissingContext as u32));
    }
    Ok(("rejected", super::rejection_code(&fixture.expected)?))
}

fn require_status(response: &Value, expected: &str) -> Result<()> {
    ensure!(
        response["status"] == expected,
        "expected seeded state {expected}, got {response}"
    );
    Ok(())
}

fn require_rejection(response: &Value, status: &str, code: u32) -> Result<()> {
    require_status(response, status)?;
    ensure!(
        response["error"]["code"].as_u64() == Some(u64::from(code)),
        "seeded state rejection code differs from independent expectation: {response}"
    );
    Ok(())
}

fn host_infrastructure_status(response: &Value) -> bool {
    matches!(
        response["status"].as_str(),
        Some(
            "storage_failure"
                | "worker_failure"
                | "protocol_failure"
                | "adapter_failure"
                | "backend_failure"
        )
    )
}

fn fixture<'a>(fixtures: &'a [Fixture], name: &str) -> Result<&'a Fixture> {
    fixtures
        .iter()
        .find(|fixture| fixture.name == name)
        .with_context(|| format!("seeded fixture export omitted {name}"))
}

fn is_budget_stop(error: &anyhow::Error) -> bool {
    error.to_string() == STOP_GENERATION
}

fn retain_episode_failure(
    config: &Config,
    artifacts: &Path,
    episode: &Episode,
    error: anyhow::Error,
) -> anyhow::Error {
    match save_failure_case(config, artifacts, episode, &error) {
        Ok(path) => anyhow!(
            "seeded state campaign {} failure retained at {}: {error:#}",
            if episode.infrastructure_failure {
                "infrastructure"
            } else {
                "semantic"
            },
            path.display()
        ),
        Err(save) => anyhow!(
            "seeded state campaign failed and could not retain its original sequence: {error:#}; retention error: {save:#}"
        ),
    }
}

fn save_failure_case(
    config: &Config,
    artifacts: &Path,
    episode: &Episode,
    error: &anyhow::Error,
) -> Result<PathBuf> {
    let expected_model = model_snapshot(episode);
    let action_index = episode
        .actions
        .len()
        .checked_sub(1)
        .context("seeded state failure occurred before an action was recorded")?;
    let action = episode
        .actions
        .get(action_index)
        .context("seeded state failure action disappeared")?;
    let failure = json!({
        "action_index":action_index,
        "action":action.action,
        "predicate":error.to_string(),
        "detail":format!("{error:#}"),
        "expected":action.expected,
        "request":action.request,
    });
    let material = serde_json::to_vec(&json!({
        "seed":episode.seed,
        "initial_parent":episode.initial_parent,
        "initial_seed":episode.initial_seed,
        "blocks":episode.blocks,
        "actions":episode.actions,
        "expected_model":expected_model.clone(),
        "failure":failure.clone(),
    }))?;
    let digest = hex::encode(Sha256::digest(material));
    let directory = artifacts.join("failures").join(&digest);
    fs::create_dir_all(&directory)?;
    let path = directory.join("case.json");
    let replay_path = path
        .strip_prefix(&config.root)
        .unwrap_or(&path)
        .to_string_lossy();
    let case = SavedCase {
        schema_version: 1,
        kind: "seeded-state-v2".into(),
        outcome: "failure".into(),
        seed: episode.seed,
        initial_parent: episode.initial_parent.clone(),
        initial_seed: episode.initial_seed.clone(),
        blocks: episode.blocks.clone(),
        actions: episode.actions.clone(),
        expected_model,
        observations: json!({
            "actions":episode.actions,

            "infrastructure_failure":episode.infrastructure_failure,
        }),
        failure_class: Some(replay_failure_class(episode).into()),
        failure,
        source_identities: episode.source_identities.clone(),
        binary_identities: episode.binary_identities.clone(),
        replay_command: format!("cargo xtask seeded-replay --output FRESH_DIRECTORY --case {replay_path}"),
    };
    fs::write(&path, serde_json::to_vec_pretty(&case)?)?;
    Ok(path)
}
fn save_passing_trace(config: &Config, artifacts: &Path, episode: &Episode) -> Result<()> {
    let path = artifacts.join("pass-trace.json");
    let replay_path = path
        .strip_prefix(&config.root)
        .unwrap_or(&path)
        .to_string_lossy();
    let case = SavedCase {
        schema_version: 1,
        kind: "seeded-state-v2".into(),
        outcome: "passing-control".into(),
        seed: episode.seed,
        initial_parent: episode.initial_parent.clone(),
        initial_seed: episode.initial_seed.clone(),
        blocks: episode.blocks.clone(),
        actions: episode.actions.clone(),
        expected_model: model_snapshot(episode),
        observations: json!({
            "actions":episode.actions,
            "infrastructure_failure":false,
        }),
        failure_class: None,
        failure: Value::Null,
        source_identities: episode.source_identities.clone(),
        binary_identities: episode.binary_identities.clone(),
        replay_command: format!("cargo xtask seeded-replay --output FRESH_DIRECTORY --case {replay_path}"),
    };
    fs::write(path, serde_json::to_vec_pretty(&case)?)?;
    Ok(())
}

fn model_snapshot(episode: &Episode) -> Value {
    let ticket_state = |state| match state {
        TicketState::Prepared => "prepared",
        TicketState::Finalized => "finalized",
        TicketState::Consumed => "consumed",
    };
    json!({
        "active":shadow_view_value(&episode.shadow.active),
        "active_token":episode.shadow.active_token,
        "immutable_views":episode.shadow.immutable.values().map(shadow_view_value).collect::<Vec<_>>(),
        "tickets":episode.shadow.tickets.iter().map(|(token,ticket)| json!({
            "token":token,
            "state":ticket_state(ticket.state),
            "parent":ticket.input.snapshot.identity,
            "block":ticket.input.block.id,
            "package":ticket.input.package,
            "derived":{
                "height":ticket.derived.height,
                "fees":ticket.derived.fees,
                "subsidy":ticket.derived.subsidy,
                "changes":ticket.derived.changes,
                "contexts":ticket.derived.contexts,
            },
        })).collect::<Vec<_>>(),
        "commits":episode.shadow.commits.iter().map(|(token,commit)| json!({
            "token":token,
            "previous":shadow_view_value(&commit.previous),
            "previous_token":commit.previous_token,
            "committed":shadow_view_value(&commit.committed),
            "changes":commit.changes,
        })).collect::<Vec<_>>(),
    })
}

fn shadow_view_value(view: &ShadowView) -> Value {
    let entries = view
        .rows
        .iter()
        .map(|(point, value)| ReadEntry {
            point: point.clone(),
            value: value.clone(),
        })
        .collect::<Vec<_>>();
    json!({"parent":view.parent,"depth":view.depth,"entries":entries})
}
