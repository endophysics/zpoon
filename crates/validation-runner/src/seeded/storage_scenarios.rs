use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::{Arc, Barrier},
    thread,
    time::Duration,
};

use anyhow::{anyhow, bail, ensure, Context, Result};
use serde_json::{json, Value};
use validation_core::seeded_wire::{self, Block, ParentId, ReadEntry};

use crate::{process, process::Config};

use super::{active, host, native, prepared_fixture, status, uuid, Fixture};

/// Exercises the durable seeded host using only the real host process, its SQLite
/// database, and the genuine fixture transactions exported by the host.
pub(super) fn run(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
    accepted: &Fixture,
) -> Result<Vec<Value>> {
    Ok(vec![
        commit_undo_fork_and_stale(config, artifacts, accepted)?,
        lifecycle_transport_capacity(config, artifacts, fixtures)?,
        rejection_nonmutation(config, artifacts, fixtures)?,
        competing_process_commits(config, artifacts, accepted)?,
        sqlite_abort_atomicity(config, artifacts, accepted)?,
        existing_output_refusal_nonmutation(config, artifacts, accepted)?,
        private_activation_trace(config, artifacts, fixtures)?,
    ])
}

fn commit_undo_fork_and_stale(
    config: &Config,
    artifacts: &Path,
    accepted: &Fixture,
) -> Result<Value> {
    let prepared = prepared_fixture(config, artifacts, accepted, "storage-state-a")?;
    let points = points_from_entries(&prepared.input.snapshot.entries)?;
    let base_tip = active(config, &prepared.db, artifacts)?;
    let base_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points.clone(),
        "state-base-rows",
        artifacts,
    )?;

    let pending_block = sibling_block(&accepted.block, 0x31);
    let pending_prepare = host(
        config,
        &prepared.db,
        json!({"op":"prepare","block":pending_block,"package":0}),
        "state-pending-prepare",
        artifacts,
    )?;
    status(&pending_prepare, "prepared")?;

    let committed_a = commit(
        config,
        &prepared.db,
        prepared.token.clone(),
        "state-commit-a",
        artifacts,
    )?;
    let committed_tip = active(config, &prepared.db, artifacts)?;
    let committed_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points.clone(),
        "state-committed-rows",
        artifacts,
    )?;
    ensure!(
        committed_tip != base_tip,
        "accepted commit did not publish a new active stamp"
    );
    ensure_eq_json(
        &committed_tip["parent"],
        &committed_a["record"]["committed"],
        "close/reopen snapshot lost the committed parent stamp",
    )?;

    // A ticket prepared under the old parent may still be finalized, but cannot
    // publish a state transition after the competing commit.
    let pending_finalized = host(
        config,
        &prepared.db,
        json!({"op":"finalize","token":pending_prepare["token"]}),
        "state-stale-finalize",
        artifacts,
    )?;
    status(&pending_finalized, "finalized")?;
    ensure_eq_json(
        &committed_rows,
        &snapshot(
            config,
            &prepared.db,
            Value::Null,
            points.clone(),
            "state-after-stale-finalize",
            artifacts,
        )?,
        "stale finalization mutated UTXO rows or tip",
    )?;
    let stale_commit = host(
        config,
        &prepared.db,
        json!({"op":"commit","token":pending_prepare["token"]}),
        "state-stale-commit",
        artifacts,
    )?;
    status(&stale_commit, "stale_parent")?;
    ensure_eq_json(
        &committed_rows,
        &snapshot(
            config,
            &prepared.db,
            Value::Null,
            points.clone(),
            "state-after-stale-commit",
            artifacts,
        )?,
        "stale commit mutated UTXO rows or tip",
    )?;

    let double_commit = host(
        config,
        &prepared.db,
        json!({"op":"commit","token":prepared.token.clone()}),
        "state-double-commit",
        artifacts,
    )?;
    status(&double_commit, "stale_parent")?;
    ensure_eq_json(
        &committed_rows,
        &snapshot(
            config,
            &prepared.db,
            Value::Null,
            points.clone(),
            "state-after-double-commit",
            artifacts,
        )?,
        "duplicate commit mutated UTXO rows or tip",
    )?;

    let current: ParentId = serde_json::from_value(committed_tip["parent"].clone())
        .context("decoding active parent for stale native commit")?;
    let stale_payload = seeded_wire::commit_payload(&current, &prepared.input, &prepared.transition)
        .map_err(anyhow::Error::msg)?;
    let (stale_outcome, stale_error) =
        native(config, &config.candidate, None, seeded_wire::COMMIT, stale_payload)?;
    expect_kernel_error(stale_outcome, &stale_error, 21, "native stale commit")?;

    let mut relabeled = prepared.transition.clone();
    relabeled.plan.binding.parent.generation = relabeled
        .plan
        .binding
        .parent
        .generation
        .checked_add(1)
        .context("relabel generation overflow")?;
    let relabeled_payload =
        seeded_wire::commit_payload(&base_parent(&base_tip)?, &prepared.input, &relabeled)
            .map_err(anyhow::Error::msg)?;
    let (relabel_outcome, relabel_error) = native(
        config,
        &config.candidate,
        None,
        seeded_wire::COMMIT,
        relabeled_payload,
    )?;
    expect_kernel_error(
        relabel_outcome,
        &relabel_error,
        16,
        "native relabeled transition",
    )?;

    let undone_a = undo(
        config,
        &prepared.db,
        prepared.token.clone(),
        "state-undo-a",
        artifacts,
    )?;
    let restored = active(config, &prepared.db, artifacts)?;
    ensure!(
        same_logical_parent(&restored["parent"], &base_tip["parent"]),
        "undo did not restore the prior logical parent"
    );
    ensure!(
        restored["parent"]["generation"] != base_tip["parent"]["generation"],
        "undo reused the old epoch"
    );
    ensure_eq_json(
        &base_rows["entries"],
        &snapshot(
            config,
            &prepared.db,
            Value::Null,
            points.clone(),
            "state-restored-rows",
            artifacts,
        )?["entries"],
        "undo did not restore the parent UTXO footprint",
    )?;
    let historical_a = snapshot(
        config,
        &prepared.db,
        committed_tip["parent"]["commitment"].clone(),
        points.clone(),
        "state-historical-a",
        artifacts,
    )?;
    ensure_eq_json(
        &committed_rows,
        &historical_a,
        "undo mutated the immutable committed historical view",
    )?;

    let branch_block = sibling_block(&accepted.block, 0x62);
    let branch_prepare = host(
        config,
        &prepared.db,
        json!({"op":"prepare","block":branch_block,"package":0}),
        "state-branch-prepare",
        artifacts,
    )?;
    status(&branch_prepare, "prepared")?;
    status(
        &host(
            config,
            &prepared.db,
            json!({"op":"finalize","token":branch_prepare["token"]}),
            "state-branch-finalize",
            artifacts,
        )?,
        "finalized",
    )?;
    let branch_committed = commit(
        config,
        &prepared.db,
        branch_prepare["token"].clone(),
        "state-branch-commit",
        artifacts,
    )?;
    let branch_tip = active(config, &prepared.db, artifacts)?;
    let branch_entries: Vec<ReadEntry> =
        serde_json::from_value(branch_prepare["input"]["snapshot"]["entries"].clone())
            .context("decoding branch preparation footprint")?;
    let branch_points = points_from_entries(&branch_entries)?;
    let branch_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        branch_points.clone(),
        "state-branch-rows",
        artifacts,
    )?;
    ensure!(
        branch_tip["parent"]["commitment"] != committed_tip["parent"]["commitment"],
        "sibling commit reused the prior view commitment"
    );

    let wrong_fork_undo = host(
        config,
        &prepared.db,
        json!({"op":"undo","token":prepared.token.clone()}),
        "state-wrong-fork-undo",
        artifacts,
    )?;
    status(&wrong_fork_undo, "stale_parent")?;
    ensure_eq_json(
        &branch_tip,
        &active(config, &prepared.db, artifacts)?,
        "wrong-fork undo changed active parent",
    )?;
    let undone_branch = undo(
        config,
        &prepared.db,
        branch_prepare["token"].clone(),
        "state-branch-undo",
        artifacts,
    )?;
    let historical_branch = snapshot(
        config,
        &prepared.db,
        branch_tip["parent"]["commitment"].clone(),
        branch_points,
        "state-historical-branch",
        artifacts,
    )?;
    ensure_eq_json(
        &branch_rows,
        &historical_branch,
        "rollback mutated the immutable sibling fork view",
    )?;
    let double_undo = host(
        config,
        &prepared.db,
        json!({"op":"undo","token":branch_prepare["token"]}),
        "state-double-undo",
        artifacts,
    )?;
    status(&double_undo, "stale_parent")?;
    let after_branch_undo = active(config, &prepared.db, artifacts)?;
    ensure!(
        same_logical_parent(&after_branch_undo["parent"], &base_tip["parent"])
            && after_branch_undo["parent"]["generation"] != restored["parent"]["generation"],
        "second rollback failed anti-ABA epoch advancement"
    );

    Ok(json!({
        "name":"commit-undo-immutable-forks-stale-and-anti-aba",
        "status":"passed",
        "base":base_tip,
        "commit_a":committed_a,
        "undo_a":undone_a,
        "historical_a":historical_a,
        "historical_branch":historical_branch,
        "branch_commit":branch_committed,
        "branch_undo":undone_branch,
        "stale_finalize":pending_finalized,
        "stale_commit":stale_commit,
        "double_commit":double_commit,
        "wrong_fork_undo":wrong_fork_undo,
        "double_undo":double_undo,
        "native_stale_error":kernel_observation(stale_outcome, stale_error),
        "native_relabel_error":kernel_observation(relabel_outcome, relabel_error),
    }))
}

fn lifecycle_transport_capacity(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
) -> Result<Value> {
    let overflow_fixture = fixture(fixtures, "lifecycle-undo-limit-overflow")?;
    ensure!(
        overflow_fixture
            .block
            .transactions
            .first()
            .and_then(|transaction| transaction.outputs.first())
            .map(|output| output.script.len())
            == Some(838_450),
        "overflow lifecycle fixture did not retain the review's 838450-byte script"
    );
    let overflow = prepared_fixture(config, artifacts, overflow_fixture, "lifecycle-overflow")?;
    let overflow_points = points_from_entries(&overflow.input.snapshot.entries)?;
    let overflow_before_tip = active(config, &overflow.db, artifacts)?;
    let overflow_before_rows = snapshot(
        config,
        &overflow.db,
        Value::Null,
        overflow_points.clone(),
        "lifecycle-overflow-before",
        artifacts,
    )?;
    let overflow_before_database =
        sqlite_state(config, &overflow.db, "lifecycle-overflow-before", artifacts)?;
    let overflow_commit_payload = seeded_wire::commit_payload(
        &base_parent(&overflow_before_tip)?,
        &overflow.input,
        &overflow.transition,
    )
    .map_err(anyhow::Error::msg)?;
    let overflow_commit_request = seeded_wire::request(
        &overflow.input.profile_id,
        seeded_wire::COMMIT,
        &overflow_commit_payload,
    )
    .map_err(anyhow::Error::msg)?;
    let (overflow_outcome, overflow_bytes) = native(
        config,
        &config.candidate,
        None,
        seeded_wire::COMMIT,
        overflow_commit_payload,
    )?;
    ensure!(
        overflow_outcome == 0,
        "actual native overflow-boundary commit rejected before host admission: {overflow_bytes:?}"
    );
    let overflow_record = seeded_wire::decode_commit(&overflow_bytes).map_err(anyhow::Error::msg)?;
    let overflow_limit = seeded_wire::reserve_undo_capacity(&overflow.input, &overflow_record)
        .expect_err("overflow-boundary commit reserved a nonrepresentable undo lifecycle");
    ensure!(
        seeded_wire::undo_payload(
            &overflow_record.committed,
            &overflow.input,
            &overflow_record,
        )
        .is_err(),
        "overflow-boundary undo payload was unexpectedly representable"
    );
    let overflow_refusal = host(
        config,
        &overflow.db,
        json!({"op":"commit","token":overflow.token.clone()}),
        "lifecycle-overflow-commit",
        artifacts,
    )?;
    status(&overflow_refusal, "operational_limit")?;
    let overflow_after_tip = active(config, &overflow.db, artifacts)?;
    let overflow_after_rows = snapshot(
        config,
        &overflow.db,
        Value::Null,
        overflow_points,
        "lifecycle-overflow-after",
        artifacts,
    )?;
    let overflow_after_database =
        sqlite_state(config, &overflow.db, "lifecycle-overflow-after", artifacts)?;
    ensure_eq_json(
        &overflow_before_tip,
        &overflow_after_tip,
        "operational lifecycle refusal published an active parent",
    )?;
    ensure_eq_json(
        &overflow_before_rows,
        &overflow_after_rows,
        "operational lifecycle refusal changed UTXO rows",
    )?;
    ensure_eq_json(
        &overflow_before_database,
        &overflow_after_database,
        "operational lifecycle refusal changed durable ticket or view state",
    )?;
    ensure!(
        ticket_state(&overflow_after_database, &overflow.token)? == 1,
        "operational lifecycle refusal consumed the finalized ticket"
    );
    let overflow_retry = host(
        config,
        &overflow.db,
        json!({"op":"commit","token":overflow.token.clone()}),
        "lifecycle-overflow-retry",
        artifacts,
    )?;
    status(&overflow_retry, "operational_limit")?;

    let exact_fixture = fixture(fixtures, "lifecycle-undo-limit-exact")?;
    let exact_script_bytes = exact_fixture
        .block
        .transactions
        .first()
        .and_then(|transaction| transaction.outputs.first())
        .map(|output| output.script.len())
        .context("exact lifecycle fixture has no coinbase output")?;
    ensure!(
        exact_script_bytes == 838_435,
        "tight lifecycle fixture did not retain the adjacent supported 838435-byte script"
    );
    let exact = prepared_fixture(config, artifacts, exact_fixture, "lifecycle-exact")?;
    let exact_points = points_from_entries(&exact.input.snapshot.entries)?;
    let exact_before_tip = active(config, &exact.db, artifacts)?;
    let exact_before_rows = snapshot(
        config,
        &exact.db,
        Value::Null,
        exact_points.clone(),
        "lifecycle-exact-before",
        artifacts,
    )?;
    let exact_commit_payload = seeded_wire::commit_payload(
        &base_parent(&exact_before_tip)?,
        &exact.input,
        &exact.transition,
    )
    .map_err(anyhow::Error::msg)?;
    let exact_commit_request =
        seeded_wire::request(&exact.input.profile_id, seeded_wire::COMMIT, &exact_commit_payload)
            .map_err(anyhow::Error::msg)?;
    let (exact_outcome, exact_bytes) = native(
        config,
        &config.candidate,
        None,
        seeded_wire::COMMIT,
        exact_commit_payload,
    )?;
    ensure!(
        exact_outcome == 0,
        "actual native exact-boundary commit rejected: {exact_bytes:?}"
    );
    let exact_record = seeded_wire::decode_commit(&exact_bytes).map_err(anyhow::Error::msg)?;
    seeded_wire::reserve_undo_capacity(&exact.input, &exact_record).map_err(anyhow::Error::msg)?;
    let exact_undo_payload = seeded_wire::undo_payload(&exact_record.committed, &exact.input, &exact_record)
        .map_err(anyhow::Error::msg)?;
    let exact_undo_request = seeded_wire::request(&exact.input.profile_id, seeded_wire::UNDO, &exact_undo_payload)
        .map_err(anyhow::Error::msg)?;
    let exact_committed = commit(
        config,
        &exact.db,
        exact.token.clone(),
        "lifecycle-exact-commit",
        artifacts,
    )?;
    ensure_eq_json(
        &serde_json::to_value(&exact_record)?,
        &exact_committed["record"],
        "host commit record differs from the independently typed native response",
    )?;
    let exact_reopened = active(config, &exact.db, artifacts)?;
    ensure_eq_json(
        &exact_committed["record"]["committed"],
        &exact_reopened["parent"],
        "close/reopen lost the exact-boundary durable parent",
    )?;
    let exact_undone = undo(
        config,
        &exact.db,
        exact.token.clone(),
        "lifecycle-exact-undo",
        artifacts,
    )?;
    let exact_after_tip = active(config, &exact.db, artifacts)?;
    ensure!(
        same_logical_parent(&exact_after_tip["parent"], &exact_before_tip["parent"]),
        "exact-boundary undo did not restore the prior logical parent"
    );
    ensure_eq_json(
        &exact_before_rows["entries"],
        &snapshot(
            config,
            &exact.db,
            Value::Null,
            exact_points,
            "lifecycle-exact-after-undo",
            artifacts,
        )?["entries"],
        "exact-boundary undo did not restore UTXO rows after close/reopen",
    )?;

    Ok(json!({
        "name":"actual-host-undo-transport-lifecycle-boundary",
        "status":"passed",
        "overflow":{
            "script_bytes":838450,
            "commit_request_bytes":overflow_commit_request.len(),
            "undo_admission_error":overflow_limit,
            "refusal":overflow_refusal,
            "retry":overflow_retry,
            "ticket_recovered":true,
        },
        "exact":{
            "script_bytes":exact_script_bytes,
            "commit_request_bytes":exact_commit_request.len(),
            "undo_request_bytes":exact_undo_request.len(),
            "commit":exact_committed,
            "reopened":exact_reopened,
            "undo":exact_undone,
        },
    }))
}

fn rejection_nonmutation(config: &Config, artifacts: &Path, fixtures: &[Fixture]) -> Result<Value> {
    let rejected = fixtures
        .iter()
        .filter(|fixture| fixture.expected.starts_with("reject_"))
        .collect::<Vec<_>>();
    ensure!(
        !rejected.is_empty(),
        "seeded fixture export supplied no semantic rejection cases"
    );
    for required in [
        "state-missing-utxo-context",
        "state-distinct-txids-duplicate-spend",
        "state-duplicate-input",
        "state-output-collision",
        "state-negative-fee",
        "state-coinbase-over-reward",
    ] {
        ensure!(
            rejected.iter().any(|fixture| fixture.name == required),
            "seeded fixture export omitted rejection control {required}"
        );
    }

    let mut observations = Vec::with_capacity(rejected.len());
    for fixture in rejected {
        let db = artifacts.join(format!("reject-{}-{}.sqlite", fixture.name, uuid()));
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
        let points = points_from_entries(&fixture.seed)?;
        let before = snapshot(
            config,
            &db,
            Value::Null,
            points.clone(),
            "reject-before",
            artifacts,
        )?;
        let prepared = host(
            config,
            &db,
            json!({"op":"prepare","block":fixture.block,"package":0}),
            "reject-prepare",
            artifacts,
        )?;
        let terminal = if prepared["status"] == "prepared" {
            let finalized = host(
                config,
                &db,
                json!({"op":"finalize","token":prepared["token"]}),
                "reject-finalize",
                artifacts,
            )?;
            ensure!(
                finalized["status"] != "finalized",
                "{} unexpectedly finalized",
                fixture.name
            );
            finalized
        } else {
            ensure!(
                prepared["status"] == "rejected"
                    || prepared["status"] == "missing_context"
                    || prepared["status"] == "unsupported",
                "{} failed as infrastructure rather than semantically: {prepared}",
                fixture.name
            );
            prepared
        };
        let after = snapshot(config, &db, Value::Null, points, "reject-after", artifacts)?;
        ensure_eq_json(
            &before,
            &after,
            &format!("{} changed tip or UTXO rows", fixture.name),
        )?;
        observations.push(json!({
            "fixture":fixture.name,
            "expected":fixture.expected,
            "terminal":terminal,
            "state_before_after_equal":true,
        }));
    }
    Ok(
        json!({"name":"semantic-rejection-no-utxo-or-tip-mutation","status":"passed","observations":observations}),
    )
}

fn competing_process_commits(
    config: &Config,
    artifacts: &Path,
    accepted: &Fixture,
) -> Result<Value> {
    let prepared = prepared_fixture(config, artifacts, accepted, "concurrent-a")?;
    let sibling = sibling_block(&accepted.block, 0x73);
    let sibling_prepare = host(
        config,
        &prepared.db,
        json!({"op":"prepare","block":sibling,"package":0}),
        "concurrent-b-prepare",
        artifacts,
    )?;
    status(&sibling_prepare, "prepared")?;
    status(
        &host(
            config,
            &prepared.db,
            json!({"op":"finalize","token":sibling_prepare["token"]}),
            "concurrent-b-finalize",
            artifacts,
        )?,
        "finalized",
    )?;

    let gate = Arc::new(Barrier::new(3));
    let left = concurrent_commit(
        config.clone(),
        prepared.db.clone(),
        prepared.token.clone(),
        artifacts.to_path_buf(),
        "concurrent-commit-a",
        gate.clone(),
    );
    let right = concurrent_commit(
        config.clone(),
        prepared.db.clone(),
        sibling_prepare["token"].clone(),
        artifacts.to_path_buf(),
        "concurrent-commit-b",
        gate.clone(),
    );
    gate.wait();
    let left = left
        .join()
        .map_err(|_| anyhow!("left concurrent seeded host launcher panicked"))??;
    let right = right
        .join()
        .map_err(|_| anyhow!("right concurrent seeded host launcher panicked"))??;
    let committed = [left.clone(), right.clone()]
        .into_iter()
        .filter(|value| value["status"] == "committed")
        .collect::<Vec<_>>();
    let stale = [left.clone(), right.clone()]
        .into_iter()
        .filter(|value| value["status"] == "stale_parent")
        .collect::<Vec<_>>();
    ensure!(committed.len() == 1 && stale.len() == 1, "competing commits did not produce one winner and one stale parent: left={left}, right={right}");
    let tip = active(config, &prepared.db, artifacts)?;
    ensure_eq_json(
        &tip["parent"],
        &committed[0]["record"]["committed"],
        "concurrent commit winner record differs from active SQL parent",
    )?;
    let database = sqlite_state(config, &prepared.db, "concurrent-sqlite", artifacts)?;
    let states = database["seeded_v2_tickets"]
        .as_array()
        .context("concurrent ticket state rows")?
        .iter()
        .map(|row| row["state"].clone())
        .collect::<Vec<_>>();
    ensure!(
        states.iter().any(|state| *state == 2) && states.iter().any(|state| *state == 1),
        "concurrent race did not retain one consumed and one finalized ticket: {database}"
    );
    Ok(json!({
        "name":"actual-two-process-competing-commits",
        "status":"passed",
        "left":left,
        "right":right,
        "active":tip,
        "sqlite":database,
    }))
}

fn sqlite_abort_atomicity(config: &Config, artifacts: &Path, accepted: &Fixture) -> Result<Value> {
    let prepared = prepared_fixture(config, artifacts, accepted, "sqlite-abort")?;
    let points = points_from_entries(&prepared.input.snapshot.entries)?;
    let before_tip = active(config, &prepared.db, artifacts)?;
    let before_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points.clone(),
        "abort-before-rows",
        artifacts,
    )?;
    let before_database = sqlite_state(config, &prepared.db, "abort-before-sqlite", artifacts)?;
    let ticket_before = ticket_state(&before_database, &prepared.token)?;
    ensure!(
        ticket_before == 1,
        "prepared fixture ticket was not finalized before abort trigger: {before_database}"
    );

    python_sql(
        config,
        &prepared.db,
        "CREATE TRIGGER seeded_v2_abort_view_row BEFORE INSERT ON seeded_v2_view_rows BEGIN SELECT RAISE(ABORT, 'seeded storage test abort'); END;",
        "install-abort-trigger",
        artifacts,
    )?;
    let rejected = host(
        config,
        &prepared.db,
        json!({"op":"commit","token":prepared.token.clone()}),
        "abort-commit",
        artifacts,
    )?;
    status(&rejected, "storage_failure")?;
    let after_tip = active(config, &prepared.db, artifacts)?;
    let after_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points,
        "abort-after-rows",
        artifacts,
    )?;
    let after_database = sqlite_state(config, &prepared.db, "abort-after-sqlite", artifacts)?;
    ensure_eq_json(
        &before_tip,
        &after_tip,
        "SQLite ABORT changed active parent",
    )?;
    ensure_eq_json(
        &before_rows,
        &after_rows,
        "SQLite ABORT changed UTXO footprint",
    )?;
    ensure_eq_json(
        &before_database,
        &after_database,
        "SQLite ABORT changed durable rows, journals, or ticket state",
    )?;
    ensure!(
        ticket_state(&after_database, &prepared.token)? == 1,
        "SQLite ABORT consumed a finalized ticket"
    );

    python_sql(
        config,
        &prepared.db,
        "DROP TRIGGER IF EXISTS seeded_v2_abort_view_row;",
        "remove-abort-trigger",
        artifacts,
    )?;
    let recovered = commit(
        config,
        &prepared.db,
        prepared.token.clone(),
        "abort-recovery-commit",
        artifacts,
    )?;
    let recovered_tip = active(config, &prepared.db, artifacts)?;
    ensure!(
        recovered_tip != before_tip,
        "post-ABORT finalized ticket could not commit after trigger removal"
    );
    Ok(json!({
        "name":"actual-sqlite-abort-atomicity",
        "status":"passed",
        "abort_response":rejected,
        "before":{"tip":before_tip,"rows":before_rows,"sqlite":before_database},
        "after":{"tip":after_tip,"rows":after_rows,"sqlite":after_database},
        "recovery_commit":recovered,
        "recovery_tip":recovered_tip,
    }))
}

fn existing_output_refusal_nonmutation(
    config: &Config,
    artifacts: &Path,
    accepted: &Fixture,
) -> Result<Value> {
    let prepared = prepared_fixture(config, artifacts, accepted, "existing-output")?;
    let points = points_from_entries(&prepared.input.snapshot.entries)?;
    let before_tip = active(config, &prepared.db, artifacts)?;
    let before_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points.clone(),
        "existing-output-before-rows",
        artifacts,
    )?;
    let before_database = sqlite_state(
        config,
        &prepared.db,
        "existing-output-before-sqlite",
        artifacts,
    )?;
    let request =
        tempfile::NamedTempFile::new().context("creating existing-output request file")?;
    std::fs::write(
        request.path(),
        serde_json::to_vec(&json!({"op":"commit","token":prepared.token.clone()}))?,
    )?;
    let output = artifacts.join(format!("existing-output-refusal-{}.json", uuid()));
    let sentinel = b"preexisting seeded response sentinel";
    std::fs::write(&output, sentinel)?;
    let executable = config.target.join("release/seeded-provider");
    let arguments = vec![
        config.root.to_string_lossy().into_owned(),
        config.candidate.to_string_lossy().into_owned(),
        prepared.db.to_string_lossy().into_owned(),
        request.path().to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let invocation = process::supervise(
        config,
        &executable,
        &arguments,
        Some(&output),
        16 * 1024 * 1024,
        Duration::from_secs(10),
    );
    std::fs::write(
        artifacts.join(format!("existing-output-invocation-{}.json", uuid())),
        serde_json::to_vec_pretty(&invocation)?,
    )?;
    ensure!(
        !invocation.success() && invocation.exit_code == Some(3),
        "preexisting response path did not fail before dispatch with IO exit 3: {:?}",
        invocation
    );
    ensure_eq_json(
        &Value::String(String::from_utf8_lossy(sentinel).into_owned()),
        &Value::String(
            String::from_utf8(std::fs::read(&output)?)
                .context("reading existing response sentinel")?,
        ),
        "preexisting response was overwritten",
    )?;
    let after_tip = active(config, &prepared.db, artifacts)?;
    let after_rows = snapshot(
        config,
        &prepared.db,
        Value::Null,
        points,
        "existing-output-after-rows",
        artifacts,
    )?;
    let after_database = sqlite_state(
        config,
        &prepared.db,
        "existing-output-after-sqlite",
        artifacts,
    )?;
    ensure_eq_json(
        &before_tip,
        &after_tip,
        "existing response output refusal changed active parent",
    )?;
    ensure_eq_json(
        &before_rows,
        &after_rows,
        "existing response output refusal changed UTXO footprint",
    )?;
    ensure_eq_json(
        &before_database,
        &after_database,
        "existing response output refusal changed durable ticket, journal, or view rows",
    )?;
    ensure!(
        ticket_state(&after_database, &prepared.token)? == 1,
        "existing output refusal consumed finalized ticket"
    );
    Ok(json!({
        "name":"existing-fresh-response-refusal-no-state-mutation",
        "status":"passed",
        "exit_code":invocation.exit_code,
        "before":{"tip":before_tip,"rows":before_rows,"sqlite":before_database},
        "after":{"tip":after_tip,"rows":after_rows,"sqlite":after_database},
    }))
}

fn private_activation_trace(
    config: &Config,
    artifacts: &Path,
    fixtures: &[Fixture],
) -> Result<Value> {
    let candidate_199 = fixture(fixtures, "maturity-candidate199-age100")?;
    let candidate_200 = fixture(fixtures, "maturity-coinbase-only-200")?;
    let candidate_201 = fixture(fixtures, "maturity-candidate201-age100")?;
    let (parent, seed, blocks) = activation_trace(candidate_199, candidate_200, candidate_201)?;
    let trace_points = trace_points(&seed, &blocks)?;

    let baseline_db = artifacts.join(format!("activation-baseline-{}.sqlite", uuid()));
    status(
        &host(
            config,
            &baseline_db,
            json!({"op":"init","parent":parent.clone(),"utxos":seed.clone()}),
            "activation-baseline-init",
            artifacts,
        )?,
        "initialized",
    )?;
    let baseline_tip_198 = active(config, &baseline_db, artifacts)?;
    let baseline_rows_198 = snapshot(
        config,
        &baseline_db,
        Value::Null,
        trace_points.clone(),
        "activation-baseline-rows-198",
        artifacts,
    )?;
    let baseline_199 = prepare_finalize_commit(
        config,
        &baseline_db,
        &blocks[0],
        0,
        "activation-baseline-199",
        artifacts,
    )?;
    let baseline_tip_199 = active(config, &baseline_db, artifacts)?;
    let baseline_rows_199 = snapshot(
        config,
        &baseline_db,
        Value::Null,
        trace_points.clone(),
        "activation-baseline-rows-199",
        artifacts,
    )?;
    let baseline_200 = prepare_finalize_commit(
        config,
        &baseline_db,
        &blocks[1],
        0,
        "activation-baseline-200",
        artifacts,
    )?;
    let baseline_tip_200_committed = active(config, &baseline_db, artifacts)?;
    let baseline_rows_200 = snapshot(
        config,
        &baseline_db,
        Value::Null,
        trace_points.clone(),
        "activation-baseline-rows-200",
        artifacts,
    )?;
    let baseline_201 = prepare_finalize_commit(
        config,
        &baseline_db,
        &blocks[2],
        0,
        "activation-baseline-201",
        artifacts,
    )?;
    let baseline_tip_201 = active(config, &baseline_db, artifacts)?;
    let baseline_rows_201 = snapshot(
        config,
        &baseline_db,
        Value::Null,
        trace_points.clone(),
        "activation-baseline-rows-201",
        artifacts,
    )?;

    let rollback_201 = undo(
        config,
        &baseline_db,
        baseline_201["token"].clone(),
        "activation-baseline-rollback-201",
        artifacts,
    )?;
    let baseline_tip_200 = active(config, &baseline_db, artifacts)?;
    ensure!(
        same_logical_parent(
            &baseline_tip_200["parent"],
            &baseline_200["record"]["committed"]
        ) && baseline_tip_200["parent"]["generation"].as_u64()
            > baseline_200["record"]["committed"]["generation"].as_u64(),
        "rollback from 201 did not restore the height-200 logical parent with a fresh epoch"
    );
    ensure_eq_json(
        &baseline_rows_200["entries"],
        &snapshot(
            config,
            &baseline_db,
            Value::Null,
            trace_points.clone(),
            "activation-baseline-restored-200",
            artifacts,
        )?["entries"],
        "rollback from 201 did not restore the complete height-200 UTXO footprint",
    )?;

    // The h200 commit record belongs to the currently active immutable h200
    // view even though its epoch was freshened by undoing h201. This must be a
    // real ancestor rollback, not a stale-record rejection.
    let rollback_200 = undo(
        config,
        &baseline_db,
        baseline_200["token"].clone(),
        "activation-baseline-rollback-200",
        artifacts,
    )?;
    let baseline_tip_199_after_undo = active(config, &baseline_db, artifacts)?;
    ensure!(
        same_logical_parent(
            &baseline_tip_199_after_undo["parent"],
            &baseline_199["record"]["committed"]
        ) && baseline_tip_199_after_undo["parent"]["generation"].as_u64()
            > baseline_199["record"]["committed"]["generation"].as_u64(),
        "ancestor rollback from 200 did not restore height 199 with a fresh epoch"
    );
    ensure_eq_json(
        &baseline_rows_199["entries"],
        &snapshot(
            config,
            &baseline_db,
            Value::Null,
            trace_points.clone(),
            "activation-baseline-restored-199",
            artifacts,
        )?["entries"],
        "rollback from 200 did not restore the complete height-199 UTXO footprint",
    )?;
    let rollback_199 = undo(
        config,
        &baseline_db,
        baseline_199["token"].clone(),
        "activation-baseline-rollback-199",
        artifacts,
    )?;
    let baseline_tip_198_after_undo = active(config, &baseline_db, artifacts)?;
    ensure!(
        same_logical_parent(
            &baseline_tip_198_after_undo["parent"],
            &baseline_tip_198["parent"]
        ) && baseline_tip_198_after_undo["parent"]["generation"]
            != baseline_tip_198["parent"]["generation"],
        "ancestor rollback from 199 did not restore height 198 with a fresh epoch"
    );
    ensure_eq_json(
        &baseline_rows_198["entries"],
        &snapshot(
            config,
            &baseline_db,
            Value::Null,
            trace_points.clone(),
            "activation-baseline-restored-198",
            artifacts,
        )?["entries"],
        "full 201-to-198 rollback did not restore the complete initial UTXO footprint",
    )?;
    let double_undo_199 = host(
        config,
        &baseline_db,
        json!({"op":"undo","token":baseline_199["token"]}),
        "activation-double-undo-199",
        artifacts,
    )?;
    status(&double_undo_199, "stale_parent")?;
    let wrong_view_undo_201 = host(
        config,
        &baseline_db,
        json!({"op":"undo","token":baseline_201["token"]}),
        "activation-wrong-view-undo-201",
        artifacts,
    )?;
    status(&wrong_view_undo_201, "stale_parent")?;

    let replay_199 = prepare_finalize_commit(
        config,
        &baseline_db,
        &blocks[0],
        0,
        "activation-baseline-replay-199",
        artifacts,
    )?;
    let stale_old_generation = host(
        config,
        &baseline_db,
        json!({"op":"undo","token":baseline_199["token"]}),
        "activation-old-generation-undo",
        artifacts,
    )?;
    status(&stale_old_generation, "stale_parent")?;
    let replay_undo = undo(
        config,
        &baseline_db,
        replay_199["token"].clone(),
        "activation-baseline-replay-undo",
        artifacts,
    )?;

    let private_db = artifacts.join(format!("activation-private-{}.sqlite", uuid()));
    status(
        &host(
            config,
            &private_db,
            json!({"op":"init","parent":parent,"utxos":seed}),
            "activation-private-init",
            artifacts,
        )?,
        "initialized",
    )?;
    let private_tip_198 = active(config, &private_db, artifacts)?;
    let private_rows_198 = snapshot(
        config,
        &private_db,
        Value::Null,
        trace_points.clone(),
        "activation-private-rows-198",
        artifacts,
    )?;
    let private_199 = prepare_finalize_commit(
        config,
        &private_db,
        &blocks[0],
        1,
        "activation-private-199",
        artifacts,
    )?;
    let private_rows_199 = snapshot(
        config,
        &private_db,
        Value::Null,
        trace_points.clone(),
        "activation-private-rows-199",
        artifacts,
    )?;
    let private_200 = prepare_finalize_commit(
        config,
        &private_db,
        &blocks[1],
        1,
        "activation-private-200",
        artifacts,
    )?;
    let private_before_201 = active(config, &private_db, artifacts)?;
    let private_rows_200 = snapshot(
        config,
        &private_db,
        Value::Null,
        trace_points.clone(),
        "activation-private-rows-200",
        artifacts,
    )?;
    let private_201 = host(
        config,
        &private_db,
        json!({"op":"prepare","block":blocks[2],"package":1}),
        "activation-private-201",
        artifacts,
    )?;
    status(&private_201, "rejected")?;
    ensure!(
        private_201["error"]["kind"] == "immature_coinbase",
        "private h201 age100 control rejected for the wrong reason: {private_201}"
    );
    ensure_eq_json(
        &private_before_201,
        &active(config, &private_db, artifacts)?,
        "private activation rejection changed active tip",
    )?;
    ensure_eq_json(
        &private_rows_200,
        &snapshot(
            config,
            &private_db,
            Value::Null,
            trace_points.clone(),
            "activation-private-after-201-reject",
            artifacts,
        )?,
        "private activation rejection changed UTXO rows",
    )?;
    let private_rollback_200 = undo(
        config,
        &private_db,
        private_200["token"].clone(),
        "activation-private-rollback-200",
        artifacts,
    )?;
    let private_tip_199 = active(config, &private_db, artifacts)?;
    ensure!(
        same_logical_parent(
            &private_tip_199["parent"],
            &private_199["record"]["committed"]
        ) && private_tip_199["parent"]["generation"].as_u64()
            > private_199["record"]["committed"]["generation"].as_u64(),
        "private ancestor rollback from 200 did not restore height 199 with a fresh epoch"
    );
    ensure_eq_json(
        &private_rows_199["entries"],
        &snapshot(
            config,
            &private_db,
            Value::Null,
            trace_points.clone(),
            "activation-private-restored-199",
            artifacts,
        )?["entries"],
        "private rollback from 200 did not restore height-199 UTXO rows",
    )?;
    let private_rollback_199 = undo(
        config,
        &private_db,
        private_199["token"].clone(),
        "activation-private-rollback-199",
        artifacts,
    )?;
    let private_tip_198_after_undo = active(config, &private_db, artifacts)?;
    ensure!(
        same_logical_parent(
            &private_tip_198_after_undo["parent"],
            &private_tip_198["parent"]
        ) && private_tip_198_after_undo["parent"]["generation"]
            != private_tip_198["parent"]["generation"],
        "private full rollback did not restore height 198 with a fresh epoch"
    );
    ensure_eq_json(
        &private_rows_198["entries"],
        &snapshot(
            config,
            &private_db,
            Value::Null,
            trace_points,
            "activation-private-restored-198",
            artifacts,
        )?["entries"],
        "private full rollback did not restore initial UTXO rows",
    )?;

    Ok(json!({
        "name":"real-private-maturity-199-200-201-and-full-rollback",
        "status":"passed",
        "baseline":{
            "h199":baseline_199,"h200":baseline_200,"h201":baseline_201,
            "tip201":baseline_tip_201,"rows201":baseline_rows_201,
            "rollback201":rollback_201,"rollback200":rollback_200,"rollback199":rollback_199,
            "tip200_committed":baseline_tip_200_committed,"tip199_committed":baseline_tip_199,
            "tip198_after_undo":baseline_tip_198_after_undo,
            "double_undo_199":double_undo_199,"wrong_view_undo_201":wrong_view_undo_201,
            "stale_old_generation":stale_old_generation,"replay199":replay_199,"replay_undo":replay_undo,
        },
        "private":{
            "h199":private_199,"h200":private_200,"h201":private_201,
            "rollback200":private_rollback_200,"rollback199":private_rollback_199,
            "tip199":private_tip_199,"tip198_after_undo":private_tip_198_after_undo,
        },
    }))
}

fn commit(
    config: &Config,
    db: &Path,
    token: Value,
    label: &str,
    artifacts: &Path,
) -> Result<Value> {
    let response = host(
        config,
        db,
        json!({"op":"commit","token":token}),
        label,
        artifacts,
    )?;
    status(&response, "committed")?;
    Ok(response)
}

fn undo(config: &Config, db: &Path, token: Value, label: &str, artifacts: &Path) -> Result<Value> {
    let response = host(
        config,
        db,
        json!({"op":"undo","token":token}),
        label,
        artifacts,
    )?;
    status(&response, "undone")?;
    Ok(response)
}

fn prepare_finalize_commit(
    config: &Config,
    db: &Path,
    block: &Block,
    package: u8,
    label: &str,
    artifacts: &Path,
) -> Result<Value> {
    let prepared = host(
        config,
        db,
        json!({"op":"prepare","block":block,"package":package}),
        &format!("{label}-prepare"),
        artifacts,
    )?;
    status(&prepared, "prepared")?;
    status(
        &host(
            config,
            db,
            json!({"op":"finalize","token":prepared["token"]}),
            &format!("{label}-finalize"),
            artifacts,
        )?,
        "finalized",
    )?;
    let committed = commit(
        config,
        db,
        prepared["token"].clone(),
        &format!("{label}-commit"),
        artifacts,
    )?;
    Ok(json!({"token":prepared["token"],"record":committed["record"]}))
}

fn concurrent_commit(
    config: Config,
    db: PathBuf,
    token: Value,
    artifacts: PathBuf,
    label: &'static str,
    gate: Arc<Barrier>,
) -> thread::JoinHandle<Result<Value>> {
    thread::spawn(move || {
        gate.wait();
        host(
            &config,
            &db,
            json!({"op":"commit","token":token}),
            label,
            &artifacts,
        )
    })
}

fn trace_points(seed: &[ReadEntry], blocks: &[Block; 3]) -> Result<Value> {
    let mut points = BTreeSet::new();
    points.extend(seed.iter().map(|entry| entry.point.clone()));
    for block in blocks {
        for transaction in &block.transactions {
            points.extend(
                transaction
                    .inputs
                    .iter()
                    .filter(|input| !(input.point.hash == [0; 32] && input.point.index == u32::MAX))
                    .map(|input| input.point.clone()),
            );
            for (index, _) in transaction.outputs.iter().enumerate() {
                points.insert(seeded_wire::OutPoint {
                    hash: transaction.id,
                    index: u32::try_from(index)
                        .context("activation transaction has too many outputs")?,
                });
            }
        }
    }
    Ok(serde_json::to_value(
        points.into_iter().collect::<Vec<_>>(),
    )?)
}

fn activation_trace(
    candidate_199: &Fixture,
    candidate_200: &Fixture,
    candidate_201: &Fixture,
) -> Result<(ParentId, Vec<ReadEntry>, [Block; 3])> {
    let mut parent = candidate_199.parent.clone();
    parent.height = 198;
    parent.commitment = [0; 32];
    parent.generation = 0;
    let seed = merge_seed([
        &candidate_199.seed,
        &candidate_200.seed,
        &candidate_201.seed,
    ])?;
    let block_199 = single_coinbase_block(candidate_199, parent.block_hash)?;
    let block_200 = single_coinbase_block(candidate_200, block_199.id)?;
    let block_201 = Block {
        id: candidate_201.block.id,
        parent_hash: block_200.id,
        time: candidate_201.block.time,
        transactions: candidate_201.block.transactions.clone(),
    };
    ensure!(
        block_199.transactions[0].inputs[0].coinbase_height == Some(199)
            && block_200.transactions[0].inputs[0].coinbase_height == Some(200)
            && block_201.transactions[0].inputs[0].coinbase_height == Some(201),
        "exported maturity transaction heights do not compose into a 199/200/201 trace"
    );
    Ok((parent, seed, [block_199, block_200, block_201]))
}

fn single_coinbase_block(fixture: &Fixture, parent_hash: [u8; 32]) -> Result<Block> {
    let coinbase = fixture
        .block
        .transactions
        .first()
        .cloned()
        .with_context(|| format!("{} has no genuine coinbase transaction", fixture.name))?;
    Ok(Block {
        id: fixture.block.id,
        parent_hash,
        time: fixture.block.time,
        transactions: vec![coinbase],
    })
}

fn merge_seed<'a>(sources: impl IntoIterator<Item = &'a Vec<ReadEntry>>) -> Result<Vec<ReadEntry>> {
    let mut merged = BTreeMap::new();
    for source in sources {
        for entry in source {
            match merged.get(&entry.point) {
                Some(existing) if existing == entry => {}
                Some(_) => bail!("activation trace fixtures disagree about one seed outpoint"),
                None => {
                    merged.insert(entry.point.clone(), entry.clone());
                }
            }
        }
    }
    Ok(merged.into_values().collect())
}

fn sibling_block(block: &Block, marker: u8) -> Block {
    let mut sibling = block.clone();
    // seeded binds the supplied block identity but offline owns header/hash derivation.
    // Raw transaction bytes remain the original genuine fixture bytes.
    sibling.id[31] ^= marker;
    sibling
}

fn fixture<'a>(fixtures: &'a [Fixture], name: &str) -> Result<&'a Fixture> {
    fixtures
        .iter()
        .find(|fixture| fixture.name == name)
        .with_context(|| format!("seeded fixture export omitted {name}"))
}

fn points_from_entries(entries: &[ReadEntry]) -> Result<Value> {
    Ok(serde_json::to_value(
        entries
            .iter()
            .map(|entry| entry.point.clone())
            .collect::<Vec<_>>(),
    )?)
}

fn snapshot(
    config: &Config,
    db: &Path,
    view: Value,
    points: Value,
    label: &str,
    artifacts: &Path,
) -> Result<Value> {
    let response = host(
        config,
        db,
        json!({"op":"snapshot","view":view,"points":points}),
        label,
        artifacts,
    )?;
    status(&response, "snapshot")?;
    Ok(response)
}

fn base_parent(active: &Value) -> Result<ParentId> {
    serde_json::from_value(active["parent"].clone()).context("decoding active seeded parent")
}

fn same_logical_parent(left: &Value, right: &Value) -> bool {
    left["network"] == right["network"]
        && left["block_hash"] == right["block_hash"]
        && left["height"] == right["height"]
        && left["commitment"] == right["commitment"]
}

fn ensure_eq_json(left: &Value, right: &Value, context: &str) -> Result<()> {
    ensure!(left == right, "{context}: left={left}, right={right}");
    Ok(())
}

fn expect_kernel_error(outcome: u32, payload: &[u8], code: u32, label: &str) -> Result<()> {
    ensure!(
        outcome == 1,
        "{label} did not return semantic rejection outcome: {outcome}"
    );
    let actual: [u8; 4] = payload
        .try_into()
        .map_err(|_| anyhow!("{label} rejection did not contain a four-byte KernelError code"))?;
    ensure!(
        u32::from_le_bytes(actual) == code,
        "{label} error code differs"
    );
    Ok(())
}

fn kernel_observation(outcome: u32, payload: Vec<u8>) -> Value {
    let code = payload.as_slice().try_into().ok().map(u32::from_le_bytes);
    json!({"outcome":outcome,"kernel_error":code})
}

fn python_sql(config: &Config, db: &Path, sql: &str, label: &str, artifacts: &Path) -> Result<()> {
    let script = "import sqlite3,sys\ncon=sqlite3.connect(sys.argv[1])\ncon.executescript(sys.argv[2])\ncon.commit()\n";
    let arguments = vec![
        "-c".into(),
        script.into(),
        db.to_string_lossy().into_owned(),
        sql.into(),
    ];
    let invocation = process::supervise(
        config,
        Path::new("python3"),
        &arguments,
        None,
        0,
        Duration::from_secs(10),
    );
    std::fs::write(
        artifacts.join(format!("{label}-{}.json", uuid())),
        serde_json::to_vec_pretty(&invocation)?,
    )?;
    ensure!(
        invocation.success(),
        "Python sqlite setup {label} failed: {:?}",
        invocation.detail
    );
    Ok(())
}

fn sqlite_state(config: &Config, db: &Path, label: &str, artifacts: &Path) -> Result<Value> {
    let script = r#"
import hashlib,json,sqlite3,sys
con=sqlite3.connect(sys.argv[1])

def atom(value):
    if isinstance(value, bytes):
        return {"length":len(value),"sha256":hashlib.sha256(value).hexdigest()}
    return value

def rows(query):
    cursor=con.execute(query)
    names=[item[0] for item in cursor.description]
    return [dict(zip(names,[atom(value) for value in row])) for row in cursor]

print(json.dumps({
  "seeded_v2_active":rows("SELECT singleton,view_id,generation FROM seeded_v2_active ORDER BY singleton"),
  "seeded_v2_views":rows("SELECT id,parent_id,network,block_hash,height,commitment,created_generation FROM seeded_v2_views ORDER BY id"),
  "seeded_v2_view_rows":rows("SELECT view_id,point_hash,point_index,has_value,value,script,origin_height,coinbase FROM seeded_v2_view_rows ORDER BY view_id,point_hash,point_index"),
  "seeded_v2_tickets":rows("SELECT token,input,plan,acceptance,state FROM seeded_v2_tickets ORDER BY token"),
  "seeded_v2_commits":rows("SELECT view_id,token,input,record,changes,undo FROM seeded_v2_commits ORDER BY view_id"),
},sort_keys=True,separators=(",",":")))
"#;
    let arguments = vec![
        "-c".into(),
        script.into(),
        db.to_string_lossy().into_owned(),
    ];
    let invocation = process::supervise(
        config,
        Path::new("python3"),
        &arguments,
        None,
        65_536,
        Duration::from_secs(10),
    );
    std::fs::write(
        artifacts.join(format!("{label}-{}.json", uuid())),
        serde_json::to_vec_pretty(&invocation)?,
    )?;
    ensure!(
        invocation.success(),
        "Python sqlite observation {label} failed: {:?}",
        invocation.detail
    );
    serde_json::from_slice(&invocation.stdout).context("decoding Python sqlite observation")
}

fn ticket_state(database: &Value, token: &Value) -> Result<i64> {
    let token: [u8; 32] =
        serde_json::from_value(token.clone()).context("decoding ticket digest")?;
    let digest = token
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    database["seeded_v2_tickets"]
        .as_array()
        .context("seeded ticket table is not an array")?
        .iter()
        .find(|row| {
            row["token"]["sha256"].is_string()
                && row["token"]["length"] == 32
                && row["token"]["sha256"] == sha256_hex(&token)
        })
        .and_then(|row| row["state"].as_i64())
        .with_context(|| format!("ticket state for {digest} not present"))
}

fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest as _, Sha256};
    hex::encode(Sha256::digest(bytes))
}
