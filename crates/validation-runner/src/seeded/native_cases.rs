use super::{native, prepared_fixture, Fixture, PreparedFixture};
use crate::process::{self, Config, Invocation};
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use std::{collections::BTreeMap, fs, path::Path, time::Duration};
use validation_core::{context_wire, seeded_wire};

pub(super) struct NativeEvidence {
    pub(super) cases: Vec<Value>,
    pub(super) mutants: Vec<Value>,
    pub(super) transport: Vec<Value>,
    pub(super) coverage_counts: Value,
}

fn observed_success(name: &str, operation: u32, payload: &[u8]) -> Value {
    json!({
        "name": name,
        "operation": operation,
        "status": "passed",
        "observed_outcome": 0,
        "payload_sha256": hex::encode(Sha256::digest(payload)),
    })
}

fn observed_error(
    name: &str,
    operation: u32,
    observed: (u32, Vec<u8>),
    expected: seeded_wire::KernelError,
) -> Result<Value> {
    let (outcome, payload) = observed;
    ensure!(
        outcome == expected.outcome(),
        "seeded {name} outcome {outcome} did not match {}",
        expected.outcome()
    );
    let code: [u8; 4] = payload
        .as_slice()
        .try_into()
        .context("seeded rejection did not carry exactly one KernelError code")?;
    let code = u32::from_le_bytes(code);
    ensure!(
        code == expected as u32,
        "seeded {name} error code {code} did not match {}",
        expected as u32
    );
    Ok(json!({
        "name": name,
        "operation": operation,
        "status": "passed",
        "observed_outcome": outcome,
        "observed_error_code": code,
    }))
}

fn native_success(config: &Config, operation: u32, payload: Vec<u8>) -> Result<Vec<u8>> {
    let observed = native(config, &config.candidate, None, operation, payload)?;
    ensure!(
        observed.0 == 0,
        "seeded operation {operation} unexpectedly rejected with {:?}",
        observed.1
    );
    Ok(observed.1)
}

fn native_error(
    config: &Config,
    name: &str,
    operation: u32,
    payload: Vec<u8>,
    expected: seeded_wire::KernelError,
) -> Result<Value> {
    observed_error(
        name,
        operation,
        native(config, &config.candidate, None, operation, payload)?,
        expected,
    )
}

fn canonical_entries(
    entries: &[seeded_wire::ReadEntry],
    changes: &[seeded_wire::Change],
) -> Result<Vec<seeded_wire::ReadEntry>> {
    let mut table = BTreeMap::<seeded_wire::OutPoint, seeded_wire::ReadEntry>::new();
    for entry in entries {
        ensure!(
            table.insert(entry.point.clone(), entry.clone()).is_none(),
            "independent journal model received duplicate footprint point"
        );
    }
    for change in changes {
        let entry = table
            .get_mut(&change.point)
            .context("independent journal model lacks changed footprint point")?;
        ensure!(
            entry.point == change.point,
            "independent journal model observed incompatible outpoint key"
        );
        ensure!(
            entry.value == change.before,
            "independent journal model observed mismatched journal predecessor"
        );
        entry.value = change.after.clone();
    }
    Ok(table.into_values().collect())
}

fn reversed(changes: &[seeded_wire::Change]) -> Vec<seeded_wire::Change> {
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

fn coinbase(seed: &[seeded_wire::ReadEntry]) -> Result<seeded_wire::Utxo> {
    seed.iter()
        .find_map(|entry| entry.value.as_ref().filter(|utxo| utxo.coinbase).cloned())
        .context("native seeded fixture has no seeded coinbase UTXO")
}

fn subsidy_model(height: u32) -> i64 {
    if height == 0 {
        return 0;
    }
    let halvings = (u64::from(height) + 1) / 288;
    if halvings >= 30 {
        0
    } else {
        625_000_000 / (1_i64 << halvings)
    }
}

fn subsidy_payload(height: u32) -> Vec<u8> {
    height.to_le_bytes().to_vec()
}

fn result_with_unexpected_id(result: &seeded_wire::PrimitiveResult) -> seeded_wire::PrimitiveResult {
    let mut unexpected = result.clone();
    unexpected.job.id = unexpected.job.id.saturating_add(1_000);
    unexpected
}

fn script_result_index(results: &[seeded_wire::PrimitiveResult]) -> Result<usize> {
    results
        .iter()
        .position(|result| result.job.kind == 1)
        .context("prepared genuine fixture did not produce a script primitive")
}

fn ensure_plan_shape(plan: &seeded_wire::Plan, results: &[seeded_wire::PrimitiveResult]) -> Result<()> {
    ensure!(
        !plan.jobs.is_empty(),
        "canonical seeded plan has no mandatory root job"
    );
    ensure!(
        plan.jobs[0].id == 0 && plan.jobs[0].kind == 0,
        "canonical seeded plan root job is not first/id0/kind0"
    );
    ensure!(
        plan.jobs
            .iter()
            .enumerate()
            .all(|(index, job)| job.id == index as u32),
        "canonical seeded jobs do not have stable consecutive identifiers"
    );
    ensure!(
        results.len() == plan.jobs.len()
            && results
                .iter()
                .zip(&plan.jobs)
                .all(|(result, job)| result.job == *job),
        "host primitive receipts are not an exact canonical-job bijection"
    );
    Ok(())
}

fn generated_change_boundary_input(change_count: usize) -> Result<seeded_wire::PreparationInput> {
    let created = change_count
        .checked_sub(4)
        .context("generated change count is below the fixed coinbase/spend edges")?;
    let parent = seeded_wire::ParentId {
        network: 2,
        block_hash: [0x90; 32],
        height: 199,
        commitment: [0x91; 32],
        generation: 0,
    };
    let zero = seeded_wire::Output {
        value: 0,
        script: Vec::new(),
    };
    let coinbase_id = [0x11; 32];
    let ordinary_id = [0x22; 32];
    let final_id = [0x33; 32];
    let null = seeded_wire::OutPoint {
        hash: [0; 32],
        index: u32::MAX,
    };
    let source = seeded_wire::OutPoint {
        hash: [0x44; 32],
        index: 0,
    };
    let coinbase = seeded_wire::Transaction {
        id: coinbase_id,
        raw: Vec::new(),
        version: 4,
        branch: 0xc2d6_d0b4,
        lock_time: 0,
        expiry: 200,
        sprout_count: 0,
        sapling_spend_count: 0,
        sapling_output_count: 0,
        orchard_action_count: 0,
        ironwood_action_count: 0,
        sapling_balance: 0,
        orchard_balance: 0,
        ironwood_balance: 0,
        inputs: vec![seeded_wire::TxInput {
            point: null,
            script: vec![2, 200, 0],
            sequence: u32::MAX,
            coinbase_height: Some(200),
        }],
        outputs: vec![zero.clone()],
    };
    let ordinary = seeded_wire::Transaction {
        id: ordinary_id,
        raw: Vec::new(),
        version: 4,
        branch: 0xc2d6_d0b4,
        lock_time: 0,
        expiry: 0,
        sprout_count: 0,
        sapling_spend_count: 0,
        sapling_output_count: 0,
        orchard_action_count: 0,
        ironwood_action_count: 0,
        sapling_balance: 0,
        orchard_balance: 0,
        ironwood_balance: 0,
        inputs: vec![seeded_wire::TxInput {
            point: source.clone(),
            script: Vec::new(),
            sequence: u32::MAX,
            coinbase_height: None,
        }],
        outputs: vec![zero.clone(); created],
    };
    let final_transaction = seeded_wire::Transaction {
        id: final_id,
        raw: Vec::new(),
        version: 4,
        branch: 0xc2d6_d0b4,
        lock_time: 0,
        expiry: 0,
        sprout_count: 0,
        sapling_spend_count: 0,
        sapling_output_count: 0,
        orchard_action_count: 0,
        ironwood_action_count: 0,
        sapling_balance: 0,
        orchard_balance: 0,
        ironwood_balance: 0,
        inputs: vec![seeded_wire::TxInput {
            point: seeded_wire::OutPoint {
                hash: ordinary_id,
                index: 0,
            },
            script: Vec::new(),
            sequence: u32::MAX,
            coinbase_height: None,
        }],
        outputs: vec![zero.clone()],
    };
    let mut entries = Vec::with_capacity(created + 3);
    entries.push(seeded_wire::ReadEntry {
        point: seeded_wire::OutPoint {
            hash: coinbase_id,
            index: 0,
        },
        value: None,
    });
    entries.push(seeded_wire::ReadEntry {
        point: source,
        value: Some(seeded_wire::Utxo {
            output: zero.clone(),
            height: parent.height,
            coinbase: false,
        }),
    });
    entries.extend((0..created).map(|index| seeded_wire::ReadEntry {
        point: seeded_wire::OutPoint {
            hash: ordinary_id,
            index: index as u32,
        },
        value: None,
    }));
    entries.push(seeded_wire::ReadEntry {
        point: seeded_wire::OutPoint {
            hash: final_id,
            index: 0,
        },
        value: None,
    });
    let mut input = seeded_wire::PreparationInput {
        snapshot: seeded_wire::Snapshot {
            identity: parent.clone(),
            entries,
        },
        block: seeded_wire::Block {
            id: [0x55; 32],
            parent_hash: parent.block_hash,
            time: 0,
            transactions: vec![coinbase, ordinary, final_transaction],
        },
        package: 0,
        profile_id: *seeded_wire::BASE_PROFILE_DIGEST,
        package_id: *seeded_wire::BASE_PROFILE_DIGEST,
        input_id: [0; 32],
    };
    seeded_wire::bind_input(&mut input).map_err(anyhow::Error::msg)?;
    Ok(input)
}

fn generated_change_boundaries(config: &Config) -> Result<Vec<Value>> {
    let profile: [u8; 32] =
        Sha256::digest(fs::read(config.root.join(seeded_wire::BASE_PROFILE_PATH))?).into();
    let accepted = generated_change_boundary_input(seeded_wire::MAX_ITEMS)?;
    let accepted_payload = seeded_wire::encode_preparation(&accepted).map_err(anyhow::Error::msg)?;
    let accepted_response = native_success(config, seeded_wire::PREPARE, accepted_payload)?;
    let accepted_plan = seeded_wire::decode_plan(&accepted_response).map_err(anyhow::Error::msg)?;
    ensure!(
        accepted_plan.changes.len() == seeded_wire::MAX_ITEMS,
        "actual native boundary plan emitted {} changes, expected {}",
        accepted_plan.changes.len(),
        seeded_wire::MAX_ITEMS
    );

    let rejected = generated_change_boundary_input(seeded_wire::MAX_ITEMS + 1)?;
    let rejected_payload = seeded_wire::encode_preparation(&rejected).map_err(anyhow::Error::msg)?;
    let rejected_request =
        seeded_wire::request(&profile, seeded_wire::PREPARE, &rejected_payload).map_err(anyhow::Error::msg)?;
    let (invocation, output) = raw_native(config, Some(&rejected_request), None)?;
    ensure!(
        crate::protocol_rejection::classify(&invocation, b"BZC_PROTOCOL:").is_some(),
        "oversized generated-change response did not take the deliberate protocol-limit path: {invocation:?}"
    );
    ensure!(
        output.is_none(),
        "oversized generated-change response wrote a nominal success frame"
    );
    let mut rejected = transport_observation(
        "prepare-output-list-32769-operational-refusal",
        invocation,
        output,
        2,
    )?;
    rejected["classification"] = json!("operational_limit");

    Ok(vec![
        json!({
            "name":"prepare-output-list-32768-independent-typed-decode",
            "status":"passed",
            "operation":seeded_wire::PREPARE,
            "observed_outcome":0,
            "generated_changes":accepted_plan.changes.len(),
            "typed_response_decoded":true,
            "payload_sha256":hex::encode(Sha256::digest(accepted_response)),
        }),
        rejected,
    ])
}

fn direct_kernel_cases(
    config: &Config,
    fixture: &Fixture,
    prepared: &PreparedFixture,
) -> Result<(Vec<Value>, seeded_wire::CommitRecord)> {
    let mut cases = Vec::new();
    ensure_plan_shape(&prepared.plan, &prepared.transition.results)?;

    let mut unsupported_package = prepared.input.clone();
    unsupported_package.package = 2;
    let payload = seeded_wire::encode_preparation(&unsupported_package).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-unsupported-package",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::Unsupported,
    )?);

    let mut stale_parent = prepared.input.clone();
    stale_parent.block.parent_hash[0] ^= 1;
    let payload = seeded_wire::encode_preparation(&stale_parent).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-stale-parent",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::StaleParent,
    )?);

    let mut duplicate_snapshot = prepared.input.clone();
    let duplicate_entry = duplicate_snapshot
        .snapshot
        .entries
        .first()
        .cloned()
        .context("canonical fixture has no snapshot footprint entry")?;
    duplicate_snapshot.snapshot.entries.push(duplicate_entry);
    let payload = seeded_wire::encode_preparation(&duplicate_snapshot).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-duplicate-snapshot-row",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::InvalidSnapshot,
    )?);

    let spent_point = prepared
        .input
        .block
        .transactions
        .iter()
        .skip(1)
        .flat_map(|transaction| transaction.inputs.iter())
        .next()
        .context("canonical fixture has no ordinary transparent input")?
        .point
        .clone();
    let mut missing_context = prepared.input.clone();
    let position = missing_context
        .snapshot
        .entries
        .iter()
        .position(|entry| entry.point == spent_point)
        .context("canonical footprint omits an ordinary spent outpoint")?;
    missing_context.snapshot.entries.remove(position);
    let payload = seeded_wire::encode_preparation(&missing_context).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-missing-footprint-context",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::MissingContext,
    )?);

    let mut missing_utxo = prepared.input.clone();
    let entry = missing_utxo
        .snapshot
        .entries
        .iter_mut()
        .find(|entry| entry.point == spent_point)
        .context("canonical footprint omits an ordinary spent outpoint")?;
    entry.value = None;
    let payload = seeded_wire::encode_preparation(&missing_utxo).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-explicit-absent-spend",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::MissingUtxo,
    )?);

    let mut duplicate_spend = prepared.input.clone();
    let transaction = duplicate_spend
        .block
        .transactions
        .iter_mut()
        .skip(1)
        .find(|transaction| !transaction.inputs.is_empty())
        .context("canonical fixture has no ordinary transparent input")?;
    transaction.inputs.push(transaction.inputs[0].clone());
    let payload = seeded_wire::encode_preparation(&duplicate_spend).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-duplicate-spend",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::DuplicateSpend,
    )?);

    let mut output_collision = prepared.input.clone();
    let output_point = seeded_wire::OutPoint {
        hash: output_collision
            .block
            .transactions
            .first()
            .context("canonical fixture has no coinbase transaction")?
            .id,
        index: 0,
    };
    let entry = output_collision
        .snapshot
        .entries
        .iter_mut()
        .find(|entry| entry.point == output_point)
        .context("canonical footprint omits a coinbase-created output")?;
    ensure!(
        entry.value.is_none(),
        "canonical footprint does not retain an absence witness for coinbase output zero"
    );
    entry.value = Some(coinbase(&fixture.seed)?);
    let payload = seeded_wire::encode_preparation(&output_collision).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-output-collision",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::OutputCollision,
    )?);

    let mut duplicate_transaction = prepared.input.clone();
    let coinbase_id = duplicate_transaction
        .block
        .transactions
        .first()
        .context("canonical fixture has no coinbase transaction")?
        .id;
    duplicate_transaction
        .block
        .transactions
        .get_mut(1)
        .context("canonical fixture has no ordinary transaction")?
        .id = coinbase_id;
    let payload = seeded_wire::encode_preparation(&duplicate_transaction).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-duplicate-transaction-id",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::DuplicateTransaction,
    )?);

    let mut empty_block = prepared.input.clone();
    empty_block.block.transactions.clear();
    let payload = seeded_wire::encode_preparation(&empty_block).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-empty-block-layout",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::InvalidLayout,
    )?);

    let mut invalid_timing = prepared.input.clone();
    invalid_timing
        .block
        .transactions
        .first_mut()
        .context("canonical fixture has no coinbase transaction")?
        .expiry = 0;
    let payload = seeded_wire::encode_preparation(&invalid_timing).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-invalid-coinbase-timing",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::InvalidTiming,
    )?);

    let mut amount_range = prepared.input.clone();
    amount_range
        .block
        .transactions
        .first_mut()
        .context("canonical fixture has no coinbase transaction")?
        .outputs
        .first_mut()
        .context("canonical coinbase has no output")?
        .value = -1;
    let payload = seeded_wire::encode_preparation(&amount_range).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-negative-output-amount",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::AmountRange,
    )?);

    let input_total = prepared
        .plan
        .contexts
        .first()
        .context("canonical fixture has no ordinary spend context")?
        .previous_outputs
        .iter()
        .try_fold(0_i64, |total, output| {
            total
                .checked_add(output.value)
                .context("ordinary input total overflowed i64")
        })?;
    ensure!(
        input_total < 2_100_000_000_000_000,
        "canonical first ordinary input total cannot form an in-range negative-fee control"
    );
    let mut negative_fee = prepared.input.clone();
    negative_fee
        .block
        .transactions
        .get_mut(1)
        .context("canonical fixture has no ordinary transaction")?
        .outputs
        .first_mut()
        .context("canonical ordinary transaction has no output")?
        .value = input_total + 1;
    let payload = seeded_wire::encode_preparation(&negative_fee).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-negative-fee",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::NegativeFee,
    )?);

    let reward_limit = prepared
        .plan
        .subsidy
        .checked_add(prepared.plan.fees)
        .context("canonical coinbase reward limit overflowed i64")?;
    ensure!(
        reward_limit < 2_100_000_000_000_000,
        "canonical coinbase reward limit cannot form an in-range reward control"
    );
    let mut coinbase_reward = prepared.input.clone();
    coinbase_reward
        .block
        .transactions
        .first_mut()
        .context("canonical fixture has no coinbase transaction")?
        .outputs
        .first_mut()
        .context("canonical coinbase has no output")?
        .value = reward_limit + 1;
    let payload = seeded_wire::encode_preparation(&coinbase_reward).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "prepare-coinbase-reward-over-limit",
        seeded_wire::PREPARE,
        payload,
        seeded_wire::KernelError::CoinbaseReward,
    )?);

    let commit = seeded_wire::commit_payload(
        &prepared.input.snapshot.identity,
        &prepared.input,
        &prepared.transition,
    )
    .map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::COMMIT, commit)?;
    let record = seeded_wire::decode_commit(&payload).map_err(anyhow::Error::msg)?;
    ensure!(
        record.transition == prepared.transition
            && record.committed.network == prepared.input.snapshot.identity.network
            && record.committed.block_hash == prepared.plan.binding.block_id
            && record.committed.height == prepared.plan.height
            && record.committed.commitment == prepared.transition.commitment
            && record.committed.generation == prepared.input.snapshot.identity.generation + 1,
        "native commit did not create the exact expected fresh-generation record"
    );
    cases.push(observed_success(
        "typed-commit-record",
        seeded_wire::COMMIT,
        &payload,
    ));

    let mut stale_current = prepared.input.snapshot.identity.clone();
    stale_current.generation = stale_current.generation.saturating_add(1);
    let payload = seeded_wire::commit_payload(&stale_current, &prepared.input, &prepared.transition)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "commit-stale-parent-identity",
        seeded_wire::COMMIT,
        payload,
        seeded_wire::KernelError::StaleParent,
    )?);

    let mut wrong_undo_current = record.committed.clone();
    wrong_undo_current.generation = wrong_undo_current.generation.saturating_sub(1);
    let payload = seeded_wire::undo_payload(&wrong_undo_current, &prepared.input, &record)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "undo-stale-current-identity",
        seeded_wire::UNDO,
        payload,
        seeded_wire::KernelError::UndoMismatch,
    )?);

    let undo = seeded_wire::undo_payload(&record.committed, &prepared.input, &record)
        .map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::UNDO, undo)?;
    let undone = seeded_wire::decode_undo(&payload).map_err(anyhow::Error::msg)?;
    ensure!(
        undone.changes == reversed(&prepared.plan.changes)
            && undone.restored.network == prepared.input.snapshot.identity.network
            && undone.restored.block_hash == prepared.input.snapshot.identity.block_hash
            && undone.restored.height == prepared.input.snapshot.identity.height
            && undone.restored.commitment == prepared.input.snapshot.identity.commitment
            && undone.restored.generation == record.committed.generation + 1,
        "native undo did not restore the logical parent under a fresh epoch"
    );
    cases.push(observed_success(
        "typed-undo-reverse-journal-fresh-epoch",
        seeded_wire::UNDO,
        &payload,
    ));

    let before = canonical_entries(&prepared.input.snapshot.entries, &[])?;
    let after = canonical_entries(&prepared.input.snapshot.entries, &prepared.plan.changes)?;
    let journal = seeded_wire::journal_payload(&prepared.input.snapshot.entries, &prepared.plan.changes)
        .map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::APPLY_JOURNAL, journal)?;
    let applied = seeded_wire::decode_entries(&payload).map_err(anyhow::Error::msg)?;
    ensure!(
        applied == after,
        "native journal application diverged from independent ordered model"
    );
    cases.push(observed_success(
        "journal-independent-forward-model",
        seeded_wire::APPLY_JOURNAL,
        &payload,
    ));

    let reverse =
        seeded_wire::journal_payload(&after, &prepared.plan.changes).map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::REVERSE_JOURNAL, reverse)?;
    let restored = seeded_wire::decode_entries(&payload).map_err(anyhow::Error::msg)?;
    ensure!(
        restored == before,
        "native reverse journal diverged from independent ordered model"
    );
    cases.push(observed_success(
        "journal-independent-inverse-model",
        seeded_wire::REVERSE_JOURNAL,
        &payload,
    ));

    let mut wrong_before = prepared.plan.changes.clone();
    let first = wrong_before
        .iter_mut()
        .find(|change| change.before.is_some())
        .context("canonical plan has no spend journal predecessor")?;
    first.before = None;
    let malformed = seeded_wire::journal_payload(&prepared.input.snapshot.entries, &wrong_before)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "journal-mismatched-before",
        seeded_wire::APPLY_JOURNAL,
        malformed,
        seeded_wire::KernelError::InvalidSnapshot,
    )?);

    let changed_point = prepared
        .plan
        .changes
        .first()
        .context("canonical plan has no journal change")?
        .point
        .clone();
    let mut missing_entries = prepared.input.snapshot.entries.clone();
    let position = missing_entries
        .iter()
        .position(|entry| entry.point == changed_point)
        .context("canonical footprint omits a journaled outpoint")?;
    missing_entries.remove(position);
    let malformed = seeded_wire::journal_payload(&missing_entries, &prepared.plan.changes)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "journal-missing-footprint",
        seeded_wire::APPLY_JOURNAL,
        malformed,
        seeded_wire::KernelError::MissingContext,
    )?);

    let utxo = coinbase(&fixture.seed)?;
    let mature_height = utxo.height.saturating_add(100);
    let mature = seeded_wire::coinbase_spend_payload(2, 0, mature_height, &utxo, false)
        .map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::COINBASE_SPEND, mature)?;
    ensure!(
        payload.is_empty(),
        "accepted standalone coinbase spend carried a payload"
    );
    cases.push(observed_success(
        "coinbase-maturity-baseline-boundary",
        seeded_wire::COINBASE_SPEND,
        &payload,
    ));

    let unshielded =
        seeded_wire::coinbase_spend_payload(0, 0, mature_height, &utxo, true).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "coinbase-unshielded-mainnet",
        seeded_wire::COINBASE_SPEND,
        unshielded,
        seeded_wire::KernelError::UnshieldedCoinbase,
    )?);

    let immature_height = utxo.height.saturating_add(99);
    let immature = seeded_wire::coinbase_spend_payload(2, 0, immature_height, &utxo, false)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "coinbase-immature-baseline",
        seeded_wire::COINBASE_SPEND,
        immature,
        seeded_wire::KernelError::ImmatureCoinbase,
    )?);

    let mut activation_utxo = utxo.clone();
    activation_utxo.height = 100;
    let baseline = seeded_wire::coinbase_spend_payload(2, 0, 200, &activation_utxo, false)
        .map_err(anyhow::Error::msg)?;
    let payload = native_success(config, seeded_wire::COINBASE_SPEND, baseline)?;
    ensure!(
        payload.is_empty(),
        "baseline maturity activation boundary carried a payload"
    );
    cases.push(observed_success(
        "coinbase-private-boundary-baseline",
        seeded_wire::COINBASE_SPEND,
        &payload,
    ));
    let private = seeded_wire::coinbase_spend_payload(2, 1, 200, &activation_utxo, false)
        .map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "coinbase-private-maturity-height200",
        seeded_wire::COINBASE_SPEND,
        private,
        seeded_wire::KernelError::ImmatureCoinbase,
    )?);

    for (name, height) in [
        ("subsidy-height-zero", 0u32),
        ("subsidy-first-halving", 287u32),
        ("subsidy-large-halving", 8_639u32),
        ("subsidy-max-height", 2_147_483_647u32),
    ] {
        let payload = native_success(config, seeded_wire::SUBSIDY, subsidy_payload(height))?;
        let encoded: [u8; 8] = payload
            .as_slice()
            .try_into()
            .context("subsidy result was not i64")?;
        let observed = i64::from_le_bytes(encoded);
        ensure!(
            observed == subsidy_model(height),
            "native subsidy at {height} diverged from independent regtest schedule"
        );
        cases.push(observed_success(name, seeded_wire::SUBSIDY, &payload));
    }

    cases.push(native_error(
        config,
        "unsupported-operation",
        99,
        Vec::new(),
        seeded_wire::KernelError::Unsupported,
    )?);
    cases.push(native_error(
        config,
        "subsidy-height-over-max",
        seeded_wire::SUBSIDY,
        subsidy_payload(2_147_483_648),
        seeded_wire::KernelError::InvalidContext,
    )?);

    Ok((cases, record))
}

fn plan_attacks(config: &Config, prepared: &PreparedFixture) -> Result<Vec<Value>> {
    let mut cases = Vec::new();
    let input = &prepared.input;
    let plan = &prepared.plan;
    let results = &prepared.transition.results;

    let missing = seeded_wire::finalize_payload(input, plan, &[]).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-missing-required-result",
        seeded_wire::FINALIZE,
        missing,
        seeded_wire::KernelError::MissingResult,
    )?);

    let mut duplicate = results.clone();
    duplicate.push(
        results
            .first()
            .context("canonical transition has no primitive result")?
            .clone(),
    );
    let duplicate = seeded_wire::finalize_payload(input, plan, &duplicate).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-duplicate-result",
        seeded_wire::FINALIZE,
        duplicate,
        seeded_wire::KernelError::DuplicateResult,
    )?);

    let mut unexpected = results.clone();
    unexpected.push(result_with_unexpected_id(
        results
            .first()
            .context("canonical transition has no primitive result")?,
    ));
    let unexpected = seeded_wire::finalize_payload(input, plan, &unexpected).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-unexpected-result",
        seeded_wire::FINALIZE,
        unexpected,
        seeded_wire::KernelError::UnexpectedResult,
    )?);

    let mut substituted = results.clone();
    let index = script_result_index(&substituted)?;
    substituted[index].output = vec![1];
    let substituted =
        seeded_wire::finalize_payload(input, plan, &substituted).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-failed-script-receipt",
        seeded_wire::FINALIZE,
        substituted,
        seeded_wire::KernelError::PrimitiveFailed,
    )?);

    let mut mismatched = plan.clone();
    mismatched.height = mismatched.height.saturating_add(1);
    let mismatched =
        seeded_wire::finalize_payload(input, &mismatched, results).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-plan-substitution",
        seeded_wire::FINALIZE,
        mismatched,
        seeded_wire::KernelError::PlanMismatch,
    )?);

    let mut relabeled = results.clone();
    relabeled[0].job.binding.input_id = [0x5a; 32];
    let relabeled = seeded_wire::finalize_payload(input, plan, &relabeled).map_err(anyhow::Error::msg)?;
    cases.push(native_error(
        config,
        "finalize-relabeled-receipt",
        seeded_wire::FINALIZE,
        relabeled,
        seeded_wire::KernelError::MissingResult,
    )?);

    Ok(cases)
}

fn mutant_accept<T>(
    config: &Config,
    mutant: &str,
    operation: u32,
    payload: Vec<u8>,
    expected_production: seeded_wire::KernelError,
    decode: impl FnOnce(&[u8]) -> Result<T>,
) -> Result<(T, Value)> {
    let production = observed_error(
        &format!("{mutant}-production-rejection"),
        operation,
        native(config, &config.candidate, None, operation, payload.clone())?,
        expected_production,
    )?;
    let binary = config
        .root
        .join("lean/.lake/build/bin/seeded_control");
    let (outcome, response) = native(config, &binary, Some(mutant), operation, payload)?;
    ensure!(
        outcome == 0,
        "seeded mutant {mutant} did not produce a typed acceptance: {response:?}"
    );
    let decoded = decode(&response)
        .with_context(|| format!("seeded mutant {mutant} emitted malformed typed response"))?;
    Ok((
        decoded,
        json!({
            "name": mutant,
            "killed": true,
            "status": "killed",
            "production": production,
            "mutant_outcome": outcome,
            "response_sha256": hex::encode(Sha256::digest(&response)),
        }),
    ))
}

fn mutant_kills(
    config: &Config,
    fixture: &Fixture,
    prepared: &PreparedFixture,
    record: &seeded_wire::CommitRecord,
) -> Result<Vec<Value>> {
    let mut kills = Vec::new();
    let utxo = coinbase(&fixture.seed)?;
    let immature = seeded_wire::coinbase_spend_payload(2, 0, utxo.height.saturating_add(99), &utxo, false)
        .map_err(anyhow::Error::msg)?;
    let (response, evidence) = mutant_accept(
        config,
        "ignore-maturity",
        seeded_wire::COINBASE_SPEND,
        immature,
        seeded_wire::KernelError::ImmatureCoinbase,
        |bytes| Ok(bytes.to_vec()),
    )?;
    ensure!(
        response.is_empty(),
        "ignore-maturity returned a nonempty coinbase acceptance"
    );
    kills.push(evidence);

    let mut wrong_parent = prepared.input.clone();
    wrong_parent.block.parent_hash[0] ^= 1;
    let wrong_parent_payload = seeded_wire::encode_preparation(&wrong_parent).map_err(anyhow::Error::msg)?;
    let (plan, evidence) = mutant_accept(
        config,
        "ignore-parent",
        seeded_wire::PREPARE,
        wrong_parent_payload,
        seeded_wire::KernelError::StaleParent,
        |bytes| seeded_wire::decode_plan(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        plan == prepared.plan,
        "ignore-parent did not recover the actual snapshot parent plan"
    );
    kills.push(evidence);

    let mut wrong_before = prepared.plan.changes.clone();
    wrong_before
        .iter_mut()
        .find(|change| change.before.is_some())
        .context("canonical plan has no spend journal predecessor")?
        .before = None;
    let journal = seeded_wire::journal_payload(&prepared.input.snapshot.entries, &wrong_before)
        .map_err(anyhow::Error::msg)?;
    let expected_entries =
        canonical_entries(&prepared.input.snapshot.entries, &prepared.plan.changes)?;
    let (entries, evidence) = mutant_accept(
        config,
        "ignore-journal-before",
        seeded_wire::APPLY_JOURNAL,
        journal,
        seeded_wire::KernelError::InvalidSnapshot,
        |bytes| seeded_wire::decode_entries(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        entries == expected_entries,
        "ignore-journal-before did not apply actual footprint predecessors"
    );
    kills.push(evidence);

    let mut mismatched = prepared.plan.clone();
    mismatched.height = mismatched.height.saturating_add(1);
    let binding = seeded_wire::finalize_payload(&prepared.input, &mismatched, &prepared.transition.results)
        .map_err(anyhow::Error::msg)?;
    let (transition, evidence) = mutant_accept(
        config,
        "ignore-plan-binding",
        seeded_wire::FINALIZE,
        binding,
        seeded_wire::KernelError::PlanMismatch,
        |bytes| seeded_wire::decode_transition(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        transition == prepared.transition,
        "ignore-plan-binding did not use the canonical plan with actual results"
    );
    kills.push(evidence);

    let missing =
        seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &[]).map_err(anyhow::Error::msg)?;
    let (invented, evidence) = mutant_accept(
        config,
        "invent-results",
        seeded_wire::FINALIZE,
        missing,
        seeded_wire::KernelError::MissingResult,
        |bytes| seeded_wire::decode_transition(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        invented.plan == prepared.plan
            && invented.results.len() == prepared.plan.jobs.len()
            && invented.commitment == [0; 32],
        "invent-results did not expose its synthetic root/job results"
    );
    kills.push(evidence);

    let mut duplicate = prepared.transition.results.clone();
    duplicate.push(
        duplicate
            .first()
            .context("canonical transition has no primitive result")?
            .clone(),
    );
    let duplicate = seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &duplicate)
        .map_err(anyhow::Error::msg)?;
    let (transition, evidence) = mutant_accept(
        config,
        "drop-duplicate-results",
        seeded_wire::FINALIZE,
        duplicate,
        seeded_wire::KernelError::DuplicateResult,
        |bytes| seeded_wire::decode_transition(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        transition == prepared.transition,
        "drop-duplicate-results did not preserve the first exact result"
    );
    kills.push(evidence);

    let mut unexpected = prepared.transition.results.clone();
    unexpected.push(result_with_unexpected_id(
        unexpected
            .first()
            .context("canonical transition has no primitive result")?,
    ));
    let unexpected = seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &unexpected)
        .map_err(anyhow::Error::msg)?;
    let (transition, evidence) = mutant_accept(
        config,
        "drop-unexpected-results",
        seeded_wire::FINALIZE,
        unexpected,
        seeded_wire::KernelError::UnexpectedResult,
        |bytes| seeded_wire::decode_transition(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        transition == prepared.transition,
        "drop-unexpected-results did not retain canonical receipts"
    );
    kills.push(evidence);

    let mut failed_script = prepared.transition.results.clone();
    let failed_index = script_result_index(&failed_script)?;
    failed_script[failed_index].output = vec![1];
    let failed_script = seeded_wire::finalize_payload(&prepared.input, &prepared.plan, &failed_script)
        .map_err(anyhow::Error::msg)?;
    let (transition, evidence) = mutant_accept(
        config,
        "ignore-script-failure",
        seeded_wire::FINALIZE,
        failed_script,
        seeded_wire::KernelError::PrimitiveFailed,
        |bytes| seeded_wire::decode_transition(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        transition == prepared.transition,
        "ignore-script-failure did not convert only failed script receipt"
    );
    kills.push(evidence);

    let mut stale = prepared.input.snapshot.identity.clone();
    stale.generation = stale.generation.saturating_add(1);
    let stale_commit = seeded_wire::commit_payload(&stale, &prepared.input, &prepared.transition)
        .map_err(anyhow::Error::msg)?;
    let (committed, evidence) = mutant_accept(
        config,
        "accept-stale-commit",
        seeded_wire::COMMIT,
        stale_commit,
        seeded_wire::KernelError::StaleParent,
        |bytes| seeded_wire::decode_commit(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        committed == *record,
        "accept-stale-commit did not use the original binding parent"
    );
    kills.push(evidence);

    let mut wrong_current = record.committed.clone();
    wrong_current.generation = wrong_current.generation.saturating_sub(1);
    let stale_undo =
        seeded_wire::undo_payload(&wrong_current, &prepared.input, record).map_err(anyhow::Error::msg)?;
    let (undo, evidence) = mutant_accept(
        config,
        "accept-stale-undo",
        seeded_wire::UNDO,
        stale_undo,
        seeded_wire::KernelError::UndoMismatch,
        |bytes| seeded_wire::decode_undo(bytes).map_err(anyhow::Error::msg),
    )?;
    ensure!(
        undo.changes == reversed(&prepared.plan.changes)
            && undo.restored.generation == record.committed.generation + 1,
        "accept-stale-undo did not use record.committed as the current parent"
    );
    kills.push(evidence);

    ensure!(
        kills.len() == 10,
        "seeded mutant suite did not produce ten distinct semantic kills"
    );
    Ok(kills)
}

fn raw_native(
    config: &Config,
    request: Option<&[u8]>,
    existing_output: Option<&[u8]>,
) -> Result<(Invocation, Option<Vec<u8>>)> {
    let directory = tempfile::tempdir()?;
    let input = directory.path().join("request.bin");
    let output = directory.path().join("response.bin");
    if let Some(bytes) = request {
        fs::write(&input, bytes)?;
    }
    if let Some(bytes) = existing_output {
        fs::write(&output, bytes)?;
    }
    let arguments = vec![
        input.to_string_lossy().into_owned(),
        output.to_string_lossy().into_owned(),
    ];
    let invocation = process::supervise(
        config,
        &config.candidate,
        &arguments,
        Some(&output),
        seeded_wire::MAX_BYTES,
        Duration::from_secs(10),
    );
    let output = fs::read(&output).ok();
    Ok((invocation, output))
}

fn transport_observation(
    name: &str,
    invocation: Invocation,
    output: Option<Vec<u8>>,
    expected_exit: i32,
) -> Result<Value> {
    ensure!(
        invocation.exit_code == Some(expected_exit),
        "seeded transport {name} exited {:?}, expected {expected_exit}: {:?}",
        invocation.exit_code,
        invocation.detail
    );
    Ok(json!({
        "name": name,
        "status": "passed",
        "observed_exit": invocation.exit_code,
        "expected_exit": expected_exit,
        "output_present": output.is_some(),
    }))
}

fn transport_controls(config: &Config) -> Result<Vec<Value>> {
    let profile: [u8; 32] =
        Sha256::digest(fs::read(config.root.join(seeded_wire::BASE_PROFILE_PATH))?).into();
    let valid =
        seeded_wire::request(&profile, seeded_wire::SUBSIDY, &subsidy_payload(1)).map_err(anyhow::Error::msg)?;
    let mut cases = Vec::new();
    let mut malformed = Vec::new();
    let mut bad_magic = valid.clone();
    bad_magic[..4].copy_from_slice(b"NOPE");
    malformed.push(("bad-magic", bad_magic));
    let mut bad_version = valid.clone();
    bad_version[4..8].copy_from_slice(&2u32.to_le_bytes());
    malformed.push(("bad-version", bad_version));
    malformed.push(("truncated", valid[..20].to_vec()));
    let mut trailing = valid.clone();
    trailing.push(0);
    malformed.push(("trailing", trailing));
    let payload = subsidy_payload(1);
    let records = [
        context_wire::Record {
            id: 1,
            tag: seeded_wire::SUBSIDY,
            payload: &payload,
        },
        context_wire::Record {
            id: 2,
            tag: seeded_wire::SUBSIDY,
            payload: &payload,
        },
    ];
    let mut duplicate = seeded_wire::packet(&profile, &records).map_err(anyhow::Error::msg)?;
    let second_id = context_wire::HEADER_BYTES + 12 + payload.len();
    duplicate[second_id..second_id + 4].copy_from_slice(&1u32.to_le_bytes());
    malformed.push(("duplicate-id", duplicate));
    let mut zero_count = valid.clone();
    zero_count[40..44].copy_from_slice(&0u32.to_le_bytes());
    malformed.push(("zero-count", zero_count));
    malformed.push((
        "truncated-operation-payload",
        seeded_wire::request(&profile, seeded_wire::COINBASE_SPEND, &[]).map_err(anyhow::Error::msg)?,
    ));
    for (name, request) in malformed {
        let (invocation, output) = raw_native(config, Some(&request), None)?;
        ensure!(
            output.is_none(),
            "malformed seeded transport {name} created an output"
        );
        cases.push(transport_observation(name, invocation, output, 2)?);
    }

    let sentinel = b"must-remain-fresh";
    let (invocation, output) = raw_native(config, Some(&valid), Some(sentinel))?;
    ensure!(
        output.as_deref() == Some(sentinel.as_slice()),
        "seeded worker overwrote an existing output path"
    );
    cases.push(transport_observation(
        "fresh-output-refusal",
        invocation,
        output,
        3,
    )?);

    let (invocation, output) = raw_native(config, None, None)?;
    ensure!(
        output.is_none(),
        "seeded missing-input IO control created an output"
    );
    cases.push(transport_observation(
        "missing-input-io",
        invocation,
        output,
        3,
    )?);
    Ok(cases)
}

pub(super) fn run(config: &Config, artifacts: &Path, fixture: &Fixture) -> Result<NativeEvidence> {
    let prepared = prepared_fixture(config, artifacts, fixture, "native-typed")?;
    let (mut cases, record) = direct_kernel_cases(config, fixture, &prepared)?;
    let direct_kernel_count = cases.len();
    let boundaries = generated_change_boundaries(config)?;
    let generated_change_boundary_cases = boundaries.len();
    cases.extend(boundaries);
    let attacks = plan_attacks(config, &prepared)?;
    let plan_job_attacks = attacks.len();
    cases.extend(attacks);
    let mutants = mutant_kills(config, fixture, &prepared, &record)?;
    let transport = transport_controls(config)?;
    let coverage_counts = json!({
        "executed": true,
        "status": "passed",
        "direct_kernel_cases": direct_kernel_count,
        "generated_change_boundary_cases": generated_change_boundary_cases,
        "plan_job_attacks": plan_job_attacks,
        "direct_typed_cases": cases.len(),
        "mutant_kills": mutants.len(),
        "transport_controls": transport.len(),
        "journal_changes": prepared.plan.changes.len(),
        "canonical_jobs": prepared.plan.jobs.len(),
    });
    Ok(NativeEvidence {
        cases,
        mutants,
        transport,
        coverage_counts,
    })
}
