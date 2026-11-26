//! Independent finite-map transition model for the seeded transparent runtime check.
//! It derives effects from original projected transactions, never from Lean's journal.
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use validation_core::seeded_wire::{Change, OutPoint, Output, Plan, PreparationInput, SpendContext, Utxo};

const MAX_MONEY: i64 = 2_100_000_000_000_000;

fn amount(value: i64) -> Result<i64> {
    ensure!(
        (0..=MAX_MONEY).contains(&value),
        "reference amount outside Zcash range"
    );
    Ok(value)
}
fn add(left: i64, right: i64) -> Result<i64> {
    amount(
        left.checked_add(right)
            .context("reference amount overflow")?,
    )
}
fn total(outputs: &[Output]) -> Result<i64> {
    outputs
        .iter()
        .try_fold(0, |sum, output| add(sum, amount(output.value)?))
}
fn is_null(point: &OutPoint) -> bool {
    point.hash == [0; 32] && point.index == u32::MAX
}

/// Effects independently derived from the original transaction projection.
///
/// The state-machine campaign uses these values to advance its shadow view. They
/// are deliberately computed before, and independently of, any native plan.
#[derive(Clone, Debug)]
pub(super) struct DerivedState {
    pub(super) height: u32,
    pub(super) fees: i64,
    pub(super) subsidy: i64,
    pub(super) changes: Vec<Change>,
    pub(super) contexts: Vec<SpendContext>,
}

pub(super) fn derive(input: &PreparationInput) -> Result<DerivedState> {
    let parent = &input.snapshot.identity;
    ensure!(
        parent.network == 2 && input.package <= 1 && input.block.parent_hash == parent.block_hash,
        "reference parent/package mismatch"
    );
    let height = parent
        .height
        .checked_add(1)
        .context("reference height overflow")?;
    ensure!(
        height <= 2_147_483_647 && !input.block.transactions.is_empty(),
        "reference candidate outside height/layout domain"
    );
    let mut table = BTreeMap::new();
    for entry in &input.snapshot.entries {
        if let Some(utxo) = &entry.value {
            amount(utxo.output.value)?;
            ensure!(
                utxo.height > 0 && utxo.height <= parent.height,
                "reference source has invalid creation height"
            );
        }
        ensure!(
            table
                .insert(entry.point.clone(), entry.value.clone())
                .is_none(),
            "duplicate reference footprint key"
        );
    }
    let mut seen_transactions = BTreeSet::new();
    let mut spent = BTreeSet::new();
    let mut changes = Vec::new();
    let mut contexts = Vec::new();
    let mut fees = 0;
    let mut coinbase_total = 0;
    for (tx_index, transaction) in input.block.transactions.iter().enumerate() {
        ensure!(
            seen_transactions.insert(transaction.id),
            "reference duplicate transaction id"
        );
        ensure!(
            !transaction.inputs.is_empty() && !transaction.outputs.is_empty(),
            "reference empty transparent transaction"
        );
        ensure!(
            transaction.sprout_count == 0
                && transaction.sapling_spend_count == 0
                && transaction.sapling_output_count == 0
                && transaction.orchard_action_count == 0
                && transaction.ironwood_action_count == 0
                && transaction.sapling_balance == 0
                && transaction.orchard_balance == 0
                && transaction.ironwood_balance == 0,
            "reference unsupported shielded projection"
        );
        ensure!(
            transaction.version == 4
                || transaction.version == 5 && transaction.branch == 0xc2d6_d0b4,
            "reference unsupported version/branch"
        );
        let final_time = transaction.lock_time == 0
            || transaction
                .inputs
                .iter()
                .all(|input| input.sequence == u32::MAX)
            || if transaction.lock_time < 500_000_000 {
                transaction.lock_time < height
            } else {
                transaction.lock_time < input.block.time
            };
        ensure!(final_time, "reference nonfinal locktime");
        let output_total = total(&transaction.outputs)?;
        if tx_index == 0 {
            ensure!(
                transaction.inputs.len() == 1
                    && is_null(&transaction.inputs[0].point)
                    && transaction.inputs[0].coinbase_height == Some(height)
                    && transaction.expiry == height,
                "reference coinbase layout/expiry mismatch"
            );
            coinbase_total = output_total;
        } else {
            ensure!(
                transaction.expiry == 0
                    || transaction.expiry >= height && transaction.expiry <= 499_999_999,
                "reference expired transaction"
            );
            let mut previous_outputs = Vec::with_capacity(transaction.inputs.len());
            let mut input_total = 0;
            for source in &transaction.inputs {
                ensure!(
                    !is_null(&source.point) && source.coinbase_height.is_none(),
                    "reference ordinary input is coinbase"
                );
                ensure!(spent.insert(source.point.clone()), "reference double spend");
                let row = table
                    .get_mut(&source.point)
                    .context("reference missing input footprint")?;
                let utxo = row
                    .take()
                    .context("reference missing/future/already-spent UTXO")?;
                if utxo.coinbase {
                    let maturity = if input.package == 1 && height >= 200 {
                        101
                    } else {
                        100
                    };
                    ensure!(
                        height
                            .checked_sub(utxo.height)
                            .is_some_and(|age| age >= maturity),
                        "reference immature coinbase"
                    );
                }
                input_total = add(input_total, amount(utxo.output.value)?)?;
                previous_outputs.push(utxo.output.clone());
                changes.push(Change {
                    point: source.point.clone(),
                    before: Some(utxo),
                    after: None,
                });
            }
            ensure!(
                output_total <= input_total,
                "reference negative transaction fee"
            );
            fees = add(fees, input_total - output_total)?;
            contexts.push(SpendContext {
                tx_index: u32::try_from(tx_index)?,
                previous_outputs,
            });
        }
        for (index, output) in transaction.outputs.iter().enumerate() {
            let point = OutPoint {
                hash: transaction.id,
                index: u32::try_from(index)?,
            };
            let row = table
                .get_mut(&point)
                .context("reference missing output vacancy witness")?;
            ensure!(row.is_none(), "reference output overwrite/collision");
            let utxo = Utxo {
                output: output.clone(),
                height,
                coinbase: tx_index == 0,
            };
            *row = Some(utxo.clone());
            changes.push(Change {
                point,
                before: None,
                after: Some(utxo),
            });
        }
    }
    let halvings = (u64::from(height) + 1) / 288;
    let subsidy = if halvings >= 30 {
        0
    } else {
        625_000_000 / (1_i64 << halvings)
    };
    ensure!(
        coinbase_total <= add(subsidy, fees)?,
        "reference coinbase overclaim"
    );
    Ok(DerivedState {
        height,
        fees,
        subsidy,
        changes,
        contexts,
    })
}

pub(super) fn check(input: &PreparationInput, plan: &Plan) -> Result<Value> {
    let derived = derive(input)?;
    ensure!(
        plan.height == derived.height
            && plan.fees == derived.fees
            && plan.subsidy == derived.subsidy,
        "Lean preparation differs from reference parent height/subsidy/derived gross fees"
    );
    ensure!(
        plan.changes == derived.changes,
        "Lean journal differs from independently derived ordered spends/creations"
    );
    ensure!(
        plan.contexts == derived.contexts,
        "Lean primitive contexts differ from independently resolved ordered previous outputs"
    );
    Ok(json!({
        "model":"independent-seeded-finite-map-v1",
        "status":"passed",
        "height":derived.height,
        "package":input.package,
        "fees":derived.fees,
        "subsidy":derived.subsidy,
        "ordered_changes":derived.changes.len(),
        "ordinary_contexts":derived.contexts.len(),
        "transparent_inputs":derived.contexts.iter().map(|context| context.previous_outputs.len()).sum::<usize>(),
        "checked":["ordered_utxo_effects","complete_previous_output_contexts","derived_gross_fees","coinbase_reward"],
    }))
}
