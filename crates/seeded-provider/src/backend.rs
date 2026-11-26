//! seeded's bounded foreign-primitive boundary.
//!
//! This module projects raw transactions through Zebra's SDK and runs only the
//! two primitive families represented by a seeded plan: SHA-256 state commitments
//! and fixed-flag transparent script checks.  It deliberately does not claim
//! whole-block or whole-state consensus validation.

use std::{
    collections::{hash_map::Entry, HashMap},
    io::Cursor,
    sync::{Arc, LazyLock},
};

use anyhow::{anyhow, bail, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use validation_core::seeded_wire::{
    self, Binding, OutPoint, Output, Plan, PreparationInput, PrimitiveResult, Transaction, TxInput,
    Utxo,
};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Block as ZebraBlock, Header, Height},
    parameters::{
        subsidy::{block_subsidy, miner_fees_are_valid, subsidy_is_valid},
        testnet::ConfiguredActivationHeights,
        Network, NetworkUpgrade,
    },
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::Transaction as ZebraTransaction,
    transparent::{
        self, Input as ZebraInput, OutPoint as ZebraOutPoint, Output as ZebraOutput, Script,
    },
};

const NULL_OUTPOINT_INDEX: u32 = u32::MAX;

/// Returns the sole baseline network used by seeded: Zebra's configured Regtest
/// with NU5 active at height 1 and no later upgrade configured.
pub fn network() -> Network {
    Network::new_regtest(
        ConfiguredActivationHeights {
            nu5: Some(1),
            ..Default::default()
        }
        .into(),
    )
}

/// Parses raw transaction bytes through Zebra and retains every seeded-projected
/// field together with the authorization-bearing original bytes.
pub fn project_transaction(raw: &[u8]) -> Result<Transaction> {
    let parsed = parse_transaction(raw)?;
    let projection = project_parsed_transaction(&parsed, raw)?;
    require_supported_shape(&projection)?;
    Ok(projection)
}

/// Verifies that a seeded projection is a complete, byte-for-byte projection of
/// its original Zebra SDK transaction. This is intentionally stricter than a
/// txid or `Transaction ==` comparison, because v5 txids exclude witnesses.
pub fn validate_projection(tx: &Transaction) -> Result<()> {
    let parsed = parse_transaction(&tx.raw)?;
    validate_parsed_projection(&parsed, tx)
}

/// Executes the primitive requests in the canonical plan order.
///
/// SHA jobs return their actual 32-byte digest. Script jobs use Zebra's
/// `CachedFfiTransaction`, which fixes P2SH|CHECKLOCKTIMEVERIFY internally.
/// Verification failures (`ScriptInvalid` or the typed FFI `Error::Script`)
/// are represented as `[1]`; malformed, mismatched, or unavailable-backend
/// cases remain host errors.
pub fn execute_jobs(input: &PreparationInput, plan: &Plan) -> Result<Vec<PrimitiveResult>> {
    let expected_binding = checked_input_binding(input)?;
    if plan.binding != expected_binding {
        bail!("seeded plan binding does not match the supplied preparation input");
    }

    let transactions = input
        .block
        .transactions
        .iter()
        .map(|transaction| parse_projected_transaction(transaction).map(Arc::new))
        .collect::<Result<Vec<_>>>()?;
    let contexts = index_contexts(plan)?;
    let mut verifiers = HashMap::with_capacity(contexts.len());

    plan.jobs
        .iter()
        .map(|job| {
            if job.binding != plan.binding {
                bail!("seeded job {} has a binding different from its plan", job.id);
            }

            let output = match job.kind {
                0 => Sha256::digest(&job.input).to_vec(),
                1 => execute_script_job(
                    job,
                    &transactions,
                    &input.block.transactions,
                    &contexts,
                    &mut verifiers,
                )?,
                other => bail!("unsupported seeded primitive job kind {other}"),
            };
            Ok(PrimitiveResult {
                job: job.clone(),
                output,
            })
        })
        .collect()
}

/// Produces narrowly-scoped observations from unchanged public Zebra helpers.
///
/// The observations use the seeded plan's resolved contexts for the fee helper and
/// only direct snapshot matches for maturity checks. Zebra's ordered state
/// resolver is private, so this function intentionally does not reconstruct it
/// or assert whole-state oracle agreement.
pub fn oracle_observations(input: &PreparationInput, plan: &Plan) -> Result<Value> {
    if plan.binding != checked_input_binding(input)? {
        bail!("seeded plan binding does not match the supplied preparation input");
    }

    let candidate_height = checked_height(plan.height)?;
    let source_network = network();
    let transactions = input
        .block
        .transactions
        .iter()
        .map(|transaction| parse_projected_transaction(transaction).map(Arc::new))
        .collect::<Result<Vec<_>>>()?;
    let block = ZebraBlock {
        header: oracle_header()?,
        transactions,
    };
    let fee_utxos = fee_utxos_from_contexts(
        plan,
        &block.transactions,
        &input.block.transactions,
        candidate_height,
    )?;

    let source_subsidy = observation_amount(block_subsidy(candidate_height, &source_network));
    let source_fees = observation_amount(block.transaction_fees(&fee_utxos));
    let source_coinbase = match block.transactions.first() {
        Some(coinbase) => match block_subsidy(candidate_height, &source_network) {
            Ok(subsidy) => match subsidy_is_valid(&block, &source_network, subsidy) {
                Ok(deferred) => {
                    let fees = block.transaction_fees(&fee_utxos);
                    match fees {
                        Ok(fees) => observation_unit(miner_fees_are_valid(
                            coinbase,
                            candidate_height,
                            fees,
                            subsidy,
                            deferred,
                            &source_network,
                        )),
                        Err(error) => observation_error(error),
                    }
                }
                Err(error) => observation_error(error),
            },
            Err(error) => observation_error(error),
        },
        None => json!({ "ok": false, "error": "candidate has no coinbase transaction" }),
    };

    Ok(json!({
        "network": "zebra configured regtest (NU5 at height 1)",
        "candidate_height": plan.height,
        "package": input.package,
        "baseline": {
            "maturity": snapshot_maturity_observations(input, &block.transactions, &input.block.transactions, candidate_height, &source_network)?,
            "fees": source_fees,
            "subsidy": source_subsidy,
            "coinbase_accounting": source_coinbase,
        },
        "private_package_divergence": {
            "source_support": false,
            "reason": "Zebra's public helper has fixed maturity 100; seeded package 1 is independently specified as maturity 101 from candidate height 200."
        },
        "scope": {
            "full_state_oracle": false,
            "ordered_resolver": "not observed: Zebra's ordered transparent UTXO resolver is private",
            "fee_context": "Block::transaction_fees receives only exact seeded plan contexts; this is not a state lookup",
            "maturity_context": "only supplied snapshot UTXOs directly referenced by candidate inputs are passed to transparent_coinbase_spend"
        }
    }))
}

fn parse_projected_transaction(tx: &Transaction) -> Result<ZebraTransaction> {
    let parsed = parse_transaction(&tx.raw)?;
    validate_parsed_projection(&parsed, tx)?;
    Ok(parsed)
}

fn validate_parsed_projection(parsed: &ZebraTransaction, tx: &Transaction) -> Result<()> {
    let projected = project_parsed_transaction(parsed, &tx.raw)?;
    compare_projection(tx, &projected)?;
    require_supported_shape(&projected)
}

fn parse_transaction(raw: &[u8]) -> Result<ZebraTransaction> {
    let mut cursor = Cursor::new(raw);
    let transaction = ZebraTransaction::zcash_deserialize(&mut cursor)
        .context("Zebra SDK transaction deserialization")?;
    let consumed =
        usize::try_from(cursor.position()).context("transaction cursor position overflow")?;
    if consumed != raw.len() {
        bail!("Zebra SDK transaction parser left trailing bytes");
    }
    let round_trip = transaction
        .zcash_serialize_to_vec()
        .context("serializing parsed Zebra transaction")?;
    if round_trip != raw {
        bail!("Zebra SDK transaction serialization did not preserve the original raw bytes");
    }
    Ok(transaction)
}

fn project_parsed_transaction(parsed: &ZebraTransaction, raw: &[u8]) -> Result<Transaction> {
    let version = u8::try_from(parsed.version()).context("transaction version does not fit seeded")?;
    let branch = match parsed
        .network_upgrade()
        .and_then(|upgrade| upgrade.branch_id())
    {
        Some(branch) => u32::from(branch),
        // V4 does not carry an embedded branch ID. seeded's pinned timing
        // projection records the selected NU5 branch context for it.
        None if version == 4 => u32::from(
            NetworkUpgrade::Nu5
                .branch_id()
                .ok_or_else(|| anyhow!("NU5 has no consensus branch ID"))?,
        ),
        // Earlier versions have no embedded branch ID and are rejected by
        // `validate_projection` as outside seeded's supported v4/v5 surface.
        None => 0,
    };
    let expiry = parsed.expiry_height().map_or(0, |height| height.0);

    Ok(Transaction {
        id: parsed.hash().0,
        raw: raw.to_vec(),
        version,
        branch,
        lock_time: parsed.raw_lock_time(),
        expiry,
        sprout_count: count_u32(parsed.joinsplit_count(), "Sprout JoinSplits")?,
        sapling_spend_count: count_u32(parsed.sapling_spends_count(), "Sapling spends")?,
        sapling_output_count: count_u32(parsed.sapling_outputs().count(), "Sapling outputs")?,
        orchard_action_count: count_u32(parsed.orchard_actions().count(), "Orchard actions")?,
        ironwood_action_count: count_u32(parsed.ironwood_actions().count(), "Ironwood actions")?,
        sapling_balance: parsed.sapling_value_balance().sapling_amount().zatoshis(),
        orchard_balance: parsed.orchard_value_balance().orchard_amount().zatoshis(),
        ironwood_balance: parsed.ironwood_value_balance().ironwood_amount().zatoshis(),
        inputs: parsed
            .inputs()
            .iter()
            .map(project_input)
            .collect::<Result<_>>()?,
        outputs: parsed.outputs().iter().map(project_output).collect(),
    })
}

fn project_input(input: &ZebraInput) -> Result<TxInput> {
    match input {
        ZebraInput::PrevOut {
            outpoint,
            unlock_script,
            sequence,
        } => Ok(TxInput {
            point: project_outpoint(*outpoint),
            script: unlock_script.as_raw_bytes().to_vec(),
            sequence: *sequence,
            coinbase_height: None,
        }),
        ZebraInput::Coinbase {
            height, sequence, ..
        } => Ok(TxInput {
            point: OutPoint {
                hash: [0; 32],
                index: NULL_OUTPOINT_INDEX,
            },
            script: input
                .coinbase_script()
                .ok_or_else(|| anyhow!("Zebra SDK rejected malformed coinbase script"))?,
            sequence: *sequence,
            coinbase_height: Some(height.0),
        }),
    }
}

fn project_output(output: &ZebraOutput) -> Output {
    Output {
        value: output.value().zatoshis(),
        script: output.lock_script.as_raw_bytes().to_vec(),
    }
}

fn project_outpoint(outpoint: ZebraOutPoint) -> OutPoint {
    OutPoint {
        hash: outpoint.hash.0,
        index: outpoint.index,
    }
}

fn zebra_outpoint(point: &OutPoint) -> ZebraOutPoint {
    ZebraOutPoint {
        hash: point.hash.into(),
        index: point.index,
    }
}

fn compare_projection(expected: &Transaction, actual: &Transaction) -> Result<()> {
    compare_field("id", expected.id == actual.id)?;
    compare_field("raw bytes", expected.raw == actual.raw)?;
    compare_field("version", expected.version == actual.version)?;
    compare_field("branch", expected.branch == actual.branch)?;
    compare_field("lock_time", expected.lock_time == actual.lock_time)?;
    compare_field("expiry", expected.expiry == actual.expiry)?;
    compare_field("sprout_count", expected.sprout_count == actual.sprout_count)?;
    compare_field(
        "sapling_spend_count",
        expected.sapling_spend_count == actual.sapling_spend_count,
    )?;
    compare_field(
        "sapling_output_count",
        expected.sapling_output_count == actual.sapling_output_count,
    )?;
    compare_field(
        "orchard_action_count",
        expected.orchard_action_count == actual.orchard_action_count,
    )?;
    compare_field(
        "ironwood_action_count",
        expected.ironwood_action_count == actual.ironwood_action_count,
    )?;
    compare_field(
        "sapling_balance",
        expected.sapling_balance == actual.sapling_balance,
    )?;
    compare_field(
        "orchard_balance",
        expected.orchard_balance == actual.orchard_balance,
    )?;
    compare_field(
        "ironwood_balance",
        expected.ironwood_balance == actual.ironwood_balance,
    )?;
    compare_inputs(&expected.inputs, &actual.inputs)?;
    compare_outputs(&expected.outputs, &actual.outputs)
}

fn compare_inputs(expected: &[TxInput], actual: &[TxInput]) -> Result<()> {
    compare_field("input count", expected.len() == actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_field(
            &format!("input {index} outpoint hash"),
            expected.point.hash == actual.point.hash,
        )?;
        compare_field(
            &format!("input {index} outpoint index"),
            expected.point.index == actual.point.index,
        )?;
        compare_field(
            &format!("input {index} unlock/coinbase script"),
            expected.script == actual.script,
        )?;
        compare_field(
            &format!("input {index} sequence"),
            expected.sequence == actual.sequence,
        )?;
        compare_field(
            &format!("input {index} coinbase height"),
            expected.coinbase_height == actual.coinbase_height,
        )?;
    }
    Ok(())
}

fn compare_outputs(expected: &[Output], actual: &[Output]) -> Result<()> {
    compare_field("output count", expected.len() == actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_field(
            &format!("output {index} value"),
            expected.value == actual.value,
        )?;
        compare_field(
            &format!("output {index} script"),
            expected.script == actual.script,
        )?;
    }
    Ok(())
}

fn compare_field(name: &str, matches: bool) -> Result<()> {
    if matches {
        Ok(())
    } else {
        bail!("seeded projection differs from Zebra SDK in {name}")
    }
}

fn require_supported_shape(tx: &Transaction) -> Result<()> {
    if tx.version != 4 && tx.version != 5 {
        bail!("unsupported seeded transaction version {}; only transparent v4/v5 projections are supported", tx.version);
    }
    if tx.sprout_count != 0
        || tx.sapling_spend_count != 0
        || tx.sapling_output_count != 0
        || tx.orchard_action_count != 0
        || tx.ironwood_action_count != 0
        || tx.sapling_balance != 0
        || tx.orchard_balance != 0
        || tx.ironwood_balance != 0
    {
        bail!("unsupported shielded transaction shape in seeded transparent projection");
    }
    Ok(())
}

fn binding_for(input: &PreparationInput) -> Binding {
    Binding {
        parent: input.snapshot.identity.clone(),
        profile_id: input.profile_id,
        package_id: input.package_id,
        input_id: input.input_id,
        block_id: input.block.id,
        package: input.package,
    }
}

fn checked_input_binding(input: &PreparationInput) -> Result<Binding> {
    let computed = seeded_wire::input_identity(input)
        .map_err(|error| anyhow!("encoding seeded input identity: {error}"))?;
    if input.input_id != computed {
        bail!("seeded preparation input_id does not bind its complete original input bytes");
    }
    Ok(binding_for(input))
}

fn index_contexts(plan: &Plan) -> Result<HashMap<u32, &seeded_wire::SpendContext>> {
    let mut contexts = HashMap::with_capacity(plan.contexts.len());
    for context in &plan.contexts {
        if contexts.insert(context.tx_index, context).is_some() {
            bail!(
                "seeded plan has duplicate spend context for transaction {}",
                context.tx_index
            );
        }
    }
    Ok(contexts)
}

fn execute_script_job(
    job: &seeded_wire::Job,
    transactions: &[Arc<ZebraTransaction>],
    projected_transactions: &[Transaction],
    contexts: &HashMap<u32, &seeded_wire::SpendContext>,
    verifiers: &mut HashMap<u32, zebra_script::CachedFfiTransaction>,
) -> Result<Vec<u8>> {
    if !job.input.is_empty() {
        bail!(
            "seeded script job {} must not carry primitive input bytes",
            job.id
        );
    }
    let transaction_index =
        usize::try_from(job.tx_index).context("script job transaction index overflow")?;
    let input_index =
        usize::try_from(job.input_index).context("script job input index overflow")?;
    let transaction = transactions
        .get(transaction_index)
        .ok_or_else(|| anyhow!("script job {} references a missing transaction", job.id))?;
    let projected = projected_transactions
        .get(transaction_index)
        .ok_or_else(|| {
            anyhow!(
                "script job {} references a missing projected transaction",
                job.id
            )
        })?;
    let context = contexts
        .get(&job.tx_index)
        .ok_or_else(|| anyhow!("script job {} references a missing spend context", job.id))?;
    if context.previous_outputs.len() != projected.inputs.len() {
        bail!(
            "script job {} has {} previous outputs for a transaction with {} inputs",
            job.id,
            context.previous_outputs.len(),
            projected.inputs.len()
        );
    }
    let projected_input = projected.inputs.get(input_index).ok_or_else(|| {
        anyhow!(
            "script job {} references a missing transaction input",
            job.id
        )
    })?;
    if projected_input.coinbase_height.is_some()
        || (projected_input.point.hash == [0; 32]
            && projected_input.point.index == NULL_OUTPOINT_INDEX)
    {
        bail!(
            "script job {} incorrectly references a coinbase input",
            job.id
        );
    }

    // The SDK cache precomputes transaction-wide sighash data. Reuse it across
    // input jobs instead of copying all previous outputs and rebuilding it per input.
    let cached = match verifiers.entry(job.tx_index) {
        Entry::Occupied(entry) => entry.into_mut(),
        Entry::Vacant(entry) => {
            let previous_outputs = context
                .previous_outputs
                .iter()
                .map(zebra_output)
                .collect::<Result<Vec<_>>>()?;
            let cached = zebra_script::CachedFfiTransaction::new(
                Arc::clone(transaction),
                Arc::new(previous_outputs),
                NetworkUpgrade::Nu5,
            )
            .with_context(|| {
                format!(
                    "constructing cached Zebra script verifier for job {}",
                    job.id
                )
            })?;
            entry.insert(cached)
        }
    };

    match cached.is_valid(input_index) {
        Ok(()) => Ok(vec![0]),
        Err(zebra_script::Error::ScriptInvalid)
        | Err(zebra_script::Error::Unknown(libzcash_script::Error::Script(_))) => Ok(vec![1]),
        Err(error) => Err(anyhow!(error)).with_context(|| {
            format!(
                "Zebra script backend error for job {} (not a script-invalid result)",
                job.id
            )
        }),
    }
}

fn zebra_output(output: &Output) -> Result<ZebraOutput> {
    let value = Amount::<NonNegative>::try_from(output.value).with_context(|| {
        format!(
            "seeded output value {} is not a Zebra non-negative amount",
            output.value
        )
    })?;
    Ok(ZebraOutput::new(value, Script::new(&output.script)))
}

fn checked_height(height: u32) -> Result<Height> {
    if height > 2_147_483_647 {
        bail!("seeded candidate height {height} exceeds Zebra Height::MAX");
    }
    Ok(Height(height))
}

fn count_u32(count: usize, name: &str) -> Result<u32> {
    u32::try_from(count).with_context(|| format!("{name} count does not fit seeded u32"))
}

fn fee_utxos_from_contexts(
    plan: &Plan,
    transactions: &[Arc<ZebraTransaction>],
    projected_transactions: &[Transaction],
    candidate_height: Height,
) -> Result<HashMap<ZebraOutPoint, transparent::Utxo>> {
    let contexts = index_contexts(plan)?;
    let mut utxos = HashMap::new();
    for (index, transaction) in transactions.iter().enumerate() {
        if transaction.is_coinbase() {
            continue;
        }
        let transaction_index = u32::try_from(index).context("too many seeded block transactions")?;
        let projected = projected_transactions.get(index).ok_or_else(|| {
            anyhow!("seeded fee observation lacks projected transaction {transaction_index}")
        })?;
        if projected.inputs.is_empty() {
            continue;
        }
        let context = contexts.get(&transaction_index).ok_or_else(|| {
            anyhow!("seeded fee observation lacks a plan context for transaction {transaction_index}")
        })?;
        if context.previous_outputs.len() != projected.inputs.len() {
            bail!(
                "seeded fee observation context for transaction {transaction_index} has {} outputs for {} inputs",
                context.previous_outputs.len(),
                projected.inputs.len()
            );
        }
        for (input, output) in projected.inputs.iter().zip(&context.previous_outputs) {
            if input.coinbase_height.is_some()
                || (input.point.hash == [0; 32] && input.point.index == NULL_OUTPOINT_INDEX)
            {
                bail!("seeded fee observation context unexpectedly covers a coinbase input");
            }
            let previous_output = zebra_output(output)?;
            let utxo = transparent::Utxo::new(previous_output, candidate_height, false);
            if utxos.insert(zebra_outpoint(&input.point), utxo).is_some() {
                bail!("seeded fee observation received duplicate resolved outpoint");
            }
        }
    }
    Ok(utxos)
}

fn snapshot_maturity_observations(
    input: &PreparationInput,
    transactions: &[Arc<ZebraTransaction>],
    projected_transactions: &[Transaction],
    candidate_height: Height,
    source_network: &Network,
) -> Result<Value> {
    let snapshot = input
        .snapshot
        .entries
        .iter()
        .filter_map(|entry| entry.value.as_ref().map(|utxo| (&entry.point, utxo)))
        .map(|(point, utxo)| (point.clone(), utxo.clone()))
        .collect::<HashMap<_, _>>();
    let mut observations = Vec::new();

    for (transaction, projected) in transactions.iter().zip(projected_transactions) {
        let restriction = transaction.coinbase_spend_restriction(source_network, candidate_height);
        for spend_input in &projected.inputs {
            if spend_input.coinbase_height.is_some()
                || (spend_input.point.hash == [0; 32]
                    && spend_input.point.index == NULL_OUTPOINT_INDEX)
            {
                continue;
            }
            let point = &spend_input.point;
            let Some(utxo) = snapshot.get(point) else {
                continue;
            };
            let spend = zebra_outpoint(point);
            let observed_utxo = zebra_utxo(utxo)?;
            let result =
                zebra_state::check::transparent_coinbase_spend(spend, restriction, &observed_utxo);
            observations.push(json!({
                "outpoint_hash": hex::encode(point.hash),
                "outpoint_index": point.index,
                "source": "zebra_state::check::transparent_coinbase_spend",
                "result": observation_unit(result),
            }));
        }
    }

    Ok(Value::Array(observations))
}

fn zebra_utxo(utxo: &Utxo) -> Result<transparent::Utxo> {
    Ok(transparent::Utxo::new(
        zebra_output(&utxo.output)?,
        checked_height(utxo.height)?,
        utxo.coinbase,
    ))
}

fn observation_amount<T: std::fmt::Display>(
    result: std::result::Result<Amount<NonNegative>, T>,
) -> Value {
    match result {
        Ok(amount) => json!({ "ok": true, "zatoshis": amount.zatoshis() }),
        Err(error) => observation_error(error),
    }
}

fn observation_unit<T: std::fmt::Display>(result: std::result::Result<(), T>) -> Value {
    match result {
        Ok(()) => json!({ "ok": true }),
        Err(error) => observation_error(error),
    }
}

fn observation_error(error: impl std::fmt::Display) -> Value {
    json!({ "ok": false, "error": error.to_string() })
}

fn oracle_header() -> Result<Arc<Header>> {
    static HEADER: LazyLock<std::result::Result<Arc<Header>, String>> = LazyLock::new(|| {
        let source = include_str!("../../../fixtures/upstream/mainnet-000000.hex");
        let bytes = hex::decode(source.split_whitespace().collect::<String>())
            .map_err(|error| format!("decoding embedded Zebra fixture block: {error}"))?;
        let block = ZebraBlock::zcash_deserialize(&bytes[..])
            .map_err(|error| format!("parsing embedded Zebra fixture block: {error}"))?;
        Ok(block.header)
    });
    HEADER
        .as_ref()
        .map(Arc::clone)
        .map_err(|error| anyhow!("{error}"))
}
