//! contextual reference operations backed by unchanged Zebra codecs and consensus helpers.
//!
//! This module deliberately qualifies only the individual field and contextual
//! checks selected by the contextual transport. It does not authenticate complete
//! transactions, blocks, or shielded proofs.

#[path = "upstream_fixtures.rs"]
mod fixtures;

use std::{io::Cursor as IoCursor, sync::LazyLock};

use anyhow::{anyhow, bail, Context, Result};
use chrono::{DateTime, Utc};
use validation_core::context_wire::{self as wire, Frame, Outcome, Record};
use zebra_chain::{
    amount::{Amount, DeferredPoolBalanceChange, NegativeAllowed, NonNegative},
    block::{Block, Height},
    parameters::{subsidy::miner_fees_are_valid, Network, NetworkUpgrade},
    serialization::{CompactSize64, CompactSizeMessage, ZcashDeserialize},
    transaction::{LockTime, Transaction},
    transparent::{Input, OutPoint, Output, Script},
};

const MAX_TRANSPARENT_OUTPUTS: usize = wire::MAX_BYTES / 8;

/// An owned normalized record ready for contextual response serialization.
#[derive(Debug)]
pub struct EvaluatedRecord {
    pub id: u32,
    pub outcome: Outcome,
    pub payload: Vec<u8>,
}

impl EvaluatedRecord {
    fn accept(id: u32, payload: Vec<u8>) -> Self {
        Self {
            id,
            outcome: Outcome::Accept,
            payload,
        }
    }

    fn status(id: u32, outcome: Outcome) -> Self {
        debug_assert_ne!(outcome, Outcome::Accept);
        Self {
            id,
            outcome,
            payload: Vec::new(),
        }
    }
}

/// Evaluate each contextual request record. Malformed protocol fields are normalized to
/// semantic rejection; failures while constructing the required Zebra object
/// graph remain infrastructure errors.
pub fn evaluate_frame(request: &Frame<'_>) -> Result<Vec<EvaluatedRecord>> {
    request.records.iter().map(evaluate_record).collect()
}

/// Exports genuine Zebra RPC coinbase fixtures using the exact contextual JSON schema.
pub fn export_fixtures(root: &std::path::Path) -> Result<Vec<u8>> {
    fixtures::export(root)
}

fn evaluate_record(record: &Record<'_>) -> Result<EvaluatedRecord> {
    match record.tag {
        wire::COMPACT_SIZE => Ok(evaluate_compact_size(record.id, record.payload, false)),
        wire::COMPACT_SIZE_64 => Ok(evaluate_compact_size(record.id, record.payload, true)),
        wire::AMOUNT => Ok(evaluate_amount(record.id, record.payload)),
        wire::ARITHMETIC => Ok(evaluate_arithmetic(record.id, record.payload)),
        wire::TRANSPARENT_OUTPUT => Ok(evaluate_transparent_output(record.id, record.payload)),
        wire::ACTIVATION => Ok(evaluate_activation(record.id, record.payload)),
        wire::ACCOUNTING => evaluate_accounting(record.id, record.payload),
        wire::TIMING => evaluate_timing(record.id, record.payload),
        _ => Ok(EvaluatedRecord::status(record.id, Outcome::Unsupported)),
    }
}

fn evaluate_compact_size(id: u32, payload: &[u8], unrestricted: bool) -> EvaluatedRecord {
    let mut cursor = IoCursor::new(payload);
    let decoded = if unrestricted {
        CompactSize64::zcash_deserialize(&mut cursor).map(u64::from)
    } else {
        CompactSizeMessage::zcash_deserialize(&mut cursor).map(|value| usize::from(value) as u64)
    };
    match decoded {
        Ok(value) => {
            let Ok(consumed) = u32::try_from(cursor.position()) else {
                return EvaluatedRecord::status(id, Outcome::Reject);
            };
            let mut output = Vec::with_capacity(12);
            output.extend_from_slice(&value.to_le_bytes());
            output.extend_from_slice(&consumed.to_le_bytes());
            EvaluatedRecord::accept(id, output)
        }
        Err(_) => EvaluatedRecord::status(id, Outcome::Reject),
    }
}

fn evaluate_amount(id: u32, payload: &[u8]) -> EvaluatedRecord {
    let mut cursor = wire::Cursor::new(payload);
    let parsed = (|| {
        let constraint = cursor.u8().map_err(|_| ())?;
        let raw: [u8; 8] = cursor.take(8).map_err(|_| ())?.try_into().map_err(|_| ())?;
        cursor.finish().map_err(|_| ())?;
        Ok::<_, ()>((constraint, raw))
    })();

    let Ok((constraint, raw)) = parsed else {
        return EvaluatedRecord::status(id, Outcome::Reject);
    };

    let value = match constraint {
        0 => Amount::<NonNegative>::from_bytes(raw).map(|amount| amount.zatoshis()),
        1 => Amount::<NegativeAllowed>::from_bytes(raw).map(|amount| amount.zatoshis()),
        _ => return EvaluatedRecord::status(id, Outcome::Reject),
    };

    match value {
        Ok(value) => EvaluatedRecord::accept(id, value.to_le_bytes().to_vec()),
        Err(_) => EvaluatedRecord::status(id, Outcome::Reject),
    }
}

fn evaluate_arithmetic(id: u32, payload: &[u8]) -> EvaluatedRecord {
    let mut cursor = wire::Cursor::new(payload);
    let parsed = (|| {
        let constraint = cursor.u8().map_err(|_| ())?;
        let operator = cursor.u8().map_err(|_| ())?;
        let lhs = cursor.i64().map_err(|_| ())?;
        let rhs = cursor.i64().map_err(|_| ())?;
        cursor.finish().map_err(|_| ())?;
        Ok::<_, ()>((constraint, operator, lhs, rhs))
    })();

    let Ok((constraint, operator, lhs, rhs)) = parsed else {
        return EvaluatedRecord::status(id, Outcome::Reject);
    };

    let value = match (constraint, operator) {
        (0, 0) => amount_add::<NonNegative>(lhs, rhs),
        (0, 1) => amount_sub::<NonNegative>(lhs, rhs),
        (1, 0) => amount_add::<NegativeAllowed>(lhs, rhs),
        (1, 1) => amount_sub::<NegativeAllowed>(lhs, rhs),
        _ => return EvaluatedRecord::status(id, Outcome::Reject),
    };

    match value {
        Some(value) => EvaluatedRecord::accept(id, value.to_le_bytes().to_vec()),
        None => EvaluatedRecord::status(id, Outcome::Reject),
    }
}

fn amount_add<C: zebra_chain::amount::Constraint>(lhs: i64, rhs: i64) -> Option<i64> {
    let lhs = Amount::<C>::try_from(lhs).ok()?;
    let rhs = Amount::<C>::try_from(rhs).ok()?;
    (lhs + rhs).ok().map(|amount| amount.zatoshis())
}

fn amount_sub<C: zebra_chain::amount::Constraint>(lhs: i64, rhs: i64) -> Option<i64> {
    let lhs = Amount::<C>::try_from(lhs).ok()?;
    let rhs = Amount::<C>::try_from(rhs).ok()?;
    (lhs - rhs).ok().map(|amount| amount.zatoshis())
}

fn evaluate_transparent_output(id: u32, payload: &[u8]) -> EvaluatedRecord {
    let mut cursor = IoCursor::new(payload);
    let output = Output::zcash_deserialize(&mut cursor);

    match output {
        Ok(output) => {
            let script = output.lock_script.as_raw_bytes();
            let (Ok(script_length), Ok(consumed)) = (
                u32::try_from(script.len()),
                u32::try_from(cursor.position()),
            ) else {
                return EvaluatedRecord::status(id, Outcome::Reject);
            };
            let mut result = Vec::with_capacity(16 + script.len());
            result.extend_from_slice(&output.value().zatoshis().to_le_bytes());
            result.extend_from_slice(&script_length.to_le_bytes());
            result.extend_from_slice(script);
            result.extend_from_slice(&consumed.to_le_bytes());
            EvaluatedRecord::accept(id, result)
        }
        Err(_) => EvaluatedRecord::status(id, Outcome::Reject),
    }
}

/// contextual activation normalization is deliberately operation-scoped: after exact
/// decoding, the bounded-height domain precedes the selected-network domain.
/// This is the protected contextual API classification, not a claim about whole-block
/// consensus precedence.
fn evaluate_activation(id: u32, payload: &[u8]) -> EvaluatedRecord {
    let mut cursor = wire::Cursor::new(payload);
    let parsed = (|| {
        let network = cursor.u8().map_err(|_| ())?;
        let height = cursor.u32().map_err(|_| ())?;
        cursor.finish().map_err(|_| ())?;
        Ok::<_, ()>((network, height))
    })();
    let Ok((network, height)) = parsed else {
        return EvaluatedRecord::status(id, Outcome::Reject);
    };
    let Some(height) = supported_height(height) else {
        return EvaluatedRecord::status(id, Outcome::Reject);
    };
    let Some(network) = network_from_wire(network) else {
        return EvaluatedRecord::status(id, Outcome::Unsupported);
    };

    let (upgrade, activation_height) =
        NetworkUpgrade::current_with_activation_height(&network, height);
    let branch = upgrade.branch_id().map(u32::from);
    let mut result = Vec::with_capacity(13);
    result.extend_from_slice(&upgrade_code(upgrade).to_le_bytes());
    result.extend_from_slice(&activation_height.0.to_le_bytes());
    result.push(u8::from(branch.is_some()));
    result.extend_from_slice(&branch.unwrap_or(0).to_le_bytes());
    EvaluatedRecord::accept(id, result)
}

/// Exact decoded accounting fields before the operation's domain checks.
///
/// Keeping this representation unvalidated prevents a malformed amount from
/// preempting the contextual network, height, and era classification.
struct ParsedAccountingInput {
    network: u8,
    height: u32,
    fees: i64,
    subsidy: i64,
    deferred: i64,
    transparent: Vec<i64>,
    sapling: i64,
    orchard: i64,
    ironwood: i64,
}

/// Validated accounting amounts ready for the Zebra-backed operation.
struct AccountingInput {
    fees: Amount<NonNegative>,
    subsidy: Amount<NonNegative>,
    deferred: Amount<NegativeAllowed>,
    transparent: Vec<Amount<NonNegative>>,
    sapling: Amount<NegativeAllowed>,
    orchard: Amount<NegativeAllowed>,
    ironwood: Amount<NegativeAllowed>,
}

/// contextual accounting normalization is deliberately operation-scoped: after exact
/// decoding, network, bounded height, and Canopy support precede amount
/// validation. Zebra remains the authority for the resulting valid projection.
fn evaluate_accounting(id: u32, payload: &[u8]) -> Result<EvaluatedRecord> {
    let parsed = match parse_accounting(payload) {
        Ok(input) => input,
        Err(()) => return Ok(EvaluatedRecord::status(id, Outcome::Reject)),
    };
    let Some(network) = network_from_wire(parsed.network) else {
        return Ok(EvaluatedRecord::status(id, Outcome::Unsupported));
    };
    let Some(height) = supported_height(parsed.height) else {
        return Ok(EvaluatedRecord::status(id, Outcome::Reject));
    };
    if NetworkUpgrade::current(&network, height) < NetworkUpgrade::Canopy {
        return Ok(EvaluatedRecord::status(id, Outcome::Unsupported));
    }
    let input = match validate_accounting_amounts(parsed) {
        Ok(input) => input,
        Err(()) => return Ok(EvaluatedRecord::status(id, Outcome::Reject)),
    };

    let coinbase = construct_accounting_coinbase(
        &input.transparent,
        input.sapling,
        input.orchard,
        input.ironwood,
    )
    .context("constructing contextual synthetic accounting transaction")?;
    verify_accounting_projection(
        &coinbase,
        &input.transparent,
        input.sapling,
        input.orchard,
        input.ironwood,
    )
    .context("checking contextual synthetic accounting projection")?;

    let result = miner_fees_are_valid(
        &coinbase,
        height,
        input.fees,
        input.subsidy,
        DeferredPoolBalanceChange::new(input.deferred),
        &network,
    );
    Ok(if result.is_ok() {
        EvaluatedRecord::accept(id, Vec::new())
    } else {
        EvaluatedRecord::status(id, Outcome::Reject)
    })
}

fn parse_accounting(payload: &[u8]) -> std::result::Result<ParsedAccountingInput, ()> {
    let mut cursor = wire::Cursor::new(payload);
    let network = cursor.u8().map_err(|_| ())?;
    let height = cursor.u32().map_err(|_| ())?;
    let fees = cursor.i64().map_err(|_| ())?;
    let subsidy = cursor.i64().map_err(|_| ())?;
    let deferred = cursor.i64().map_err(|_| ())?;
    let transparent_count = usize::try_from(cursor.u32().map_err(|_| ())?).map_err(|_| ())?;
    if transparent_count > MAX_TRANSPARENT_OUTPUTS {
        return Err(());
    }
    let mut transparent = Vec::with_capacity(transparent_count);
    for _ in 0..transparent_count {
        transparent.push(cursor.i64().map_err(|_| ())?);
    }
    let sapling = cursor.i64().map_err(|_| ())?;
    let orchard = cursor.i64().map_err(|_| ())?;
    let ironwood = cursor.i64().map_err(|_| ())?;
    cursor.finish().map_err(|_| ())?;
    Ok(ParsedAccountingInput {
        network,
        height,
        fees,
        subsidy,
        deferred,
        transparent,
        sapling,
        orchard,
        ironwood,
    })
}

fn validate_accounting_amounts(
    input: ParsedAccountingInput,
) -> std::result::Result<AccountingInput, ()> {
    let ParsedAccountingInput {
        network: _,
        height: _,
        fees,
        subsidy,
        deferred,
        transparent,
        sapling,
        orchard,
        ironwood,
    } = input;
    Ok(AccountingInput {
        fees: constrained_nonnegative(fees)?,
        subsidy: constrained_nonnegative(subsidy)?,
        deferred: constrained_signed(deferred)?,
        transparent: transparent
            .into_iter()
            .map(constrained_nonnegative)
            .collect::<std::result::Result<_, _>>()?,
        sapling: constrained_signed(sapling)?,
        orchard: constrained_signed(orchard)?,
        ironwood: constrained_signed(ironwood)?,
    })
}

fn constrained_nonnegative(value: i64) -> std::result::Result<Amount<NonNegative>, ()> {
    Amount::try_from(value).map_err(|_| ())
}

fn constrained_signed(value: i64) -> std::result::Result<Amount<NegativeAllowed>, ()> {
    Amount::try_from(value).map_err(|_| ())
}

fn construct_accounting_coinbase(
    transparent: &[Amount<NonNegative>],
    sapling: Amount<NegativeAllowed>,
    orchard: Amount<NegativeAllowed>,
    ironwood: Amount<NegativeAllowed>,
) -> Result<Transaction> {
    let outputs = transparent
        .iter()
        .copied()
        .map(|amount| Output::new(amount, Script::new(&[])))
        .collect();
    let base = Transaction::test_v6(
        NetworkUpgrade::Nu6_3,
        vec![Input::Coinbase {
            height: Height(1),
            data: vec![0],
            sequence: u32::MAX,
        }],
        outputs,
        LockTime::unlocked(),
        Height::MIN,
    );
    let branch = NetworkUpgrade::Nu6_3
        .branch_id()
        .ok_or_else(|| anyhow!("NU6.3 has no consensus branch ID"))?
        .try_into()
        .map_err(|error| anyhow!("converting NU6.3 branch ID: {error}"))?;
    let data = zcash_primitives::transaction::TransactionData::from_parts_v6(
        branch,
        0,
        zcash_protocol::consensus::BlockHeight::from_u32(0),
        base.transparent_bundle().cloned(),
        synthetic_sapling_bundle(sapling)?,
        synthetic_orchard_bundle(
            orchard,
            orchard::bundle::BundleVersion::orchard_v3(),
            0x0A11_CE01,
        )?,
        synthetic_orchard_bundle(
            ironwood,
            orchard::bundle::BundleVersion::ironwood_v3(),
            0x1A10_0001,
        )?,
    );
    let transaction = data
        .freeze()
        .context("freezing synthetic contextual accounting transaction")?;
    let mut bytes = Vec::new();
    transaction
        .write(&mut bytes)
        .context("serializing synthetic contextual accounting transaction")?;
    Transaction::zcash_deserialize(&bytes[..])
        .context("parsing synthetic contextual accounting transaction through Zebra")
}

/// Builds an explicitly structural-only Orchard/Ironwood component for the
/// supplied accounting projection. Zebra's public arbitrary builder deliberately
/// uses fake proofs; this path is never exported as an authenticated fixture.
fn synthetic_orchard_bundle(
    value: Amount<NegativeAllowed>,
    version: orchard::bundle::BundleVersion,
    seed: u64,
) -> Result<Option<orchard::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>>>
{
    if value.is_zero() {
        return Ok(None);
    }
    let balance = zcash_protocol::value::ZatBalance::from_i64(value.zatoshis())
        .map_err(|error| anyhow!("converting Orchard balance: {error}"))?;
    Ok(Some(
        zebra_chain::transaction::arbitrary::fake_orchard_bundle(
            zebra_chain::transaction::arbitrary::outputs_enabled_flags(version),
            balance,
            1,
            seed,
            version,
        ),
    ))
}

fn synthetic_sapling_bundle(
    value: Amount<NegativeAllowed>,
) -> Result<
    Option<
        sapling_crypto::Bundle<
            sapling_crypto::bundle::Authorized,
            zcash_protocol::value::ZatBalance,
        >,
    >,
> {
    if value.is_zero() {
        return Ok(None);
    }
    let source = synthetic_sapling_source()?;
    let balance = zcash_protocol::value::ZatBalance::from_i64(value.zatoshis())
        .map_err(|error| anyhow!("converting Sapling balance: {error}"))?;
    let outputs = source.shielded_outputs().to_vec();
    if outputs.is_empty() {
        bail!("embedded Sapling source bundle has no outputs");
    }
    sapling_crypto::Bundle::from_parts(Vec::new(), outputs, balance, *source.authorization())
        .ok_or_else(|| anyhow!("embedded Sapling source bundle unexpectedly has no descriptions"))
        .map(Some)
}

fn synthetic_sapling_source() -> Result<
    &'static sapling_crypto::Bundle<
        sapling_crypto::bundle::Authorized,
        zcash_protocol::value::ZatBalance,
    >,
> {
    static SOURCE: LazyLock<
        std::result::Result<
            sapling_crypto::Bundle<
                sapling_crypto::bundle::Authorized,
                zcash_protocol::value::ZatBalance,
            >,
            String,
        >,
    > = LazyLock::new(|| {
        let source = include_str!("../../../fixtures/upstream/mainnet-419202.hex");
        let bytes = hex::decode(source.split_whitespace().collect::<String>())
            .map_err(|error| format!("decoding embedded Sapling source block: {error}"))?;
        let block = Block::zcash_deserialize(&bytes[..])
            .map_err(|error| format!("parsing embedded Sapling source block: {error}"))?;
        block
            .transactions
            .iter()
            .filter_map(|transaction| transaction.sapling_bundle())
            .find(|bundle| !bundle.shielded_outputs().is_empty())
            .cloned()
            .ok_or_else(|| "embedded source block has no Sapling output bundle".to_string())
    });
    SOURCE.as_ref().map_err(|error| anyhow!("{error}"))
}

fn verify_accounting_projection(
    transaction: &Transaction,
    transparent: &[Amount<NonNegative>],
    sapling: Amount<NegativeAllowed>,
    orchard: Amount<NegativeAllowed>,
    ironwood: Amount<NegativeAllowed>,
) -> Result<()> {
    let projected_outputs = transaction.outputs();
    if projected_outputs.len() != transparent.len() {
        bail!(
            "transparent output count changed from {} to {}",
            transparent.len(),
            projected_outputs.len()
        );
    }
    for (index, (actual, expected)) in projected_outputs.iter().zip(transparent).enumerate() {
        if actual.value() != *expected {
            bail!("transparent output {index} changed during construction");
        }
    }
    let projected = [
        transaction.sapling_value_balance().sapling_amount(),
        transaction.orchard_value_balance().orchard_amount(),
        transaction.ironwood_value_balance().ironwood_amount(),
    ];
    for (label, actual, expected) in [
        ("Sapling", projected[0], sapling),
        ("Orchard", projected[1], orchard),
        ("Ironwood", projected[2], ironwood),
    ] {
        if actual != expected {
            bail!("{label} value balance changed during construction");
        }
    }
    Ok(())
}

/// contextual timing normalization is deliberately operation-scoped. Global syntax,
/// supplied-height, mode, version, and embedded-branch checks precede the
/// mode-specific Zebra operation; the latter retains its own context order.
fn evaluate_timing(id: u32, payload: &[u8]) -> Result<EvaluatedRecord> {
    let input = match parse_timing(payload) {
        Ok(input) => input,
        Err(()) => return Ok(EvaluatedRecord::status(id, Outcome::Reject)),
    };
    if input.flags & !0b111 != 0 {
        return Ok(EvaluatedRecord::status(id, Outcome::Reject));
    }
    if input.has_height() && supported_height(input.height).is_none() {
        return Ok(EvaluatedRecord::status(id, Outcome::Reject));
    }
    if input.mode > 3 {
        return Ok(EvaluatedRecord::status(id, Outcome::Unsupported));
    }
    if input.version != 4 && input.version != 5 && input.version != 6 {
        return Ok(EvaluatedRecord::status(id, Outcome::Unsupported));
    }
    if input.version >= 5 && NetworkUpgrade::try_from(input.branch).is_err() {
        return Ok(EvaluatedRecord::status(id, Outcome::Reject));
    }

    match input.mode {
        0 => evaluate_lock_time(id, input),
        1 => evaluate_coinbase_expiry(id, input),
        2 => evaluate_non_coinbase_expiry(id, input),
        3 => evaluate_version_and_branch(id, input),
        _ => Ok(EvaluatedRecord::status(id, Outcome::Unsupported)),
    }
}

struct TimingInput {
    mode: u8,
    network: u8,
    flags: u8,
    height: u32,
    block_time: u32,
    version: u8,
    branch: u32,
    lock_time: u32,
    expiry: u32,
    sequences: Vec<u32>,
}

impl TimingInput {
    fn has_network(&self) -> bool {
        self.flags & 1 != 0
    }

    fn has_height(&self) -> bool {
        self.flags & 2 != 0
    }

    fn has_block_time(&self) -> bool {
        self.flags & 4 != 0
    }
}

fn parse_timing(payload: &[u8]) -> std::result::Result<TimingInput, ()> {
    let mut cursor = wire::Cursor::new(payload);
    let mode = cursor.u8().map_err(|_| ())?;
    let network = cursor.u8().map_err(|_| ())?;
    let flags = cursor.u8().map_err(|_| ())?;
    let height = cursor.u32().map_err(|_| ())?;
    let block_time = cursor.u32().map_err(|_| ())?;
    let version = cursor.u8().map_err(|_| ())?;
    let branch = cursor.u32().map_err(|_| ())?;
    let lock_time = cursor.u32().map_err(|_| ())?;
    let expiry = cursor.u32().map_err(|_| ())?;
    let count = usize::try_from(cursor.u32().map_err(|_| ())?).map_err(|_| ())?;
    if count > wire::MAX_BYTES / 4 {
        return Err(());
    }
    let mut sequences = Vec::with_capacity(count);
    for _ in 0..count {
        sequences.push(cursor.u32().map_err(|_| ())?);
    }
    cursor.finish().map_err(|_| ())?;
    Ok(TimingInput {
        mode,
        network,
        flags,
        height,
        block_time,
        version,
        branch,
        lock_time,
        expiry,
        sequences,
    })
}

fn evaluate_lock_time(id: u32, input: TimingInput) -> Result<EvaluatedRecord> {
    let lock_time = lock_time(input.lock_time)?;
    let height_supplied = input.has_height();
    let time_supplied = input.has_block_time();
    let transaction = construct_timing_transaction(
        input.version,
        input.branch,
        input.sequences,
        lock_time,
        input.expiry,
        false,
    )?;
    match transaction.lock_time() {
        None => Ok(EvaluatedRecord::accept(id, Vec::new())),
        Some(LockTime::Height(_)) if !height_supplied => {
            Ok(EvaluatedRecord::status(id, Outcome::IncompleteContext))
        }
        Some(LockTime::Time(_)) if !time_supplied => {
            Ok(EvaluatedRecord::status(id, Outcome::IncompleteContext))
        }
        Some(LockTime::Height(_)) => {
            let height = supported_height(input.height)
                .ok_or_else(|| anyhow!("checked height flag was not supported"))?;
            Ok(result_outcome(
                id,
                zebra_consensus::transaction::check::lock_time_has_passed(
                    &transaction,
                    height,
                    None::<DateTime<Utc>>,
                ),
            ))
        }
        Some(LockTime::Time(_)) => {
            let block_time = date_time(input.block_time)?;
            Ok(result_outcome(
                id,
                zebra_consensus::transaction::check::lock_time_has_passed(
                    &transaction,
                    Height::MIN,
                    Some(block_time),
                ),
            ))
        }
    }
}

fn evaluate_coinbase_expiry(id: u32, input: TimingInput) -> Result<EvaluatedRecord> {
    let (network, height) = match required_network_height(&input) {
        Ok(context) => context,
        Err(outcome) => return Ok(EvaluatedRecord::status(id, outcome)),
    };
    let transaction = construct_timing_transaction(
        input.version,
        input.branch,
        input.sequences,
        lock_time(input.lock_time)?,
        input.expiry,
        true,
    )?;
    Ok(result_outcome(
        id,
        zebra_consensus::transaction::check::coinbase_expiry_height(
            &height,
            &transaction,
            &network,
        ),
    ))
}

fn evaluate_non_coinbase_expiry(id: u32, input: TimingInput) -> Result<EvaluatedRecord> {
    let height = match required_height(&input) {
        Ok(height) => height,
        Err(outcome) => return Ok(EvaluatedRecord::status(id, outcome)),
    };
    let transaction = construct_timing_transaction(
        input.version,
        input.branch,
        input.sequences,
        lock_time(input.lock_time)?,
        input.expiry,
        false,
    )?;
    Ok(result_outcome(
        id,
        zebra_consensus::transaction::check::non_coinbase_expiry_height(&height, &transaction),
    ))
}

fn evaluate_version_and_branch(id: u32, input: TimingInput) -> Result<EvaluatedRecord> {
    let (network, height) = match required_network_height(&input) {
        Ok(context) => context,
        Err(outcome) => return Ok(EvaluatedRecord::status(id, outcome)),
    };
    if NetworkUpgrade::current(&network, height) < NetworkUpgrade::Canopy {
        return Ok(EvaluatedRecord::status(id, Outcome::Unsupported));
    }
    let transaction = construct_timing_transaction(
        input.version,
        input.branch,
        input.sequences,
        lock_time(input.lock_time)?,
        input.expiry,
        false,
    )?;
    let current_upgrade = NetworkUpgrade::current(&network, height);
    let current_branch = current_upgrade
        .branch_id()
        .ok_or_else(|| anyhow!("Canopy-or-later upgrade has no branch ID"))?
        .try_into()
        .map_err(|error| anyhow!("converting active consensus branch ID: {error}"))?;
    let valid_version = transaction.tx_version().valid_in_branch(current_branch);
    let valid_branch =
        zebra_consensus::transaction::check::consensus_branch_id(&transaction, height, &network)
            .is_ok();
    Ok(if valid_version && valid_branch {
        EvaluatedRecord::accept(id, Vec::new())
    } else {
        EvaluatedRecord::status(id, Outcome::Reject)
    })
}

/// Require timing context in the same mode-specific order as Lean:
/// supplied network, recognized network, supplied height, bounded height.
fn required_network_height(input: &TimingInput) -> std::result::Result<(Network, Height), Outcome> {
    if !input.has_network() {
        return Err(Outcome::IncompleteContext);
    }
    let Some(network) = network_from_wire(input.network) else {
        return Err(Outcome::Unsupported);
    };
    if !input.has_height() {
        return Err(Outcome::IncompleteContext);
    }
    let Some(height) = supported_height(input.height) else {
        return Err(Outcome::Reject);
    };
    Ok((network, height))
}

fn required_height(input: &TimingInput) -> std::result::Result<Height, Outcome> {
    if !input.has_height() {
        return Err(Outcome::IncompleteContext);
    }
    supported_height(input.height).ok_or(Outcome::Reject)
}

fn construct_timing_transaction(
    version: u8,
    embedded_branch: u32,
    sequences: Vec<u32>,
    lock_time: LockTime,
    expiry: u32,
    coinbase: bool,
) -> Result<Transaction> {
    let inputs = if coinbase {
        vec![Input::Coinbase {
            height: Height(1),
            data: vec![0],
            sequence: sequences.first().copied().unwrap_or(u32::MAX),
        }]
    } else {
        sequences
            .into_iter()
            .enumerate()
            .map(|(index, sequence)| {
                Ok(Input::PrevOut {
                    outpoint: OutPoint {
                        hash: [0xA5; 32].into(),
                        index: u32::try_from(index)
                            .map_err(|_| anyhow!("too many timing inputs"))?,
                    },
                    unlock_script: Script::new(&[]),
                    sequence,
                })
            })
            .collect::<Result<Vec<_>>>()?
    };
    let expiry = Height(expiry);
    match version {
        4 => Ok(Transaction::test_v4(inputs, Vec::new(), lock_time, expiry)),
        5 => {
            let upgrade = NetworkUpgrade::try_from(embedded_branch)
                .map_err(|_| anyhow!("invalid embedded consensus branch ID"))?;
            Ok(Transaction::test_v5(
                upgrade,
                inputs,
                Vec::new(),
                lock_time,
                expiry,
            ))
        }
        6 => {
            let upgrade = NetworkUpgrade::try_from(embedded_branch)
                .map_err(|_| anyhow!("invalid embedded consensus branch ID"))?;
            Ok(Transaction::test_v6(
                upgrade,
                inputs,
                Vec::new(),
                lock_time,
                expiry,
            ))
        }
        _ => bail!("unsupported timing transaction version was not filtered"),
    }
}

fn lock_time(raw: u32) -> Result<LockTime> {
    if raw < LockTime::MIN_TIMESTAMP as u32 {
        Ok(LockTime::Height(Height(raw)))
    } else {
        Ok(LockTime::Time(date_time(raw)?))
    }
}

fn date_time(raw: u32) -> Result<DateTime<Utc>> {
    DateTime::from_timestamp(i64::from(raw), 0)
        .ok_or_else(|| anyhow!("u32 timestamp could not be represented by chrono"))
}

fn result_outcome<E>(id: u32, result: std::result::Result<(), E>) -> EvaluatedRecord {
    if result.is_ok() {
        EvaluatedRecord::accept(id, Vec::new())
    } else {
        EvaluatedRecord::status(id, Outcome::Reject)
    }
}

fn network_from_wire(value: u8) -> Option<Network> {
    match value {
        0 => Some(Network::Mainnet),
        1 => Some(Network::new_default_testnet()),
        _ => None,
    }
}

fn supported_height(value: u32) -> Option<Height> {
    (value <= Height::MAX_AS_U32).then_some(Height(value))
}

#[allow(unreachable_patterns)]
fn upgrade_code(upgrade: NetworkUpgrade) -> u32 {
    match upgrade {
        NetworkUpgrade::Genesis => 0,
        NetworkUpgrade::BeforeOverwinter => 1,
        NetworkUpgrade::Overwinter => 2,
        NetworkUpgrade::Sapling => 3,
        NetworkUpgrade::Blossom => 4,
        NetworkUpgrade::Heartwood => 5,
        NetworkUpgrade::Canopy => 6,
        NetworkUpgrade::Nu5 => 7,
        NetworkUpgrade::Nu6 => 8,
        NetworkUpgrade::Nu6_1 => 9,
        NetworkUpgrade::Nu6_2 => 10,
        NetworkUpgrade::Nu6_3 => 11,
        NetworkUpgrade::Nu7 => 12,
        _ => 13,
    }
}
