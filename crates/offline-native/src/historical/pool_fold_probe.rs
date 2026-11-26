//! Direct accounting-component witness for Zebra's checked block value-pool fold.
//!
//! This binary intentionally does not validate transaction proofs, signatures, scripts,
//! ancestry, or coinbase subsidy rules. Its synthetic transactions exercise only
//! `Block::chain_value_pool_change` and final pool installation. In particular, the
//! Sprout and Orchard constructors below carry deliberately zeroed, non-semantic
//! proof bytes; the Sapling constructor copies a structural source bundle but changes
//! its balance, so it also is not a proof-valid transaction.

mod nu61_accounting_probe;


use std::{
    collections::{BTreeMap, HashMap},
    process::ExitCode,
    sync::Arc,
};

use serde::Serialize;
use zcash_primitives::transaction::TransactionData;
use zcash_protocol::{consensus::BlockHeight, value::ZatBalance};
use zebra_chain::{
    amount::{Amount, DeferredPoolBalanceChange, NegativeAllowed, NonNegative, MAX_MONEY},
    block::{Block, Header, Height},
    parameters::{Network, NetworkUpgrade},
    primitives::{x25519, Groth16Proof},
    serialization::ZcashDeserialize,
    sprout,
    transaction::{JoinSplitData, LockTime, Transaction},
    transparent::{Input, OutPoint, Output, Script, Utxo},
    value_balance::{ValueBalance, ValueBalanceError},
};

const HEIGHT: Height = Height(1);
const REVIEW_MAX_MONEY: i64 = 2_100_000_000_000_000;
const REVIEW_SUBSIDY: i64 = 156_250_000;
const REVIEW_DEFERRED: i64 = 18_750_000;
const REVIEW_DIRECT_FUNDING: i64 = 12_500_000;
const REVIEW_COINBASE_TOTAL: i64 = 1_500_000_137_499_999;
const REVIEW_SAPLING_WITHDRAWAL: i64 = 700_000_000_000_000;
const REVIEW_PARENT_TRANSPARENT: i64 = 800_000_000_000_000;
const REVIEW_FEE: i64 = 1_499_999_999_999_999;

#[derive(Serialize)]
struct ProbeOutput {
    scope: &'static str,
    cases: BTreeMap<String, bool>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    source_errors: BTreeMap<String, String>,
    semantic_inputs: BTreeMap<String, SemanticInput>,
}

#[derive(Default)]
struct Recorder {
    cases: BTreeMap<String, bool>,
    source_errors: BTreeMap<String, String>,
    semantic_inputs: BTreeMap<String, SemanticInput>,
}

impl Recorder {
    fn record(&mut self, name: impl Into<String>, recorded: CaseObservation) {
        let name = name.into();
        self.cases.insert(name.clone(), recorded.observation.accepted);
        if let Some(error) = recorded.observation.source_error {
            self.source_errors.insert(name.clone(), error);
        }
        self.semantic_inputs.insert(name, recorded.input);
    }

    fn output(self) -> ProbeOutput {
        ProbeOutput {
            scope: "synthetic-accounting-components",
            cases: self.cases,
            source_errors: self.source_errors,
            semantic_inputs: self.semantic_inputs,
        }
    }
}

struct CaseObservation {
    observation: Observation,
    input: SemanticInput,
}

struct Observation {
    accepted: bool,
    source_error: Option<String>,
}

#[derive(Serialize)]
struct SemanticInput {
    comparison_kind: &'static str,
    entrypoint: &'static str,
    observation_stage: &'static str,
    pool_sign_convention: &'static str,
    direct_guard: bool,
    supplied_context: SuppliedContext,
    supplied_state: PoolAmounts,
    #[serde(skip_serializing_if = "Option::is_none")]
    supplied_component_change: Option<PoolAmounts>,
    transactions: Vec<SemanticTransaction>,
    unchecked_synthetic_proof_bundles: Vec<&'static str>,
    zebra_synthetic_v6_transactions: Vec<&'static str>,
}

#[derive(Serialize)]
struct SuppliedContext {
    network: &'static str,
    effective_height: String,
    validator_scope: &'static str,
    supplied_utxo_values: Vec<String>,
    deferred_block_change: String,
}

#[derive(Serialize)]
struct PoolAmounts {
    transparent: String,
    sprout: String,
    sapling: String,
    orchard: String,
    deferred: String,
}

#[derive(Serialize)]
struct SemanticTransaction {
    kind: &'static str,
    format: &'static str,
    transparent_inputs: Vec<String>,
    transparent_outputs: Vec<String>,
    sprout_vpub_old: String,
    sprout_vpub_new: String,
    sapling_value_balance: String,
    orchard_value_balance: String,
}

impl Observation {
    fn accepted() -> Self {
        Self {
            accepted: true,
            source_error: None,
        }
    }

    fn source_error(stage: &'static str, error: ValueBalanceError) -> Self {
        Self {
            accepted: false,
            source_error: Some(format!("{stage}: {} ({error})", error_class(&error))),
        }
    }

    fn unexpected(detail: impl Into<String>) -> Self {
        Self {
            accepted: false,
            source_error: Some(format!("probe expectation: {}", detail.into())),
        }
    }
}

#[derive(Clone, Copy)]
enum Pool {
    Transparent,
    Sprout,
    Sapling,
    Orchard,
}

impl Pool {
    const ALL: [Self; 4] = [Self::Transparent, Self::Sprout, Self::Sapling, Self::Orchard];

    fn name(self) -> &'static str {
        match self {
            Self::Transparent => "transparent",
            Self::Sprout => "sprout",
            Self::Sapling => "sapling",
            Self::Orchard => "orchard",
        }
    }

    fn parent(self, value: i64) -> Result<ValueBalance<NonNegative>, String> {
        let value = nonnegative(value)?;
        Ok(match self {
            Self::Transparent => ValueBalance::from_transparent_amount(value),
            Self::Sprout => ValueBalance::from_sprout_amount(value),
            Self::Sapling => ValueBalance::from_sapling_amount(value),
            Self::Orchard => ValueBalance::from_orchard_amount(value),
        })
    }
}

const NATIVE_POOL_SIGN_CONVENTION: &str =
    "transaction-side values: transparent positive means input minus output; Sprout positive means vpub_new; Sapling and Orchard positive mean bundle value balance; supplied prior pools are stored-chain amounts";

fn decimal(value: i64) -> String {
    value.to_string()
}

fn pool_amounts(
    transparent: i64,
    sprout: i64,
    sapling: i64,
    orchard: i64,
    deferred: i64,
) -> PoolAmounts {
    PoolAmounts {
        transparent: decimal(transparent),
        sprout: decimal(sprout),
        sapling: decimal(sapling),
        orchard: decimal(orchard),
        deferred: decimal(deferred),
    }
}

fn pool_state(pool: Pool, value: i64) -> PoolAmounts {
    match pool {
        Pool::Transparent => pool_amounts(value, 0, 0, 0, 0),
        Pool::Sprout => pool_amounts(0, value, 0, 0, 0),
        Pool::Sapling => pool_amounts(0, 0, value, 0, 0),
        Pool::Orchard => pool_amounts(0, 0, 0, value, 0),
    }
}

fn pool_utxo_values(pool: Pool, values: &[i64]) -> Vec<i64> {
    match pool {
        Pool::Transparent => values.iter().map(|value| (*value).max(0)).collect(),
        Pool::Sprout | Pool::Sapling | Pool::Orchard => Vec::new(),
    }
}

fn semantic_transaction(
    kind: &'static str,
    format: &'static str,
    transparent_inputs: &[i64],
    transparent_outputs: &[i64],
    sprout_vpub_old: i64,
    sprout_vpub_new: i64,
    sapling_value_balance: i64,
    orchard_value_balance: i64,
) -> SemanticTransaction {
    SemanticTransaction {
        kind,
        format,
        transparent_inputs: transparent_inputs.iter().copied().map(decimal).collect(),
        transparent_outputs: transparent_outputs.iter().copied().map(decimal).collect(),
        sprout_vpub_old: decimal(sprout_vpub_old),
        sprout_vpub_new: decimal(sprout_vpub_new),
        sapling_value_balance: decimal(sapling_value_balance),
        orchard_value_balance: decimal(orchard_value_balance),
    }
}

fn block_input(
    supplied_state: PoolAmounts,
    supplied_utxo_values: &[i64],
    deferred_block_change: i64,
    transactions: Vec<SemanticTransaction>,
    unchecked_synthetic_proof_bundles: &[&'static str],
    zebra_synthetic_v6_transactions: &[&'static str],
) -> SemanticInput {
    SemanticInput {
        comparison_kind: "paired-property-witness",
        entrypoint: "Block::chain_value_pool_change",
        observation_stage: "block-pool-fold",
        pool_sign_convention: NATIVE_POOL_SIGN_CONVENTION,
        direct_guard: false,
        supplied_context: SuppliedContext {
            network: "Mainnet",
            effective_height: decimal(i64::from(HEIGHT.0)),
            validator_scope: "accounting component only; proof, signature, script, ancestry, subsidy, and historical-NU6 dispatch validation are not invoked",
            supplied_utxo_values: supplied_utxo_values.iter().copied().map(decimal).collect(),
            deferred_block_change: decimal(deferred_block_change),
        },
        supplied_state,
        supplied_component_change: None,
        transactions,
        unchecked_synthetic_proof_bundles: unchecked_synthetic_proof_bundles.to_vec(),
        zebra_synthetic_v6_transactions: zebra_synthetic_v6_transactions.to_vec(),
    }
}

fn install_input(supplied_state: PoolAmounts, supplied_component_change: PoolAmounts) -> SemanticInput {
    SemanticInput {
        comparison_kind: "paired-property-witness",
        entrypoint: "ValueBalance::add_chain_value_pool_change",
        observation_stage: "pool-installation",
        pool_sign_convention: "supplied component change is added to stored-chain pools",
        direct_guard: true,
        supplied_context: SuppliedContext {
            network: "Mainnet",
            effective_height: decimal(i64::from(HEIGHT.0)),
            validator_scope: "direct pool installation only; no block, proof, signature, script, ancestry, subsidy, or historical-NU6 dispatch validation is invoked",
            supplied_utxo_values: Vec::new(),
            deferred_block_change: decimal(0),
        },
        supplied_state,
        supplied_component_change: Some(supplied_component_change),
        transactions: Vec::new(),
        unchecked_synthetic_proof_bundles: Vec::new(),
        zebra_synthetic_v6_transactions: Vec::new(),
    }
}

fn pool_transaction(pool: Pool, value: i64) -> Result<SemanticTransaction, String> {
    match pool {
        Pool::Transparent => {
            let (input, output) = if value >= 0 {
                (value, 0)
            } else {
                (0, value.checked_abs().ok_or("transparent value cannot be represented")?)
            };
            Ok(semantic_transaction(
                "ordinary-transparent",
                "v1",
                &[input],
                &[output],
                0,
                0,
                0,
                0,
            ))
        }
        Pool::Sprout => {
            let (old, new) = if value >= 0 {
                (0, value)
            } else {
                (value.checked_abs().ok_or("Sprout value cannot be represented")?, 0)
            };
            Ok(semantic_transaction(
                "ordinary-sprout",
                "v4",
                &[],
                &[],
                old,
                new,
                0,
                0,
            ))
        }
        Pool::Sapling => Ok(semantic_transaction(
            "ordinary-sapling",
            "v6",
            &[],
            &[],
            0,
            0,
            value,
            0,
        )),
        Pool::Orchard => Ok(semantic_transaction(
            "ordinary-orchard",
            "v5",
            &[],
            &[],
            0,
            0,
            0,
            value,
        )),
    }
}

fn pool_proof_bundles(pool: Pool) -> &'static [&'static str] {
    match pool {
        Pool::Transparent => &[],
        Pool::Sprout => &["Sprout zeroed synthetic proof bytes; proof verification is not invoked"],
        Pool::Sapling => {
            &["Sapling structural source bundle with altered balance; proof verification is not invoked"]
        }
        Pool::Orchard => {
            &["Orchard fake synthetic bundle with zeroed proof/signature bytes; proof verification is not invoked"]
        }
    }
}

fn pool_synthetic_v6_transactions(pool: Pool) -> &'static [&'static str] {
    match pool {
        Pool::Sapling => &["ordinary-sapling"],
        Pool::Transparent | Pool::Sprout | Pool::Orchard => &[],
    }
}

fn main() -> ExitCode {
    let arguments = std::env::args_os().skip(1).collect::<Vec<_>>();
    match arguments.as_slice() {
        [] => emit(run()),
        [argument] if argument == std::ffi::OsStr::new("--nu61-accounting") => {
            emit(nu61_accounting_probe::run())
        }
        _ => {
            eprintln!(
                "historical-pool-fold-probe: expected no arguments or --nu61-accounting"
            );
            ExitCode::FAILURE
        }
    }
}

fn emit(output: Result<impl Serialize, String>) -> ExitCode {
    match output {
        Ok(output) => match serde_json::to_string(&output) {
            Ok(json) => {
                println!("{json}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("historical-pool-fold-probe: encoding JSON: {error}");
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            eprintln!("historical-pool-fold-probe: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<ProbeOutput, String> {
    if MAX_MONEY != REVIEW_MAX_MONEY {
        return Err(format!(
            "pinned MAX_MONEY changed: expected {REVIEW_MAX_MONEY}, got {MAX_MONEY}"
        ));
    }

    if REVIEW_COINBASE_TOTAL + REVIEW_DEFERRED != REVIEW_SUBSIDY + REVIEW_FEE {
        return Err("review counterexample claim arithmetic is inconsistent".to_string());
    }

    let mut recorder = Recorder::default();
    let sapling_source = sapling_source_bundle()?;

    recorder.record("overshoot-then-cancel", overshoot_then_cancel(&sapling_source)?);
    recorder.record("balanced-transaction-staging", balanced_transaction_staging()?);
    recorder.record("within-range-cancellation", within_range_cancellation()?);
    recorder.record("coinbase-prefix", coinbase_prefix()?);
    recorder.record("deferred-once", deferred_once()?);

    for pool in Pool::ALL {
        let name = pool.name();
        recorder.record(
            format!("{name}-max"),
            signed_boundary(
                pool,
                REVIEW_MAX_MONEY,
                REVIEW_MAX_MONEY,
                pool.parent(REVIEW_MAX_MONEY)?,
                &sapling_source,
            )?,
        );
        recorder.record(
            format!("{name}-min"),
            signed_boundary(
                pool,
                -REVIEW_MAX_MONEY,
                0,
                ValueBalance::zero(),
                &sapling_source,
            )?,
        );
        recorder.record(
            format!("{name}-above-max"),
            signed_two_transaction_boundary(
                pool,
                REVIEW_MAX_MONEY,
                1,
                REVIEW_MAX_MONEY,
                pool.parent(REVIEW_MAX_MONEY)?,
                &sapling_source,
            )?,
        );
        recorder.record(
            format!("{name}-below-min"),
            signed_two_transaction_boundary(
                pool,
                -REVIEW_MAX_MONEY,
                -1,
                0,
                ValueBalance::zero(),
                &sapling_source,
            )?,
        );
    }

    recorder.record("installed-pool-bound", installed_pool_bound()?);
    recorder.record("installed-total-bound", installed_total_bound()?);
    recorder.record("installed-boundary", installed_boundary()?);

    Ok(recorder.output())
}

/// The review counterexample uses these exact Mainnet NU6 arithmetic inputs:
///
/// ```text
/// Q + C = 1,500,000,137,499,999 + 18,750,000
///       = 156,250,000 + 1,499,999,999,999,999 = B + F
/// ```
///
/// After the coinbase and Sapling withdrawal, Zebra's transaction-pool sum has
/// transparent value `-(Q + 700,000,000,000,000)`, whose magnitude exceeds M.
/// The final transparent spend would cancel back into range, but must never run
/// as a successful block-pool fold.
fn overshoot_then_cancel(
    sapling_source: &sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>,
) -> Result<CaseObservation, String> {
    let coinbase = coinbase_with_outputs(&[
        REVIEW_COINBASE_TOTAL - REVIEW_DIRECT_FUNDING,
        REVIEW_DIRECT_FUNDING,
    ])?;
    let withdrawal = synthetic_sapling_transaction(
        sapling_source,
        REVIEW_SAPLING_WITHDRAWAL,
        &[REVIEW_SAPLING_WITHDRAWAL],
    )?;

    let parent_outpoint = OutPoint::from_usize(zebra_chain::transaction::Hash([0xA1; 32]), 0);
    let withdrawal_outpoint = OutPoint::from_usize(withdrawal.hash(), 0);
    let spend = Transaction::test_v1(
        vec![
            transparent_input(parent_outpoint),
            transparent_input(withdrawal_outpoint),
        ],
        vec![output(1)?],
        LockTime::unlocked(),
    );

    let mut utxos = fixture_utxos(&withdrawal)?;
    insert_utxo(
        &mut utxos,
        parent_outpoint,
        Utxo::new(output(REVIEW_PARENT_TRANSPARENT)?, Height(0), false),
    )?;
    insert_utxo(
        &mut utxos,
        withdrawal_outpoint,
        Utxo::new(output(REVIEW_SAPLING_WITHDRAWAL)?, HEIGHT, false),
    )?;

    let mut parent = Pool::Transparent.parent(REVIEW_PARENT_TRANSPARENT)?;
    parent.set_sapling_value_balance(Pool::Sapling.parent(REVIEW_SAPLING_WITHDRAWAL)?);

    // The deferred component is deliberately passed once to the block API, not
    // represented by any transaction or transparent coinbase output.
    observe_block(
        block(vec![coinbase, withdrawal, spend])?,
        utxos,
        DeferredPoolBalanceChange::new(signed(REVIEW_DEFERRED)?),
        parent,
        None,
        block_input(
            pool_amounts(
                REVIEW_PARENT_TRANSPARENT,
                0,
                REVIEW_SAPLING_WITHDRAWAL,
                0,
                0,
            ),
            &[REVIEW_PARENT_TRANSPARENT, REVIEW_SAPLING_WITHDRAWAL],
            REVIEW_DEFERRED,
            vec![
                semantic_transaction(
                    "coinbase",
                    "v1",
                    &[],
                    &[
                        REVIEW_COINBASE_TOTAL - REVIEW_DIRECT_FUNDING,
                        REVIEW_DIRECT_FUNDING,
                    ],
                    0,
                    0,
                    0,
                    0,
                ),
                semantic_transaction(
                    "sapling-withdrawal",
                    "v6",
                    &[],
                    &[REVIEW_SAPLING_WITHDRAWAL],
                    0,
                    0,
                    REVIEW_SAPLING_WITHDRAWAL,
                    0,
                ),
                semantic_transaction(
                    "transparent-spend",
                    "v1",
                    &[REVIEW_PARENT_TRANSPARENT, REVIEW_SAPLING_WITHDRAWAL],
                    &[1],
                    0,
                    0,
                    0,
                    0,
                ),
            ],
            &["Sapling structural source bundle with altered balance; proof verification is not invoked"],
            &["sapling-withdrawal"],
        ),
    )
}

/// Zebra first forms one complete transaction value balance, then adds that
/// contribution to the block fold. The first prefix already contains M in
/// chain signs; the balanced input-M/output-M transaction must not cross it.
fn balanced_transaction_staging() -> Result<CaseObservation, String> {
    let outpoint = OutPoint::from_usize(zebra_chain::transaction::Hash([0xB1; 32]), 0);
    let transaction = Transaction::test_v1(
        vec![transparent_input(outpoint)],
        vec![output(REVIEW_MAX_MONEY)?],
        LockTime::unlocked(),
    );
    let mut utxos = HashMap::new();
    insert_utxo(
        &mut utxos,
        outpoint,
        Utxo::new(output(REVIEW_MAX_MONEY)?, Height(0), false),
    )?;

    observe_block(
        block(vec![coinbase_with_outputs(&[REVIEW_MAX_MONEY])?, transaction])?,
        utxos,
        DeferredPoolBalanceChange::zero(),
        ValueBalance::zero(),
        None,
        block_input(
            pool_amounts(0, 0, 0, 0, 0),
            &[REVIEW_MAX_MONEY],
            0,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[REVIEW_MAX_MONEY], 0, 0, 0, 0),
                semantic_transaction(
                    "balanced-transparent",
                    "v1",
                    &[REVIEW_MAX_MONEY],
                    &[REVIEW_MAX_MONEY],
                    0,
                    0,
                    0,
                    0,
                ),
            ],
            &[],
            &[],
        ),
    )
}

fn within_range_cancellation() -> Result<CaseObservation, String> {
    let (positive, mut utxos) = transparent_effect(REVIEW_MAX_MONEY, 0xC1)?;
    let (negative, negative_utxos) = transparent_effect(-REVIEW_MAX_MONEY, 0xC2)?;
    extend_utxos(&mut utxos, negative_utxos)?;

    observe_block(
        block(vec![coinbase_with_outputs(&[0])?, positive, negative])?,
        utxos,
        DeferredPoolBalanceChange::zero(),
        ValueBalance::zero(),
        None,
        block_input(
            pool_amounts(0, 0, 0, 0, 0),
            &[REVIEW_MAX_MONEY, 0],
            0,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[0], 0, 0, 0, 0),
                semantic_transaction(
                    "positive-transparent",
                    "v1",
                    &[REVIEW_MAX_MONEY],
                    &[0],
                    0,
                    0,
                    0,
                    0,
                ),
                semantic_transaction(
                    "negative-transparent",
                    "v1",
                    &[0],
                    &[REVIEW_MAX_MONEY],
                    0,
                    0,
                    0,
                    0,
                ),
            ],
            &[],
            &[],
        ),
    )
}

/// The coinbase is the first contribution to Zebra's `try_fold`, not a special
/// post-fold adjustment. Its -M transaction-pool balance followed by -1 must
/// therefore fail the transparent signed accumulator.
fn coinbase_prefix() -> Result<CaseObservation, String> {
    let (ordinary, utxos) = transparent_effect(-1, 0xD1)?;
    observe_block(
        block(vec![coinbase_with_outputs(&[REVIEW_MAX_MONEY])?, ordinary])?,
        utxos,
        DeferredPoolBalanceChange::zero(),
        ValueBalance::zero(),
        None,
        block_input(
            pool_amounts(0, 0, 0, 0, 0),
            &[0],
            0,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[REVIEW_MAX_MONEY], 0, 0, 0, 0),
                semantic_transaction("ordinary-transparent", "v1", &[0], &[1], 0, 0, 0, 0),
            ],
            &[],
            &[],
        ),
    )
}

fn deferred_once() -> Result<CaseObservation, String> {
    let (first, mut utxos) = transparent_effect(0, 0xE1)?;
    let (second, second_utxos) = transparent_effect(0, 0xE2)?;
    extend_utxos(&mut utxos, second_utxos)?;

    observe_block(
        block(vec![coinbase_with_outputs(&[0])?, first, second])?,
        utxos,
        DeferredPoolBalanceChange::new(signed(REVIEW_DEFERRED)?),
        ValueBalance::zero(),
        Some(REVIEW_DEFERRED),
        block_input(
            pool_amounts(0, 0, 0, 0, 0),
            &[0, 0],
            REVIEW_DEFERRED,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[0], 0, 0, 0, 0),
                semantic_transaction("ordinary-transparent", "v1", &[0], &[0], 0, 0, 0, 0),
                semantic_transaction("ordinary-transparent", "v1", &[0], &[0], 0, 0, 0, 0),
            ],
            &[],
            &[],
        ),
    )
}

fn signed_boundary(
    pool: Pool,
    value: i64,
    parent_value: i64,
    parent: ValueBalance<NonNegative>,
    sapling_source: &sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>,
) -> Result<CaseObservation, String> {
    let (transaction, utxos) = pool_effect(pool, value, 0, sapling_source)?;
    let utxo_values = pool_utxo_values(pool, &[value]);
    observe_block(
        block(vec![coinbase_with_outputs(&[0])?, transaction])?,
        utxos,
        DeferredPoolBalanceChange::zero(),
        parent,
        None,
        block_input(
            pool_state(pool, parent_value),
            &utxo_values,
            0,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[0], 0, 0, 0, 0),
                pool_transaction(pool, value)?,
            ],
            pool_proof_bundles(pool),
            pool_synthetic_v6_transactions(pool),
        ),
    )
}

fn signed_two_transaction_boundary(
    pool: Pool,
    first: i64,
    second: i64,
    parent_value: i64,
    parent: ValueBalance<NonNegative>,
    sapling_source: &sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>,
) -> Result<CaseObservation, String> {
    let (first_transaction, mut utxos) = pool_effect(pool, first, 1, sapling_source)?;
    let (second_transaction, second_utxos) = pool_effect(pool, second, 2, sapling_source)?;
    extend_utxos(&mut utxos, second_utxos)?;
    let utxo_values = pool_utxo_values(pool, &[first, second]);

    observe_block(
        block(vec![
            coinbase_with_outputs(&[0])?,
            first_transaction,
            second_transaction,
        ])?,
        utxos,
        DeferredPoolBalanceChange::zero(),
        parent,
        None,
        block_input(
            pool_state(pool, parent_value),
            &utxo_values,
            0,
            vec![
                semantic_transaction("coinbase", "v1", &[], &[0], 0, 0, 0, 0),
                pool_transaction(pool, first)?,
                pool_transaction(pool, second)?,
            ],
            pool_proof_bundles(pool),
            pool_synthetic_v6_transactions(pool),
        ),
    )
}

fn pool_effect(
    pool: Pool,
    value: i64,
    seed: u64,
    sapling_source: &sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>,
) -> Result<(Transaction, HashMap<OutPoint, Utxo>), String> {
    match pool {
        Pool::Transparent => transparent_effect(value, 0xF0_u8.wrapping_add(seed as u8)),
        Pool::Sprout => Ok((sprout_effect(value, seed)?, HashMap::new())),
        Pool::Sapling => {
            let transaction = synthetic_sapling_transaction(sapling_source, value, &[])?;
            let utxos = fixture_utxos(&transaction)?;
            Ok((transaction, utxos))
        }
        Pool::Orchard => Ok((orchard_effect(value, seed)?, HashMap::new())),
    }
}

fn installed_pool_bound() -> Result<CaseObservation, String> {
    observe_install(
        Pool::Transparent.parent(REVIEW_MAX_MONEY)?,
        ValueBalance::from_transparent_amount(signed(1)?),
        install_input(
            pool_amounts(REVIEW_MAX_MONEY, 0, 0, 0, 0),
            pool_amounts(1, 0, 0, 0, 0),
        ),
    )
}

fn installed_total_bound() -> Result<CaseObservation, String> {
    observe_install(
        Pool::Transparent.parent(REVIEW_MAX_MONEY)?,
        ValueBalance::from_sprout_amount(signed(1)?),
        install_input(
            pool_amounts(REVIEW_MAX_MONEY, 0, 0, 0, 0),
            pool_amounts(0, 1, 0, 0, 0),
        ),
    )
}

fn installed_boundary() -> Result<CaseObservation, String> {
    observe_install(
        Pool::Transparent.parent(REVIEW_MAX_MONEY - 1)?,
        ValueBalance::from_sprout_amount(signed(1)?),
        install_input(
            pool_amounts(REVIEW_MAX_MONEY - 1, 0, 0, 0, 0),
            pool_amounts(0, 1, 0, 0, 0),
        ),
    )
}

fn observe_block(
    block: Block,
    utxos: HashMap<OutPoint, Utxo>,
    deferred: DeferredPoolBalanceChange,
    previous: ValueBalance<NonNegative>,
    expected_deferred: Option<i64>,
    input: SemanticInput,
) -> Result<CaseObservation, String> {
    let change = match block.chain_value_pool_change(&utxos, deferred, &Network::Mainnet, previous) {
        Ok(change) => change,
        Err(error) => {
            return Ok(CaseObservation {
                observation: Observation::source_error("Block::chain_value_pool_change", error),
                input,
            });
        }
    };

    if let Some(expected) = expected_deferred {
        let actual = change.deferred_amount().zatoshis();
        if actual != expected {
            return Ok(CaseObservation {
                observation: Observation::unexpected(format!(
                    "deferred change is {actual}, expected one contribution of {expected}"
                )),
                input,
            });
        }
    }

    match previous.add_chain_value_pool_change(change) {
        Ok(installed) => {
            if let Some(expected) = expected_deferred {
                let actual = installed.deferred_amount().zatoshis();
                if actual != expected {
                    return Ok(CaseObservation {
                        observation: Observation::unexpected(format!(
                            "installed deferred pool is {actual}, expected {expected}"
                        )),
                        input,
                    });
                }
            }
            Ok(CaseObservation {
                observation: Observation::accepted(),
                input,
            })
        }
        Err(error) => Ok(CaseObservation {
            observation: Observation::source_error("ValueBalance::add_chain_value_pool_change", error),
            input,
        }),
    }
}

fn observe_install(
    previous: ValueBalance<NonNegative>,
    change: ValueBalance<NegativeAllowed>,
    input: SemanticInput,
) -> Result<CaseObservation, String> {
    match previous.add_chain_value_pool_change(change) {
        Ok(_) => Ok(CaseObservation {
            observation: Observation::accepted(),
            input,
        }),
        Err(error) => Ok(CaseObservation {
            observation: Observation::source_error(
                "ValueBalance::add_chain_value_pool_change",
                error,
            ),
            input,
        }),
    }
}

fn block(transactions: Vec<Transaction>) -> Result<Block, String> {
    let header = Header::zcash_deserialize(&zebra_test::vectors::DUMMY_HEADER[..])
        .map_err(|error| format!("constructing synthetic block header: {error}"))?;
    Ok(Block {
        header: Arc::new(header),
        transactions: transactions.into_iter().map(Arc::new).collect(),
    })
}

fn coinbase_with_outputs(values: &[i64]) -> Result<Transaction, String> {
    let outputs = values.iter().copied().map(output).collect::<Result<Vec<_>, _>>()?;
    Ok(Transaction::test_v1(
        vec![Input::Coinbase {
            height: HEIGHT,
            data: vec![0],
            sequence: u32::MAX,
        }],
        outputs,
        LockTime::unlocked(),
    ))
}

fn transparent_effect(
    value: i64,
    discriminator: u8,
) -> Result<(Transaction, HashMap<OutPoint, Utxo>), String> {
    let outpoint = OutPoint::from_usize(zebra_chain::transaction::Hash([discriminator; 32]), 0);
    let (input_value, output_value) = if value >= 0 {
        (value, 0)
    } else {
        (0, value.checked_abs().ok_or("transparent value cannot be represented")?)
    };
    let transaction = Transaction::test_v1(
        vec![transparent_input(outpoint)],
        vec![output(output_value)?],
        LockTime::unlocked(),
    );
    let mut utxos = HashMap::new();
    insert_utxo(
        &mut utxos,
        outpoint,
        Utxo::new(output(input_value)?, Height(0), false),
    )?;
    Ok((transaction, utxos))
}

fn sprout_effect(value: i64, seed: u64) -> Result<Transaction, String> {
    let (vpub_old, vpub_new) = if value >= 0 {
        (0, value)
    } else {
        (value.checked_abs().ok_or("Sprout value cannot be represented")?, 0)
    };
    let mac = sprout::note::Mac::from([seed as u8; 32]);
    let joinsplit = sprout::JoinSplit {
        vpub_old: nonnegative(vpub_old)?,
        vpub_new: nonnegative(vpub_new)?,
        anchor: sprout::tree::Root::default(),
        nullifiers: [
            sprout::note::Nullifier([(seed as u8).wrapping_add(1); 32].into()),
            sprout::note::Nullifier([(seed as u8).wrapping_add(2); 32].into()),
        ],
        commitments: [sprout::commitment::NoteCommitment::from([seed as u8; 32]); 2],
        ephemeral_key: x25519::PublicKey::from([0u8; 32]),
        random_seed: sprout::RandomSeed::from([seed as u8; 32]),
        vmacs: [mac.clone(), mac],
        // These all-zero bytes are intentionally non-semantic dummy proof bytes.
        // This accounting component never dispatches the Sprout verifier.
        zkproof: Groth16Proof::from([0u8; 192]),
        enc_ciphertexts: [sprout::note::EncryptedNote([0u8; 601]); 2],
    };
    Ok(Transaction::test_v4_with_joinsplit_data(Some(
        &JoinSplitData {
            first: joinsplit,
            rest: Vec::new(),
            pub_key: [0u8; 32].into(),
            sig: [0u8; 64].into(),
        },
    )))
}

fn sapling_source_bundle(
) -> Result<sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>, String> {
    let block = Block::zcash_deserialize(&zebra_test::vectors::BLOCK_MAINNET_419202_BYTES[..])
        .map_err(|error| format!("parsing pinned Sapling source block: {error}"))?;
    block
        .transactions
        .iter()
        .filter_map(|transaction| transaction.sapling_bundle())
        .find(|bundle| !bundle.shielded_outputs().is_empty())
        .cloned()
        .ok_or_else(|| "pinned Sapling source block has no output bundle".to_string())
}

fn synthetic_sapling_transaction(
    sapling_source: &sapling_crypto::Bundle<sapling_crypto::bundle::Authorized, ZatBalance>,
    value: i64,
    transparent_outputs: &[i64],
) -> Result<Transaction, String> {
    let amount = signed(value)?;
    let balance = ZatBalance::from_i64(amount.zatoshis())
        .map_err(|error| format!("constructing Sapling balance: {error}"))?;
    let outputs = sapling_source.shielded_outputs().to_vec();
    if outputs.is_empty() {
        return Err("pinned Sapling source bundle unexpectedly has no outputs".to_string());
    }
    let sapling_bundle = sapling_crypto::Bundle::from_parts(
        Vec::new(),
        outputs,
        balance,
        *sapling_source.authorization(),
    )
    .ok_or_else(|| "constructing synthetic Sapling bundle produced no descriptions".to_string())?;

    let transparent_outputs = transparent_outputs
        .iter()
        .copied()
        .map(output)
        .collect::<Result<Vec<_>, _>>()?;
    let base = Transaction::test_v6(
        NetworkUpgrade::Nu6_3,
        Vec::new(),
        transparent_outputs,
        LockTime::unlocked(),
        Height::MIN,
    );
    let branch = NetworkUpgrade::Nu6_3
        .branch_id()
        .ok_or_else(|| "NU6.3 lacks a consensus branch ID".to_string())?
        .try_into()
        .map_err(|error| format!("converting NU6.3 branch ID: {error}"))?;
    let data = TransactionData::from_parts_v6(
        branch,
        0,
        BlockHeight::from_u32(0),
        base.transparent_bundle().cloned(),
        Some(sapling_bundle),
        None,
        None,
    );
    let transaction = data
        .freeze()
        .map_err(|error| format!("freezing synthetic Sapling transaction: {error}"))?;
    let mut bytes = Vec::new();
    transaction
        .write(&mut bytes)
        .map_err(|error| format!("serializing synthetic Sapling transaction: {error}"))?;
    let transaction = Transaction::zcash_deserialize(&bytes[..])
        .map_err(|error| format!("parsing synthetic Sapling transaction through Zebra: {error}"))?;
    if !transaction.has_sapling_shielded_data() {
        return Err("synthetic Sapling transaction lost its bundle".to_string());
    }
    if transaction.sapling_value_balance().sapling_amount() != amount {
        return Err("synthetic Sapling transaction changed its value balance".to_string());
    }
    Ok(transaction)
}

fn orchard_effect(value: i64, seed: u64) -> Result<Transaction, String> {
    let amount = signed(value)?;
    let balance = ZatBalance::from_i64(amount.zatoshis())
        .map_err(|error| format!("constructing Orchard balance: {error}"))?;
    // Zebra's public accounting fixture builder uses canonical structural fields
    // but deliberately zeroed proof and signature bytes. They are not evidence of
    // proof validity and this probe does not invoke the Orchard verifier.
    let bundle = zebra_chain::transaction::arbitrary::fake_orchard_bundle(
        orchard::bundle::Flags::ENABLED,
        balance,
        1,
        0x0A11_CE00_u64.wrapping_add(seed),
        orchard::bundle::BundleVersion::orchard_insecure_v1(),
    );
    let transaction = Transaction::test_v5_with_orchard(
        NetworkUpgrade::Nu5,
        Vec::new(),
        Vec::new(),
        LockTime::unlocked(),
        Height::MIN,
        Some(bundle),
    );
    if transaction.orchard_value_balance().orchard_amount() != amount {
        return Err("synthetic Orchard transaction changed its value balance".to_string());
    }
    Ok(transaction)
}

fn fixture_utxos(transaction: &Transaction) -> Result<HashMap<OutPoint, Utxo>, String> {
    let mut utxos = HashMap::new();
    for input in transaction.inputs() {
        if let Input::PrevOut { outpoint, .. } = input {
            insert_utxo(
                &mut utxos,
                outpoint,
                Utxo::new(output(0)?, Height(0), false),
            )?;
        }
    }
    Ok(utxos)
}

fn extend_utxos(
    destination: &mut HashMap<OutPoint, Utxo>,
    source: HashMap<OutPoint, Utxo>,
) -> Result<(), String> {
    for (outpoint, utxo) in source {
        insert_utxo(destination, outpoint, utxo)?;
    }
    Ok(())
}

fn insert_utxo(
    utxos: &mut HashMap<OutPoint, Utxo>,
    outpoint: OutPoint,
    utxo: Utxo,
) -> Result<(), String> {
    if let Some(existing) = utxos.insert(outpoint, utxo.clone()) {
        if existing != utxo {
            return Err(format!("conflicting synthetic UTXO for {outpoint:?}"));
        }
    }
    Ok(())
}

fn transparent_input(outpoint: OutPoint) -> Input {
    Input::PrevOut {
        outpoint,
        unlock_script: Script::new(&[]),
        sequence: u32::MAX,
    }
}

fn output(value: i64) -> Result<Output, String> {
    Ok(Output::new(nonnegative(value)?, Script::new(&[])))
}

fn signed(value: i64) -> Result<Amount<NegativeAllowed>, String> {
    Amount::try_from(value).map_err(|error| format!("constructing signed amount {value}: {error}"))
}

fn nonnegative(value: i64) -> Result<Amount<NonNegative>, String> {
    Amount::try_from(value)
        .map_err(|error| format!("constructing non-negative amount {value}: {error}"))
}

fn error_class(error: &ValueBalanceError) -> &'static str {
    match error {
        ValueBalanceError::Transparent(_) => "transparent",
        ValueBalanceError::Sprout(_) => "sprout",
        ValueBalanceError::Sapling(_) => "sapling",
        ValueBalanceError::Orchard(_) => "orchard",
        ValueBalanceError::Deferred(_) => "deferred",
        ValueBalanceError::Ironwood(_) => "ironwood",
        ValueBalanceError::Nsm(_) => "nsm",
        ValueBalanceError::Total(_) => "total",
        ValueBalanceError::Unparsable => "unparsable",
    }
}
