//! Native characterization of NU6.1 deferred-pool accounting.
//!
//! This probe deliberately uses Zebra's public selector and validation APIs. The
//! state helper is `pub(crate)`, so its exact call sequence is reconstructed from
//! `zebra-state/src/service/finalized_state.rs:517-531` and compared with the
//! public `subsidy_is_valid` result. The two state commit routes cited in the JSON
//! both pass that result to `Block::chain_value_pool_change` before one final
//! `ValueBalance::add_chain_value_pool_change` installation.

use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

use serde::Serialize;
use zebra_chain::{
    amount::{Amount, DeferredPoolBalanceChange, NegativeAllowed, NonNegative, MAX_MONEY},
    block::{Block, Header, Height},
    parameters::{
        subsidy::{
            block_subsidy_with_parent_pools, funding_stream_address, funding_stream_values,
            miner_fees_are_valid, subsidy_is_valid, FundingStreamReceiver,
        },
        testnet::{
            ConfiguredActivationHeights, ConfiguredFundingStreamRecipient,
            ConfiguredFundingStreams, ConfiguredLockboxDisbursement, Parameters,
        },
        Network, NetworkUpgrade,
    },
    serialization::ZcashDeserialize,
    transaction::{LockTime, Transaction},
    transparent::{Input, OutPoint, Output, Script, Utxo},
    value_balance::{ValueBalance, ValueBalanceError},
};

// A 48-block post-Blossom interval gives a nonzero funding address period.
// Blossom starts at 1 with no slow-start shift: ((H - 1) + 2) / 48.
const SYNTHETIC_NU6_1_HEIGHT: Height = Height(26 * 48 - 1);
const ZERO_SUBSIDY_NU6_1_HEIGHT: Height = Height(31 * 48 - 1);

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Nu61AccountingProbe {
    schema_version: u32,
    scope: &'static str,
    native_anchors: NativeAnchors,
    cases: BTreeMap<String, AccountingCase>,
    public_networks: BTreeMap<String, PublicNetworkObservation>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct NativeAnchors {
    subsidy_validation: &'static str,
    miner_fee_validation: &'static str,
    deferred_state_calculation: &'static str,
    non_finalized_commit: &'static str,
    finalized_checkpoint_commit: &'static str,
    finalized_contextual_commit: &'static str,
    block_pool_fold: &'static str,
    pool_installation: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AccountingCase {
    stage: &'static str,
    typed_inputs: TypedInputs,
    construction: BTreeMap<String, StageResult>,
    preconditions: BTreeMap<String, StageResult>,
    native_votes: BTreeMap<String, StageResult>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct TypedInputs {
    network: &'static str,
    height: String,
    parent_pools: PoolAmounts,
    coinbase_transparent_coordinate: String,
    non_coinbase_fee_input: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PoolAmounts {
    transparent: String,
    sprout: String,
    sapling: String,
    orchard: String,
    deferred: String,
    ironwood: String,
    nsm: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct StageResult {
    stage: &'static str,
    source: &'static str,
    result: ObservedResult,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
#[serde(tag = "outcome")]
enum ObservedResult {
    Ok { observed: BTreeMap<String, String> },
    Error { error: String },
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PublicNetworkObservation {
    nu6_activation: String,
    nu61_activation: String,
    pre_activation_deferred_segments: Vec<AccrualSegment>,
    pre_activation_reserve: String,
    lockbox_total: String,
    reserve_matches_lockbox_total: bool,
    fixed_lockbox_outputs: Vec<LockboxOutput>,
    fixed_script_value_multiplicity: BTreeMap<String, u32>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AccrualSegment {
    start_inclusive: String,
    end_exclusive: String,
    deferred_contribution_per_block: String,
    reserve_after_segment: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct LockboxOutput {
    address: String,
    script_pub_key: String,
    value: String,
}

struct SyntheticCase {
    network: Network,
    height: Height,
    parent: ValueBalance<NonNegative>,
    coinbase_coordinate: Amount<NonNegative>,
    fee_input: Amount<NonNegative>,
    label: &'static str,
}

pub(crate) fn run() -> Result<Nu61AccountingProbe, String> {
    let mut cases = BTreeMap::new();

    let discriminating_network = configured_network(SYNTHETIC_NU6_1_HEIGHT, &[1; 10])?;
    cases.insert(
        "predecessor-below-payout-but-final-nonnegative".to_string(),
        observe_case(SyntheticCase {
            network: discriminating_network.clone(),
            height: SYNTHETIC_NU6_1_HEIGHT,
            parent: parent_pools(18, 9)?,
            coinbase_coordinate: nonnegative(18)?,
            fee_input: Amount::zero(),
            label: "D=9, L=10, actual deferred contribution=1",
        })?,
    );
    cases.insert(
        "predecessor-equals-payout".to_string(),
        observe_case(SyntheticCase {
            network: discriminating_network.clone(),
            height: SYNTHETIC_NU6_1_HEIGHT,
            parent: parent_pools(18, 10)?,
            coinbase_coordinate: nonnegative(18)?,
            fee_input: Amount::zero(),
            label: "D=L=10 with actual deferred contribution=1",
        })?,
    );
    cases.insert(
        "final-deferred-underflow".to_string(),
        observe_case(SyntheticCase {
            network: discriminating_network,
            height: SYNTHETIC_NU6_1_HEIGHT,
            parent: parent_pools(18, 8)?,
            coinbase_coordinate: nonnegative(18)?,
            fee_input: Amount::zero(),
            label: "D=8, L=10, actual deferred contribution=1",
        })?,
    );

    let checked_order_network = configured_network(SYNTHETIC_NU6_1_HEIGHT, &[1, 1])?;
    cases.insert(
        "checked-order-max-coordinate".to_string(),
        observe_case(SyntheticCase {
            network: checked_order_network,
            height: SYNTHETIC_NU6_1_HEIGHT,
            parent: parent_pools(0, 2)?,
            coinbase_coordinate: nonnegative(MAX_MONEY)?,
            fee_input: nonnegative(MAX_MONEY - 10)?,
            label: "Q=MAX, actual deferred contribution=1, actual payout=2",
        })?,
    );

    let zero_subsidy_network = configured_network(ZERO_SUBSIDY_NU6_1_HEIGHT, &[1, 1])?;
    cases.insert(
        "zero-subsidy-fixed-payout".to_string(),
        observe_case(SyntheticCase {
            network: zero_subsidy_network,
            height: ZERO_SUBSIDY_NU6_1_HEIGHT,
            parent: parent_pools(2, 2)?,
            coinbase_coordinate: nonnegative(2)?,
            fee_input: Amount::zero(),
            label: "scheduled subsidy reaches zero but configured activation payout remains",
        })?,
    );

    let mut public_networks = BTreeMap::new();
    public_networks.insert(
        "mainnet".to_string(),
        observe_public_network(&Network::Mainnet)?,
    );
    public_networks.insert(
        "default-testnet".to_string(),
        observe_public_network(&Network::new_default_testnet())?,
    );

    Ok(Nu61AccountingProbe {
        schema_version: 1,
        scope: "native-nu61-accounting-characterization",
        native_anchors: NativeAnchors {
            subsidy_validation: "zebra-chain/src/parameters/network/subsidy/check.rs:51-202",
            miner_fee_validation: "zebra-chain/src/parameters/network/subsidy/check.rs:208-279",
            deferred_state_calculation: "zebra-state/src/service/finalized_state.rs:517-531",
            non_finalized_commit: "zebra-state/src/service/non_finalized_state.rs:750-767",
            finalized_checkpoint_commit: "zebra-state/src/service/finalized_state.rs:366-385",
            finalized_contextual_commit: "zebra-state/src/service/finalized_state.rs:393-412",
            block_pool_fold: "zebra-chain/src/block.rs:280-294,301-371",
            pool_installation: "zebra-chain/src/value_balance.rs:358-383",
        },
        cases,
        public_networks,
    })
}

fn observe_case(case: SyntheticCase) -> Result<AccountingCase, String> {
    let subsidy = block_subsidy_with_parent_pools(case.height, &case.network, case.parent)
        .map_err(|error| format!("{}: selecting block subsidy: {error}", case.label))?;
    let (contribution, lockbox_total, state_change) =
        reconstructed_state_deferred_change(case.height, &case.network, case.parent)?;
    let (block, utxos) = block_with_actual_obligations(
        case.height,
        &case.network,
        subsidy,
        case.coinbase_coordinate,
        case.fee_input,
    )?;
    let fees = block
        .transaction_fees(&utxos)
        .map_err(|error| format!("{}: calculating actual transaction fees: {error}", case.label))?;
    let subsidy_plus_fees = amount_sum(subsidy, fees)
        .map_err(|error| format!("{}: adding subsidy and fees: {error}", case.label))?;


    let mut construction = BTreeMap::new();
    construction.insert(
        "selector".to_string(),
        ok_stage(
            "construction",
            "zebra-chain/src/parameters/network/subsidy.rs:862-886",
            [
                ("blockSubsidy", decimal(subsidy.zatoshis())),
                ("deferredContribution", decimal(contribution.zatoshis())),
                ("lockboxTotal", decimal(lockbox_total.zatoshis())),
                ("reconstructedStateDelta", decimal(state_change.value().zatoshis())),
                ("actualBlockFees", decimal(fees.zatoshis())),
                ("actualSubsidyPlusFees", decimal(subsidy_plus_fees.zatoshis())),
            ],
        ),
    );
    construction.insert(
        "block".to_string(),
        ok_stage(
            "construction",
            "zebra-chain/src/parameters/network/subsidy/check.rs:65-201",
            [
                (
                    "coinbaseOutputCount",
                    block.transactions[0].outputs().len().to_string(),
                ),
                (
                    "coinbaseTransparentCoordinate",
                    decimal(case.coinbase_coordinate.zatoshis()),
                ),
                ("label", case.label.to_string()),
            ],
        ),
    );

    let mut preconditions = BTreeMap::new();
    let predecessor_deferred = case.parent.deferred_amount();
    let discriminating_domain = predecessor_deferred < lockbox_total
        && lockbox_total
            <= amount_sum(predecessor_deferred, contribution)
                .map_err(|error| format!("{}: comparing predecessor domain: {error}", case.label))?;
    preconditions.insert(
        "predecessor-and-payout".to_string(),
        ok_stage(
            "precondition",
            "typed parent pool plus Network::lockbox_disbursement_total_amount",
            [
                ("parentDeferred", decimal(predecessor_deferred.zatoshis())),
                ("payout", decimal(lockbox_total.zatoshis())),
                ("contribution", decimal(contribution.zatoshis())),
                (
                    "parentLessThanPayout",
                    (predecessor_deferred < lockbox_total).to_string(),
                ),
                ("discriminatingDomain", discriminating_domain.to_string()),
            ],
        ),
    );
    preconditions.insert(
        "checked-evaluation-order".to_string(),
        checked_order_stage(case.coinbase_coordinate, contribution, lockbox_total, state_change),
    );

    let mut native_votes = BTreeMap::new();
    let subsidy_result = subsidy_is_valid(&block, &case.network, subsidy);
    let subsidy_change = match subsidy_result {
        Ok(change) => {
            if change != state_change {
                return Err(format!(
                    "{}: subsidy_is_valid deferred change {} differs from state helper reconstruction {}",
                    case.label,
                    change.value().zatoshis(),
                    state_change.value().zatoshis()
                ));
            }

            native_votes.insert(
                "subsidy-is-valid".to_string(),
                ok_stage(
                    "native-vote",
                    "zebra-chain/src/parameters/network/subsidy/check.rs:51-202",
                    [("deferredPoolBalanceChange", decimal(change.value().zatoshis()))],
                ),
            );
            native_votes.insert(
                "state-and-subsidy-agree".to_string(),
                ok_stage(
                    "native-vote",
                    "zebra-state/src/service/finalized_state.rs:517-531 compared to subsidy_is_valid",
                    [
                        (
                            "equal",
                            (change == state_change).to_string(),
                        ),
                        ("state", decimal(state_change.value().zatoshis())),
                        ("subsidy", decimal(change.value().zatoshis())),
                    ],
                ),
            );
            change
        }
        Err(error) => {
            native_votes.insert(
                "subsidy-is-valid".to_string(),
                error_stage(
                    "native-vote",
                    "zebra-chain/src/parameters/network/subsidy/check.rs:51-202",
                    error,
                ),
            );
            return Ok(AccountingCase {
                stage: "native-accounting",
                typed_inputs: typed_inputs(&case),
                construction,
                preconditions,
                native_votes,
            });
        }
    };

    let coinbase = block
        .transactions
        .first()
        .ok_or_else(|| format!("{}: constructed block has no coinbase", case.label))?;
    match miner_fees_are_valid(
        coinbase,
        case.height,
        fees,
        subsidy,
        subsidy_change,
        &case.network,
    ) {
        Ok(()) => {
            native_votes.insert(
                "miner-fees-are-valid".to_string(),
                ok_stage(
                    "native-vote",
                    "zebra-chain/src/parameters/network/subsidy/check.rs:208-279",
                    [("validated", "true".to_string())],
                ),
            );
        }
        Err(error) => {
            native_votes.insert(
                "miner-fees-are-valid".to_string(),
                error_stage(
                    "native-vote",
                    "zebra-chain/src/parameters/network/subsidy/check.rs:208-279",
                    error,
                ),
            );
        }
    }

    match block.chain_value_pool_change(&utxos, state_change, &case.network, case.parent) {
        Ok(change) => {
            native_votes.insert(
                "block-chain-value-pool-change".to_string(),
                ok_stage(
                    "native-vote",
                    "zebra-chain/src/block.rs:280-294,301-371",
                    pool_entries("change", change),
                ),
            );
            match case.parent.add_chain_value_pool_change(change) {
                Ok(installed) => {
                    native_votes.insert(
                        "value-balance-install".to_string(),
                        ok_stage(
                            "native-vote",
                            "zebra-chain/src/value_balance.rs:358-383",
                            pool_entries("installed", installed),
                        ),
                    );
                }
                Err(error) => {
                    native_votes.insert(
                        "value-balance-install".to_string(),
                        value_balance_error_stage(
                            "native-vote",
                            "zebra-chain/src/value_balance.rs:358-383",
                            error,
                        ),
                    );
                }
            }
        }
        Err(error) => {
            native_votes.insert(
                "block-chain-value-pool-change".to_string(),
                value_balance_error_stage(
                    "native-vote",
                    "zebra-chain/src/block.rs:280-294,301-371",
                    error,
                ),
            );
        }
    }

    Ok(AccountingCase {
        stage: "native-accounting",
        typed_inputs: typed_inputs(&case),
        construction,
        preconditions,
        native_votes,
    })
}

/// This is the literal selector sequence in Zebra's private state helper, not a
/// source-rule implementation. The private helper's result is later consumed by
/// the two commit paths recorded in `NativeAnchors`.
fn reconstructed_state_deferred_change(
    height: Height,
    network: &Network,
    parent: ValueBalance<NonNegative>,
) -> Result<
    (
        Amount<NonNegative>,
        Amount<NonNegative>,
        DeferredPoolBalanceChange,
    ),
    String,
> {
    let subsidy = block_subsidy_with_parent_pools(height, network, parent)
        .map_err(|error| format!("selecting parent-dependent subsidy: {error}"))?;
    let contribution = funding_stream_values(height, network, subsidy)
        .map_err(|error| format!("selecting funding stream values: {error}"))?
        .remove(&FundingStreamReceiver::Deferred)
        .unwrap_or_default();
    let lockbox_total = network.lockbox_disbursement_total_amount(height);
    let change = contribution
        .checked_sub(lockbox_total)
        .map(DeferredPoolBalanceChange::new)
        .ok_or_else(|| "state helper's checked deferred subtraction underflowed".to_string())?;

    Ok((contribution, lockbox_total, change))
}

fn configured_network(nu61_height: Height, lockbox_values: &[i64]) -> Result<Network, String> {
    let public_testnet = Network::new_default_testnet();
    let public_activation = NetworkUpgrade::Nu6_1
        .activation_height(&public_testnet)
        .ok_or_else(|| "default Testnet has no NU6.1 activation".to_string())?;
    let source_addresses = public_testnet.lockbox_disbursements(public_activation);
    if lockbox_values.len() > source_addresses.len() {
        return Err("not enough public Testnet lockbox addresses for synthetic case".to_string());
    }

    let lockbox_disbursements = source_addresses
        .into_iter()
        .zip(lockbox_values.iter().copied())
        .map(|((address, _), value)| {
            Ok(ConfiguredLockboxDisbursement {
                address: address.to_string(),
                amount: nonnegative(value)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;

    let activations = ConfiguredActivationHeights {
        before_overwinter: Some(1),
        overwinter: Some(1),
        sapling: Some(1),
        blossom: Some(1),
        heartwood: Some(1),
        canopy: Some(1),
        nu5: Some(1),
        nu6: Some(1),
        nu6_1: Some(nu61_height.0),
        ..Default::default()
    };
    let deferred_only_stream = ConfiguredFundingStreams {
        height_range: Some(nu61_height..Height(nu61_height.0 + 1)),
        recipients: Some(vec![ConfiguredFundingStreamRecipient {
            receiver: FundingStreamReceiver::Deferred,
            numerator: 12,
            addresses: None,
        }]),
    };

    Parameters::build()
        .with_network_name("Nu61Accounting")
        .map_err(|error| format!("naming synthetic network: {error}"))?
        .with_activation_heights(activations)
        .map_err(|error| format!("configuring synthetic activations: {error}"))?
        .with_slow_start_interval(Height(1))
        .with_halving_interval(24)
        .map_err(|error| format!("configuring synthetic halving interval: {error}"))?
        .with_funding_streams(vec![deferred_only_stream])
        .with_lockbox_disbursements(lockbox_disbursements)
        .to_network()
        .map_err(|error| format!("building synthetic network: {error}"))
}

fn block_with_actual_obligations(
    height: Height,
    network: &Network,
    subsidy: Amount<NonNegative>,
    coinbase_coordinate: Amount<NonNegative>,
    fee_input: Amount<NonNegative>,
) -> Result<(Block, HashMap<OutPoint, Utxo>), String> {
    let mut outputs = actual_required_outputs(height, network, subsidy)?;
    let required_total = outputs
        .iter()
        .map(Output::value)
        .sum::<Result<Amount<NonNegative>, _>>()
        .map_err(|error| format!("summing actual required outputs: {error}"))?;
    let miner_output = (coinbase_coordinate - required_total)
        .map_err(|error| format!("coinbase coordinate below actual obligations: {error}"))?;
    if !miner_output.is_zero() {
        outputs.push(Output::new(miner_output, Script::new(&[])));
    }

    let coinbase = Transaction::test_v1(
        vec![Input::Coinbase {
            height,
            data: vec![0],
            sequence: u32::MAX,
        }],
        outputs,
        LockTime::unlocked(),
    );
    let mut transactions = vec![coinbase];
    let mut utxos = HashMap::new();
    if !fee_input.is_zero() {
        let outpoint = OutPoint::from_usize(zebra_chain::transaction::Hash([0x61; 32]), 0);
        transactions.push(Transaction::test_v1(
            vec![Input::PrevOut {
                outpoint,
                unlock_script: Script::new(&[]),
                sequence: u32::MAX,
            }],
            Vec::new(),
            LockTime::unlocked(),
        ));
        utxos.insert(
            outpoint,
            Utxo::new(
                Output::new(fee_input, Script::new(&[])),
                Height::MIN,
                false,
            ),
        );
    }

    let header = Header::zcash_deserialize(&zebra_test::vectors::DUMMY_HEADER[..])
        .map_err(|error| format!("constructing synthetic accounting header: {error}"))?;
    Ok((
        Block {
            header: Arc::new(header),
            transactions: transactions.into_iter().map(Arc::new).collect(),
        },
        utxos,
    ))
}
fn actual_required_outputs(
    height: Height,
    network: &Network,
    subsidy: Amount<NonNegative>,
) -> Result<Vec<Output>, String> {
    let funding_streams = funding_stream_values(height, network, subsidy)
        .map_err(|error| format!("selecting actual funding outputs: {error}"))?;
    let lockbox_disbursements = network.lockbox_disbursements(height);
    let mut outputs =
        Vec::with_capacity(funding_streams.len() + lockbox_disbursements.len());
    for (receiver, amount) in funding_streams {
        if receiver == FundingStreamReceiver::Deferred {
            continue;
        }
        let address = funding_stream_address(height, network, receiver)
            .ok_or_else(|| format!("no actual funding address for {receiver:?}"))?;
        outputs.push(Output::new(amount, address.script()));
    }
    outputs.extend(
        lockbox_disbursements
            .into_iter()
            .map(|(address, amount)| Output::new(amount, address.script())),
    );
    Ok(outputs)
}

fn observe_public_network(network: &Network) -> Result<PublicNetworkObservation, String> {
    let nu6_activation = NetworkUpgrade::Nu6
        .activation_height(network)
        .ok_or_else(|| format!("{network}: no NU6 activation"))?;
    let nu61_activation = NetworkUpgrade::Nu6_1
        .activation_height(network)
        .ok_or_else(|| format!("{network}: no NU6.1 activation"))?;
    let parent = ValueBalance::zero();
    let mut reserve = Amount::<NonNegative>::zero();
    let mut segments = Vec::new();
    let mut segment_start = nu6_activation;
    let mut contribution: Option<Amount<NonNegative>> = None;

    for raw_height in nu6_activation.0..nu61_activation.0 {
        let height = Height(raw_height);
        let subsidy = block_subsidy_with_parent_pools(height, network, parent)
            .map_err(|error| format!("{network}: selecting subsidy at {height:?}: {error}"))?;
        let deferred = funding_stream_values(height, network, subsidy)
            .map_err(|error| format!("{network}: selecting funding at {height:?}: {error}"))?
            .remove(&FundingStreamReceiver::Deferred)
            .unwrap_or_default();
        if contribution.is_some_and(|previous| previous != deferred) {
            segments.push(AccrualSegment {
                start_inclusive: decimal(i64::from(segment_start.0)),
                end_exclusive: decimal(i64::from(raw_height)),
                deferred_contribution_per_block: decimal(
                    contribution.expect("checked as present").zatoshis(),
                ),
                reserve_after_segment: decimal(reserve.zatoshis()),
            });
            segment_start = height;
        }
        reserve = (reserve + deferred)
            .map_err(|error| format!("{network}: accumulating deferred reserve: {error}"))?;
        contribution = Some(deferred);
    }
    if let Some(contribution) = contribution {
        segments.push(AccrualSegment {
            start_inclusive: decimal(i64::from(segment_start.0)),
            end_exclusive: decimal(i64::from(nu61_activation.0)),
            deferred_contribution_per_block: decimal(contribution.zatoshis()),
            reserve_after_segment: decimal(reserve.zatoshis()),
        });
    }

    let lockbox_outputs = network.lockbox_disbursements(nu61_activation);
    let lockbox_total = network.lockbox_disbursement_total_amount(nu61_activation);
    let mut fixed_script_value_multiplicity = BTreeMap::new();
    let fixed_lockbox_outputs = lockbox_outputs
        .into_iter()
        .map(|(address, value)| {
            let script_pub_key = hex::encode(address.script().as_raw_bytes());
            *fixed_script_value_multiplicity
                .entry(format!("{script_pub_key}:{}", value.zatoshis()))
                .or_default() += 1;
            LockboxOutput {
                address: address.to_string(),
                script_pub_key,
                value: decimal(value.zatoshis()),
            }
        })
        .collect();

    if reserve != lockbox_total {
        return Err(format!(
            "{network}: pre-NU6.1 deferred reserve {} differs from fixed payout {}",
            reserve.zatoshis(),
            lockbox_total.zatoshis()
        ));
    }

    Ok(PublicNetworkObservation {
        nu6_activation: decimal(i64::from(nu6_activation.0)),
        nu61_activation: decimal(i64::from(nu61_activation.0)),
        pre_activation_deferred_segments: segments,
        pre_activation_reserve: decimal(reserve.zatoshis()),
        lockbox_total: decimal(lockbox_total.zatoshis()),
        reserve_matches_lockbox_total: reserve == lockbox_total,
        fixed_lockbox_outputs,
        fixed_script_value_multiplicity,
    })
}

fn typed_inputs(case: &SyntheticCase) -> TypedInputs {
    TypedInputs {
        network: "configured-testnet",
        height: decimal(i64::from(case.height.0)),
        parent_pools: pool_amounts(case.parent),
        coinbase_transparent_coordinate: decimal(case.coinbase_coordinate.zatoshis()),
        non_coinbase_fee_input: decimal(case.fee_input.zatoshis()),
    }
}

fn checked_order_stage(
    coordinate: Amount<NonNegative>,
    contribution: Amount<NonNegative>,
    lockbox_total: Amount<NonNegative>,
    state_change: DeferredPoolBalanceChange,
) -> StageResult {
    let coordinate = coordinate
        .constrain::<NegativeAllowed>()
        .expect("non-negative coordinate always satisfies the signed constraint");
    let contribution = contribution
        .constrain::<NegativeAllowed>()
        .expect("non-negative contribution always satisfies the signed constraint");
    let lockbox_total = lockbox_total
        .constrain::<NegativeAllowed>()
        .expect("non-negative lockbox total always satisfies the signed constraint");

    let native_order = coordinate + state_change.value();
    let add_then_subtract = (coordinate + contribution).and_then(|sum| sum - lockbox_total);
    let mut observed = BTreeMap::new();
    observed.insert("nativeOrderQPlusDelta".to_string(), amount_result(native_order));
    observed.insert(
        "alternativeQPlusContributionThenPayout".to_string(),
        amount_result(add_then_subtract),
    );
    ok_stage(
        "precondition",
        "zebra-chain/src/parameters/network/subsidy/check.rs:242-247",
        observed,
    )
}

fn amount_result(result: Result<Amount<NegativeAllowed>, zebra_chain::amount::Error>) -> String {
    match result {
        Ok(amount) => format!("ok:{}", amount.zatoshis()),
        Err(error) => format!("error:{error}"),
    }
}

fn parent_pools(
    transparent: i64,
    deferred: i64,
) -> Result<ValueBalance<NonNegative>, String> {
    let mut pools = ValueBalance::from_transparent_amount(nonnegative(transparent)?);
    pools.set_deferred_amount(nonnegative(deferred)?);
    Ok(pools)
}

fn pool_amounts(pools: ValueBalance<NonNegative>) -> PoolAmounts {
    PoolAmounts {
        transparent: decimal(pools.transparent_amount().zatoshis()),
        sprout: decimal(pools.sprout_amount().zatoshis()),
        sapling: decimal(pools.sapling_amount().zatoshis()),
        orchard: decimal(pools.orchard_amount().zatoshis()),
        deferred: decimal(pools.deferred_amount().zatoshis()),
        ironwood: decimal(pools.ironwood_amount().zatoshis()),
        nsm: decimal(pools.nsm_amount().zatoshis()),
    }
}

fn pool_entries<C>(prefix: &str, pools: ValueBalance<C>) -> BTreeMap<String, String>
where
    C: zebra_chain::amount::Constraint + Copy,
{
    let amounts = [
        ("transparent", pools.transparent_amount().zatoshis()),
        ("sprout", pools.sprout_amount().zatoshis()),
        ("sapling", pools.sapling_amount().zatoshis()),
        ("orchard", pools.orchard_amount().zatoshis()),
        ("deferred", pools.deferred_amount().zatoshis()),
        ("ironwood", pools.ironwood_amount().zatoshis()),
        ("nsm", pools.nsm_amount().zatoshis()),
    ];
    amounts
        .into_iter()
        .map(|(name, value)| (format!("{prefix}{name}"), decimal(value)))
        .collect()
}

fn amount_sum(
    left: Amount<NonNegative>,
    right: Amount<NonNegative>,
) -> Result<Amount<NonNegative>, zebra_chain::amount::Error> {
    left + right
}

fn ok_stage<I, K, V>(stage: &'static str, source: &'static str, observed: I) -> StageResult
where
    I: IntoIterator<Item = (K, V)>,
    K: Into<String>,
    V: Into<String>,
{
    StageResult {
        stage,
        source,
        result: ObservedResult::Ok {
            observed: observed
                .into_iter()
                .map(|(name, value)| (name.into(), value.into()))
                .collect(),
        },
    }
}

fn error_stage(
    stage: &'static str,
    source: &'static str,
    error: impl std::fmt::Display,
) -> StageResult {
    StageResult {
        stage,
        source,
        result: ObservedResult::Error {
            error: error.to_string(),
        },
    }
}

fn value_balance_error_stage(
    stage: &'static str,
    source: &'static str,
    error: ValueBalanceError,
) -> StageResult {
    error_stage(stage, source, format!("{error:?}: {error}"))
}

fn decimal(value: i64) -> String {
    value.to_string()
}

fn nonnegative(value: i64) -> Result<Amount<NonNegative>, String> {
    Amount::try_from(value).map_err(|error| format!("constructing non-negative amount {value}: {error}"))
}
