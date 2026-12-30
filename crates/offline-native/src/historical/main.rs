mod checkpoint;
// The directly included pinned component has Zebra-internal unit fixtures.
// Its integration test uses the ordinary release binary instead.
#[cfg(not(test))]
mod difficulty_observer;
mod engine;
mod note_tree_probe;
mod nu5_primitives;
mod profile;
mod script_primitives;
mod snapshot;
mod spend_conflicts_probe;
use std::{
    convert::Infallible,
    env,
    ffi::OsString,
    io::{self, BufRead, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::LazyLock,
};

use rand::{rngs::StdRng, SeedableRng};
use engine::{Arguments, CandidateResult, Engine, InitError};
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use validation_core::historical::{HistoricalProfile, LoadedProfile};
use zcash_primitives::{
    transaction::{
        builder::{BuildConfig, Builder},
        fees::fixed::FeeRule,
    },
};
use zcash_protocol::{consensus::BlockHeight, memo::MemoBytes, value::Zatoshis};
use zcash_transparent::builder::TransparentSigningSet;
use zebra_chain::{
    amount::{Amount, DeferredPoolBalanceChange, NegativeAllowed, NonNegative, MAX_MONEY},
    block::Height,
    parameters::{
        subsidy::{
            block_subsidy_fraction_numerator, block_subsidy_with_parent_nsm_value_balance,
            funding_stream_address, funding_stream_address_period, funding_stream_values, halving,
            miner_fees_are_valid, nsm_fee_contribution, nsm_reissuance_is_active,
            nsm_value_balance_before, nsm_value_balance_change, scheduled_block_subsidy,
            CoinbaseTransactionError, FundingStreamReceiver, SubsidyError,
        },
        Network, NetworkUpgrade,
    },
    serialization::ZcashDeserialize,
    transaction::{LockTime, Transaction},
    transparent::{Input, Output, Script},
    value_balance::ValueBalance,
};

const MAX_FRAME_BYTES: usize = 4_500_000;

fn main() -> ExitCode {
    let arguments = env::args_os().skip(1).collect::<Vec<_>>();
    let result = match arguments.first().and_then(|argument| argument.to_str()) {
        Some("--observe-spend-conflicts") => observe_spend_conflicts(&arguments[1..]),
        Some("--note-tree-lines") => note_tree_probe::run_lines(&arguments[1..]),
        Some("--sapling-tree-lines") => note_tree_probe::run_sapling_lines(&arguments[1..]),
        Some("--observe-sapling-tree") => note_tree_probe::run_sapling_observation(&arguments[1..]),
        Some("--script-primitive-lines") => script_primitives::run_lines(&arguments[1..]),
        Some("--observe-note-tree") => note_tree_probe::run_observation(&arguments[1..]),
        _ => {
            let runtime = match tokio::runtime::Builder::new_multi_thread().enable_all().build() {
                Ok(runtime) => runtime,
                Err(error) => {
                    eprintln!("historical-canopy-reference: creating Tokio runtime: {error}");
                    return ExitCode::from(2);
                }
            };
            runtime.block_on(run(arguments))
        }
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("historical-canopy-reference: {error}");
            ExitCode::from(2)
        }
    }
}

async fn run(arguments: Vec<OsString>) -> Result<(), String> {
    #[cfg(not(test))]
    if arguments.first().and_then(|argument| argument.to_str()) == Some("--observe-difficulty") {
        return difficulty_observer::run(&arguments[1..]);
    }
    if arguments.first().and_then(|argument| argument.to_str()) == Some("--observe-policy") {
        return observe_policy(arguments.into_iter().skip(1).collect());
    }
    let mode = arguments.first().and_then(|argument| argument.to_str());
    if matches!(mode, Some("--primitives" | "--sigops-prefix")) {
        let prefix_only = mode == Some("--sigops-prefix");
        let (profile, prefix_index, disabled) = parse_primitive_arguments(arguments.into_iter().skip(1))?;
        return run_primitives(profile, prefix_index, prefix_only, disabled).await;
    }
    let arguments = parse_arguments(arguments.into_iter())?;
    let mut engine = Engine::initialize(&arguments).await;
    let stdin = io::stdin();
    let mut stdin = stdin.lock();
    let stdout = io::stdout();
    let mut stdout = stdout.lock();
    let mut line = Vec::new();
    loop {
        line.clear();
        let bytes = (&mut stdin).take((MAX_FRAME_BYTES + 1) as u64)
            .read_until(b'\n', &mut line)
            .map_err(|error| format!("reading transport frame: {error}"))?;
        if bytes == 0 {
            return Ok(());
        }
        if bytes > MAX_FRAME_BYTES || line.last() != Some(&b'\n') {
            if line.last() != Some(&b'\n') {
                loop {
                    let buffered = stdin.fill_buf().map_err(|error| format!("draining oversized transport frame: {error}"))?;
                    if buffered.is_empty() { break; }
                    let newline = buffered.iter().position(|byte| *byte == b'\n');
                    let consumed = newline.map_or(buffered.len(), |position| position + 1);
                    stdin.consume(consumed);
                    if newline.is_some() { break; }
                }
            }
            write_frame(&mut stdout, json!({
                "schemaVersion": 2,
                "outcome": "operational",
                "stage": "transport",
                "reasonCode": "frame_too_large",
            }))?;
            continue;
        }
        let request: Request = match serde_json::from_slice(&line[..line.len() - 1]) {
            Ok(request) => request,
            Err(error) => {
                write_frame(&mut stdout, json!({
                    "schemaVersion": 2,
                    "outcome": "operational",
                    "stage": "transport",
                    "reasonCode": "invalid_frame",
                    "reason": error.to_string(),
                }))?;
                continue;
            }
        };
        if request.schema_version != 2 {
            write_frame(&mut stdout, json!({
                "schemaVersion": 2,
                "outcome": "operational",
                "stage": "transport",
                "reasonCode": "unsupported_schema_version",
            }))?;
            continue;
        }
        match request.command.as_str() {
            "hello" => {
                if request.raw_block.is_some() || request.commit.is_some() || request.jobs.is_some() {
                    invalid_command_shape(&mut stdout, "hello")?;
                    continue;
                }
                match &engine {
                    Ok(engine) => write_frame(&mut stdout, hello(engine))?,
                    Err(error) => write_frame(&mut stdout, initialization_failure(error))?,
                }
            }
            "validate" => {
                if request.jobs.is_some() {
                    invalid_command_shape(&mut stdout, "validate")?;
                    continue;
                }
                let Some(raw_block) = request.raw_block else {
                    invalid_command_shape(&mut stdout, "validate")?;
                    continue;
                };
                let Some(commit) = request.commit else {
                    invalid_command_shape(&mut stdout, "validate")?;
                    continue;
                };
                if let Ok(engine) = &engine {
                    if let Some(height) = engine.unsupported_nu8_height() {
                        write_frame(&mut stdout, json!({
                            "schemaVersion": 2, "outcome": "unsupported",
                            "stage": "capability", "reasonCode": "nu8", "height": height,
                        }))?;
                        continue;
                    }
                }
                let raw = match decode_raw(&raw_block) {
                    Ok(raw) => raw,
                    Err(error) => {
                        write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "rejected",
                            "stage": "parse",
                            "reasonCode": "invalid_raw",
                            "reason": error,
                        }))?;
                        continue;
                    }
                };
                match &mut engine {
                    Ok(engine) => match engine.validate(raw, commit).await {
                        CandidateResult::Accepted { height, block_hash } => write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "accepted",
                            "stage": if commit { "commit" } else { "proposal" },
                            "reasonCode": "ok",
                            "height": height,
                            "blockHash": block_hash,
                        }))?,
                        CandidateResult::Rejected { reason } => write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "rejected",
                            "stage": "commit",
                            "reasonCode": "zebra_rejected",
                            "reason": reason,
                        }))?,
                        CandidateResult::Unsupported { height, reason } => write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "unsupported",
                            "stage": "capability",
                            "reasonCode": reason,
                            "height": height,
                        }))?,
                        CandidateResult::Operational { reason } => write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "operational",
                            "stage": "commit",
                            "reasonCode": "zebra_operational_failure",
                            "reason": reason,
                        }))?,
                    },
                    Err(error) => write_frame(&mut stdout, initialization_failure(error))?,
                }
            }
            "snapshot" => {
                if request.raw_block.is_some() || request.commit.is_some() || request.jobs.is_some() {
                    invalid_command_shape(&mut stdout, "snapshot")?;
                    continue;
                }
                match &engine {
                    Ok(engine) => match engine.snapshot().await {
                        Ok(snapshot) => {
                            if let Err(reason) = write_snapshot(&mut stdout, snapshot).await {
                                write_frame(&mut stdout, json!({
                                    "schemaVersion": 2,
                                    "outcome": "operational",
                                    "stage": "snapshot",
                                    "reasonCode": "state_observation_failed",
                                    "reason": reason,
                                }))?;
                            }
                        }
                        Err(reason) => write_frame(&mut stdout, json!({
                            "schemaVersion": 2,
                            "outcome": "operational",
                            "stage": "snapshot",
                            "reasonCode": "state_observation_failed",
                            "reason": reason,
                        }))?,
                    },
                    Err(error) => write_frame(&mut stdout, initialization_failure(error))?,
                }
            }
            "close" => {
                if request.raw_block.is_some() || request.commit.is_some() || request.jobs.is_some() {
                    invalid_command_shape(&mut stdout, "close")?;
                    continue;
                }
                write_frame(&mut stdout, json!({
                    "schemaVersion": 2,
                    "outcome": "closed",
                    "stage": "close",
                    "reasonCode": "ok",
                }))?;
                return Ok(());
            }
            _ => write_frame(&mut stdout, json!({
                "schemaVersion": 2,
                "outcome": "operational",
                "stage": "transport",
                "reasonCode": "unknown_command",
            }))?,
        }
    }
}

fn observe_policy(arguments: Vec<OsString>) -> Result<(), String> {
    let Some((target, options)) = arguments.split_first() else {
        return Err("--observe-policy requires mainnet|testnet|regtest|PROFILE --heights H,H,...".into());
    };
    let mut heights = None;
    let mut prefix_index = None;
    let mut pre_nu7_scope = false;
    let mut stored_nsm_reserve: Option<Amount<NonNegative>> = None;
    let mut option_index = 0;
    while option_index < options.len() {
        let flag = options[option_index]
            .to_str()
            .ok_or_else(|| "policy observation option is not UTF-8".to_owned())?;
        let value = options
            .get(option_index + 1)
            .ok_or_else(|| format!("policy observation option {flag} needs a value"))?;
        match flag {
            "--heights" if heights.is_none() => {
                let text = value
                    .to_str()
                    .ok_or_else(|| "policy observation heights are not UTF-8".to_owned())?;
                heights = Some(
                    text.split(',')
                        .map(|height| {
                            height.parse::<u32>().map_err(|_| {
                                format!("policy observation height is not a uint32: {height}")
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                );
            }
            "--prefix-index" if prefix_index.is_none() => {
                prefix_index = Some(PathBuf::from(value.as_os_str()));
            }
            "--scope" if !pre_nu7_scope && value == "through-nu6.3" => pre_nu7_scope = true,
            "--stored-nsm-reserve" if stored_nsm_reserve.is_none() => {
                let amount = value.to_str().and_then(|text| text.parse::<i64>().ok())
                    .ok_or_else(|| "invalid stored NSM reserve".to_owned())?;
                stored_nsm_reserve = Some(Amount::try_from(amount).map_err(|error| error.to_string())?);
            }
            _ => return Err(format!("unknown or duplicate policy observation option {flag}")),
        }
        option_index += 2;
    }
    let heights = heights.ok_or_else(|| "--observe-policy requires --heights H,H,...".to_owned())?;
    if heights.is_empty() {
        return Err("policy observation requires at least one height".into());
    }
    let target = target
        .to_str()
        .ok_or_else(|| "policy observation target is not UTF-8".to_owned())?;

    let (network, profile_id, capability_profile) = match target {
        "mainnet" => (
            profile::parameter_observation_network(profile::ParameterNetwork::Mainnet)
                .map_err(|error| error.to_string())?,
            None,
            None,
        ),
        "testnet" => (
            profile::parameter_observation_network(profile::ParameterNetwork::Testnet)
                .map_err(|error| error.to_string())?,
            None,
            None,
        ),
        "regtest" => (
            profile::parameter_observation_network(profile::ParameterNetwork::Regtest)
                .map_err(|error| error.to_string())?,
            None,
            None,
        ),
        path => {
            let loaded = LoadedProfile::load(Path::new(path))
                .map_err(|error| format!("loading policy observation profile: {error:#}"))?;
            let profile_id = loaded.document.profile_id.clone();
            let network = profile::observer_network(&loaded, prefix_index.as_deref())
                .map_err(|error| error.to_string())?;
            (network, Some(profile_id), Some(loaded.document))
        }
    };
    let observations = heights
        .into_iter()
        .map(|height| observe_policy_height(
            &network, capability_profile.as_ref(), Height(height), pre_nu7_scope, stored_nsm_reserve,
        ))
        .collect::<Result<Vec<_>, _>>()?;
    let mut reply = json!({
        "schemaVersion": 3,
        "outcome": "ok",
        "network": network.to_string(),
        "networkSemantics": if network.is_regtest() { "regtest" }
            else if network.is_a_test_network() { "testnet" } else { "mainnet" },
        "observations": observations,
    });
    if let Some(profile_id) = profile_id {
        reply["profileId"] = json!(profile_id);
    }
    let stdout = io::stdout();
    write_frame(&mut stdout.lock(), reply)
}

fn observe_spend_conflicts(arguments: &[OsString]) -> Result<(), String> {
    let [cases] = arguments else {
        return Err("--observe-spend-conflicts requires CASES".into());
    };
    let cases = std::fs::read_to_string(cases)
        .map_err(|error| format!("reading spend-conflict cases: {error}"))?;
    let reply = spend_conflicts_probe::observe(&cases)?;
    let stdout = io::stdout();
    write_frame(&mut stdout.lock(), reply)
}

fn native_upgrade_is_implemented(upgrade: NetworkUpgrade) -> bool {
    matches!(
        upgrade,
        NetworkUpgrade::Genesis
            | NetworkUpgrade::BeforeOverwinter
            | NetworkUpgrade::Overwinter
            | NetworkUpgrade::Sapling
            | NetworkUpgrade::Blossom
            | NetworkUpgrade::Heartwood
            | NetworkUpgrade::Canopy
            | NetworkUpgrade::Nu5
            | NetworkUpgrade::Nu6
            | NetworkUpgrade::Nu6_1
            | NetworkUpgrade::Nu6_2
            | NetworkUpgrade::Nu6_3
            | NetworkUpgrade::Nu7
    )
}

fn observe_policy_height(
    network: &Network,
    capability_profile: Option<&HistoricalProfile>,
    height: Height,
    pre_nu7_scope: bool,
    stored_nsm_reserve: Option<Amount<NonNegative>>,
) -> Result<Value, String> {
    if capability_profile.is_some_and(|profile| profile.consensus.activations.unsupported_nu8_at(height.0)) {
        return Ok(json!({
            "height": height.0, "era": "nu8", "branchId": null,
            "adapterCapability": {"historicalAdapterSupportsHeight": false, "boundary": "nu8"},
        }));
    }
    let upgrade = NetworkUpgrade::current(network, height);
    let branch_id = upgrade.branch_id().map(u32::from).unwrap_or(0);
    let exact_coinbase = upgrade >= NetworkUpgrade::Nu6;
    let capability_supported = (!pre_nu7_scope || upgrade < NetworkUpgrade::Nu7)
        && capability_profile.map_or_else(
            || native_upgrade_is_implemented(upgrade),
            |profile| profile::supports_upgrade(profile, upgrade),
        );
    let orchard_enabled = capability_supported && upgrade >= NetworkUpgrade::Nu5;
    let ironwood_enabled = capability_supported && upgrade >= NetworkUpgrade::Nu6_3;
    let orchard_circuit = if capability_supported {
        match upgrade {
            NetworkUpgrade::Nu5 | NetworkUpgrade::Nu6 | NetworkUpgrade::Nu6_1 => Some("InsecurePreNu6_2"),
            NetworkUpgrade::Nu6_2 => Some("FixedPostNu6_2"),
            NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => Some("PostNu6_3"),
            _ => None,
        }
    } else {
        None
    };
    let ironwood_circuit = ironwood_enabled.then_some("PostNu6_3");
    let orchard_canonical_proofs = capability_supported && upgrade >= NetworkUpgrade::Nu6_2;
    let history_reset = capability_supported
        && upgrade >= NetworkUpgrade::Heartwood
        && upgrade.activation_height(network) == Some(height);
    let era_selection = policy_era_selection(upgrade, exact_coinbase, capability_supported);
    let adapter_capability = json!({
        "historicalAdapterSupportsHeight": capability_supported,
        "boundary": "nu7",
    });
    if !capability_supported {
        return Ok(json!({
            "height": height.0,
            "era": policy_era(upgrade),
            "branchId": branch_id,
            "exactCoinbase": exact_coinbase,
            "eraSelection": era_selection,
            "adapterCapability": adapter_capability,
            "orchardRestricted": network.is_orchard_temporarily_disabled(height),
            "orchardEnabled": orchard_enabled,
            "ironwoodEnabled": ironwood_enabled,
            "orchardCircuit": orchard_circuit,
            "ironwoodCircuit": ironwood_circuit,
            "orchardCanonicalProofs": orchard_canonical_proofs,
            "historyReset": history_reset,
        }));
    }
    let activation = NetworkUpgrade::Nu7.activation_height(network);
    if nsm_reissuance_is_active(height, network) && stored_nsm_reserve.is_none() {
        return Err(format!("height {} requires --stored-nsm-reserve", height.0));
    }
    let stored_nsm_reserve = stored_nsm_reserve.unwrap_or_else(Amount::zero);
    if activation.is_none_or(|start| height <= start) && !stored_nsm_reserve.is_zero() {
        return Err(format!("nonzero stored NSM reserve before activation at height {}", height.0));
    }
    let scheduled = scheduled_block_subsidy(height, network)
        .map_err(|error| format!("calculating Zebra scheduled subsidy at {}: {error}", height.0))?;
    let subsidy_amount = block_subsidy_with_parent_nsm_value_balance(height, network, stored_nsm_reserve)
        .map_err(|error| format!("calculating Zebra total subsidy at {}: {error}", height.0))?;
    let values = funding_stream_values(height, network, subsidy_amount)
        .map_err(|error| format!("calculating Zebra funding values at {}: {error}", height.0))?;
    let rounded_values = funding_stream_values(
        height,
        network,
        Amount::<NonNegative>::try_from(107_i64)
            .map_err(|error| format!("107 is not a valid non-negative amount: {error}"))?,
    )
    .map_err(|error| format!("calculating Zebra rounded funding values at {}: {error}", height.0))?;
    let deferred = values
        .get(&FundingStreamReceiver::Deferred)
        .map(|amount| u64::from(*amount))
        .unwrap_or(0);
    let mut funding = Vec::new();
    if let Some(group) = network.funding_streams(height) {
        for (id, receiver) in funding_receivers() {
            let Some(recipient) = group.recipient(receiver) else {
                continue;
            };
            let value = values.get(&receiver).map(|amount| u64::from(*amount)).unwrap_or(0);
            let rounded_at_107 = rounded_values
                .get(&receiver)
                .map(|amount| u64::from(*amount))
                .unwrap_or(0);
            let (index, encoded, script_pub_key) = if receiver == FundingStreamReceiver::Deferred {
                (None, None, None)
            } else {
                let period = funding_stream_address_period(height, network);
                let start_period = funding_stream_address_period(group.height_range().start, network);
                let index = usize::try_from(1 + period - start_period)
                    .map_err(|_| "Zebra funding recipient index is negative".to_owned())?
                    .checked_sub(1)
                    .ok_or_else(|| "Zebra funding recipient index underflowed".to_owned())?;
                let address = funding_stream_address(height, network, receiver)
                    .ok_or_else(|| "Zebra omitted an active funding recipient address".to_owned())?;
                if recipient.addresses().get(index) != Some(address) {
                    return Err("Zebra funding recipient index disagrees with selected address".into());
                }
                (
                    Some(index),
                    Some(address.to_string()),
                    Some(hex::encode(address.script().as_raw_bytes())),
                )
            };
            funding.push(json!({
                "id": id,
                "startHeight": group.height_range().start.0,
                "endHeight": group.height_range().end.0,
                "numerator": recipient.numerator(),
                "denominator": 100,
                "index": index,
                "encoded": encoded,
                "scriptPubKey": script_pub_key,
                "value": value,
                "roundedAt107": rounded_at_107,
            }));
        }
    }

    let subsidy = subsidy_amount.zatoshis();
    let deferred = i64::try_from(deferred).map_err(|_| "Zebra deferred value exceeds signed amount domain")?;
    let disbursements = network.lockbox_disbursements(height)
        .into_iter()
        .map(|(address, value)| json!({
            "address": address.to_string(),
            "scriptPubKey": hex::encode(address.script().as_raw_bytes()),
            "value": value.zatoshis(),
        }))
        .collect::<Vec<_>>();
    let lockbox_total = network.lockbox_disbursement_total_amount(height).zatoshis();
    let delta = deferred - lockbox_total;
    let claimable = subsidy - delta;
    let observe_claim = |fees, value, kind| {
        policy_claim_case(network, height, upgrade, subsidy, delta, fees, value, kind)
    };
    let max_coinbase = MAX_MONEY;
    let over_max_coinbase = max_coinbase
        .checked_add(1)
        .ok_or_else(|| "Zebra MAX_MONEY lacks an out-of-range successor".to_owned())?;

    let mut claim_cases = Map::new();
    claim_cases.insert(
        "zeroFees".into(),
        observe_claim(0, claimable, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "nonzeroFees".into(),
        observe_claim(1, claimable + 1, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "underclaim".into(),
        observe_claim(0, claimable.saturating_sub(1), CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "overclaim".into(),
        observe_claim(0, claimable + 1, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "maxCoinbase".into(),
        observe_claim(0, max_coinbase, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "maxFees".into(),
        observe_claim(max_coinbase, claimable, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "negativeFee".into(),
        observe_claim(-1, claimable, CoinbaseInput::TransparentOnly),
    );
    claim_cases.insert(
        "outOfRangeCoinbase".into(),
        observe_claim(0, over_max_coinbase, CoinbaseInput::TransparentOnly),
    );
    if matches!(
        upgrade,
        NetworkUpgrade::Nu5
            | NetworkUpgrade::Nu6
            | NetworkUpgrade::Nu6_1
            | NetworkUpgrade::Nu6_2
            | NetworkUpgrade::Nu6_3
            | NetworkUpgrade::Nu7
    ) {
        claim_cases.insert(
            "signedShielded".into(),
            observe_claim(0, claimable, CoinbaseInput::SignedShieldedComponents),
        );
    }

    let mut observed = json!({
        "height": height.0,
        "era": policy_era(upgrade),
        "branchId": branch_id,
        "exactCoinbase": exact_coinbase,
        "eraSelection": era_selection,
        "adapterCapability": adapter_capability,
        "orchardRestricted": network.is_orchard_temporarily_disabled(height),
        "orchardEnabled": orchard_enabled,
        "ironwoodEnabled": ironwood_enabled,
        "orchardCircuit": orchard_circuit,
        "ironwoodCircuit": ironwood_circuit,
        "orchardCanonicalProofs": orchard_canonical_proofs,
        "historyReset": history_reset,
        "halving": halving(height, network),
        "subsidy": scheduled.zatoshis(),
        "funding": funding,
        "deferred": deferred,
        "lockboxDisbursements": disbursements,
        "deferredNetChange": delta,
        "claimCases": claim_cases,
    });
    if upgrade == NetworkUpgrade::Nu7 {
        let logical_parent = nsm_value_balance_before(height, network, stored_nsm_reserve);
        let vectors = (0_i64..20)
            .map(|fees| policy_nsm_vector(
                network,
                height,
                upgrade,
                scheduled,
                subsidy_amount,
                delta,
                stored_nsm_reserve,
                fees,
            ))
            .collect::<Result<Vec<_>, _>>()?;
        observed["totalSubsidy"] = json!(subsidy);
        observed["parentStoredNsmValueBalance"] = json!(stored_nsm_reserve.zatoshis());
        observed["nextNsmValueBalanceWithoutFees"] =
            json!(logical_parent.zatoshis() - (subsidy - scheduled.zatoshis()));
        observed["nsmAccounting"] = json!({
            "scope": "supplied_context_component",
            "sourceRefinement": "Zcash.Accounting.Historical.checkedNsmTransition_iff_source",
            "fractionNumerator": block_subsidy_fraction_numerator(height, network),
            "reissuanceActive": nsm_reissuance_is_active(height, network),
            "logicalParentReserve": logical_parent.zatoshis(),
            "vectors": vectors,
        });
    }
    Ok(observed)
}

fn policy_era_selection(upgrade: NetworkUpgrade, exact_coinbase: bool, capability_supported: bool) -> Value {
    json!({
        "v4EligibleBySelectedEra": capability_supported && matches!(
            upgrade,
            NetworkUpgrade::Sapling
                | NetworkUpgrade::Blossom
                | NetworkUpgrade::Heartwood
                | NetworkUpgrade::Canopy
                | NetworkUpgrade::Nu5
                | NetworkUpgrade::Nu6
                | NetworkUpgrade::Nu6_1
                | NetworkUpgrade::Nu6_2
                | NetworkUpgrade::Nu6_3
        ),
        "v5EligibleBySelectedEra": capability_supported && matches!(
            upgrade,
            NetworkUpgrade::Nu5
                | NetworkUpgrade::Nu6
                | NetworkUpgrade::Nu6_1
                | NetworkUpgrade::Nu6_2
                | NetworkUpgrade::Nu6_3
                | NetworkUpgrade::Nu7
        ),
        "v6EligibleBySelectedEra": capability_supported
            && matches!(upgrade, NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7),
        "exactCoinbaseBySelectedEra": exact_coinbase,
    })
}

fn funding_receivers() -> [(u32, FundingStreamReceiver); 4] {
    [
        (0, FundingStreamReceiver::Ecc),
        (1, FundingStreamReceiver::ZcashFoundation),
        (2, FundingStreamReceiver::MajorGrants),
        (3, FundingStreamReceiver::Deferred),
    ]
}

#[derive(Clone, Copy)]
enum CoinbaseInput {
    TransparentOnly,
    SignedShieldedComponents,
}

// This input is scoped to miner_fees_are_valid: it exercises the signed shielded
// value-balance components, not full transaction validation or public ancestry.
const SIGNED_SAPLING_VALUE_BALANCE: i64 = -17;
const SIGNED_ORCHARD_VALUE_BALANCE: i64 = -19;
static SIGNED_COMPONENT_COINBASE: LazyLock<Result<Vec<u8>, String>> =
    LazyLock::new(build_signed_component_coinbase);

fn policy_nsm_vector(
    network: &Network,
    height: Height,
    upgrade: NetworkUpgrade,
    scheduled: Amount<NonNegative>,
    total_subsidy: Amount<NonNegative>,
    deferred: i64,
    stored_nsm_reserve: Amount<NonNegative>,
    fees: i64,
) -> Result<Value, String> {
    let fees_amount = Amount::<NonNegative>::try_from(fees)
        .map_err(|error| format!("constructing NSM fee vector at {}: {error}", height.0))?;
    let fee_contribution = nsm_fee_contribution(height, network, fees_amount);
    let miner_entitlement = (fees_amount - fee_contribution)
        .map_err(|error| format!("calculating NSM miner entitlement at {}: {error}", height.0))?;
    let additional_subsidy = (total_subsidy - scheduled)
        .map_err(|error| format!("calculating NSM additional subsidy at {}: {error}", height.0))?;
    let logical_parent = nsm_value_balance_before(height, network, stored_nsm_reserve);
    let mut parent_pools = ValueBalance::<NonNegative>::zero();
    parent_pools.set_nsm_amount(stored_nsm_reserve);
    let nsm_change = nsm_value_balance_change(height, network, parent_pools, fees_amount)
        .map_err(|error| format!("calculating Zebra NSM transition at {}: {error}", height.0))?;
    let next_reserve = (stored_nsm_reserve
        .constrain::<NegativeAllowed>()
        .map_err(|error| format!("constraining NSM parent reserve at {}: {error}", height.0))?
        + nsm_change)
        .map_err(|error| format!("applying Zebra NSM transition at {}: {error}", height.0))?
        .constrain::<NonNegative>()
        .map_err(|error| format!("constraining Zebra NSM child reserve at {}: {error}", height.0))?;
    let exact_coinbase = total_subsidy
        .zatoshis()
        .checked_sub(deferred)
        .and_then(|value| value.checked_add(miner_entitlement.zatoshis()))
        .ok_or_else(|| format!("calculating exact NSM coinbase claim at {} overflowed", height.0))?;
    let under_coinbase = exact_coinbase
        .checked_sub(1)
        .ok_or_else(|| format!("calculating NSM underclaim at {} underflowed", height.0))?;
    let over_coinbase = exact_coinbase
        .checked_add(1)
        .ok_or_else(|| format!("calculating NSM overclaim at {} overflowed", height.0))?;
    let (fee_partition, separately_rounded_contribution) = if fees == 2 {
        let single_fee = Amount::<NonNegative>::try_from(1_i64)
            .map_err(|error| format!("constructing NSM partition fee at {}: {error}", height.0))?;
        let separately_rounded = nsm_fee_contribution(height, network, single_fee)
            .zatoshis()
            .checked_add(nsm_fee_contribution(height, network, single_fee).zatoshis())
            .ok_or_else(|| format!("calculating NSM partition contribution at {} overflowed", height.0))?;
        (json!([1, 1]), separately_rounded)
    } else {
        (json!([]), 0)
    };
    Ok(json!({
        "id": format!("fee-{fees}"),
        "aggregateFees": fees,
        "feePartition": fee_partition,
        "separatelyRoundedContribution": separately_rounded_contribution,
        "scheduledSubsidy": scheduled.zatoshis(),
        "additionalSubsidy": additional_subsidy.zatoshis(),
        "reissuancePayout": additional_subsidy.zatoshis(),
        "totalSubsidy": total_subsidy.zatoshis(),
        "feeContribution": fee_contribution.zatoshis(),
        "minerEntitlement": miner_entitlement.zatoshis(),
        "logicalParentReserve": logical_parent.zatoshis(),
        "nextReserve": next_reserve.zatoshis(),
        "exactCoinbase": exact_coinbase,
        "claims": {
            "exact": policy_claim_case(network, height, upgrade, total_subsidy.zatoshis(), deferred,
                fees, exact_coinbase, CoinbaseInput::TransparentOnly),
            "under": policy_claim_case(network, height, upgrade, total_subsidy.zatoshis(), deferred,
                fees, under_coinbase, CoinbaseInput::TransparentOnly),
            "over": policy_claim_case(network, height, upgrade, total_subsidy.zatoshis(), deferred,
                fees, over_coinbase, CoinbaseInput::TransparentOnly),
        },
    }))
}


fn policy_claim_case(
    network: &Network,
    height: Height,
    upgrade: NetworkUpgrade,
    subsidy: i64,
    deferred: i64,
    fees: i64,
    coinbase_value: i64,
    input_kind: CoinbaseInput,
) -> Value {
    let (input_name, sapling_value_balance, orchard_value_balance) = match input_kind {
        CoinbaseInput::TransparentOnly => ("transparent_only", 0, 0),
        CoinbaseInput::SignedShieldedComponents => (
            "signed_shielded_components",
            SIGNED_SAPLING_VALUE_BALANCE,
            SIGNED_ORCHARD_VALUE_BALANCE,
        ),
    };
    let transparent_value = coinbase_value
        .checked_add(sapling_value_balance)
        .and_then(|value| value.checked_add(orchard_value_balance));
    let claimed_in_range = match (
        Amount::<NegativeAllowed>::try_from(coinbase_value),
        Amount::<NegativeAllowed>::try_from(deferred),
    ) {
        (Ok(value), Ok(change)) => (value + change).is_ok(),
        _ => false,
    };
    let available_in_range = match (
        Amount::<NonNegative>::try_from(subsidy),
        Amount::<NonNegative>::try_from(fees),
    ) {
        (Ok(value), Ok(block_fees)) =>
            (block_fees - nsm_fee_contribution(height, network, block_fees))
                .is_ok_and(|miner_fees| (value + miner_fees).is_ok()),
        _ => false,
    };
    let fee_in_range = Amount::<NonNegative>::try_from(fees).is_ok();
    let input = json!({
        "kind": input_name,
        "transparentValue": transparent_value,
        "saplingValueBalance": sapling_value_balance,
        "orchardValueBalance": orchard_value_balance,
        "deferredBalanceChange": deferred,
    });
    let response = |accepted, kind: &str, origin: &str, executed, detail: Option<String>,
                    error_variant: Option<&str>| {
        json!({
            "fees": fees,
            "coinbaseValue": coinbase_value,
            "claimedInRange": claimed_in_range,
            "availableInRange": available_in_range,
            "feeInRange": fee_in_range,
            "input": input,
            "accepted": accepted,
            "referenceVerdict": {
                "origin": origin,
                "executed": executed,
                "kind": kind,
                "detail": detail,
                "sourceErrorVariant": error_variant,
            },
        })
    };
    let Some(transparent_value) = transparent_value else {
        return response(
            false,
            "operational",
            "historical_policy_adapter",
            false,
            Some("coinbase component arithmetic overflowed".into()),
            None,
        );
    };
    let subsidy_amount = match Amount::<NonNegative>::try_from(subsidy) {
        Ok(value) => value,
        Err(error) => {
            return response(
                false,
                "amount_domain",
                "zebra_chain::amount::Amount<NonNegative>::try_from",
                false,
                Some(format!("subsidy: {error}")),
                None,
            );
        }
    };
    let deferred_amount = match Amount::<NegativeAllowed>::try_from(deferred) {
        Ok(value) => value,
        Err(error) => {
            return response(
                false,
                "amount_domain",
                "zebra_chain::amount::Amount<NegativeAllowed>::try_from",
                false,
                Some(format!("deferred balance change: {error}")),
                None,
            );
        }
    };
    let fees_amount = match Amount::<NonNegative>::try_from(fees) {
        Ok(value) => value,
        Err(error) => {
            return response(
                false,
                "amount_domain",
                "zebra_chain::amount::Amount<NonNegative>::try_from",
                false,
                Some(format!("fees: {error}")),
                None,
            );
        }
    };
    let transparent_amount = match Amount::<NonNegative>::try_from(transparent_value) {
        Ok(value) => value,
        Err(error) => {
            return response(
                false,
                "amount_domain",
                "zebra_chain::amount::Amount<NonNegative>::try_from",
                false,
                Some(format!("transparent coinbase output: {error}")),
                None,
            );
        }
    };
    let coinbase = match policy_coinbase_input(height, upgrade, transparent_amount, input_kind) {
        Ok(value) => value,
        Err(error) => {
            return response(
                false,
                "operational",
                "historical_policy_adapter",
                false,
                Some(error),
                None,
            );
        }
    };
    match miner_fees_are_valid(
        &coinbase,
        height,
        fees_amount,
        subsidy_amount,
        DeferredPoolBalanceChange::new(deferred_amount),
        network,
    ) {
        Ok(()) => response(
            true,
            "accepted",
            "zebra_chain::parameters::subsidy::miner_fees_are_valid",
            true,
            None,
            None,
        ),
        Err(error) => response(
            false,
            "consensus_rejected",
            "zebra_chain::parameters::subsidy::miner_fees_are_valid",
            true,
            Some(error.to_string()),
            Some(coinbase_error_variant(&error)),
        ),
    }
}

fn coinbase_error_variant(error: &CoinbaseTransactionError) -> &'static str {
    match error {
        CoinbaseTransactionError::Subsidy(SubsidyError::InvalidMinerFees) => {
            "SubsidyError::InvalidMinerFees"
        }
        CoinbaseTransactionError::Subsidy(SubsidyError::Overflow) => "SubsidyError::Overflow",
        CoinbaseTransactionError::Subsidy(SubsidyError::Underflow) => "SubsidyError::Underflow",
        CoinbaseTransactionError::InvalidTransparentValueBalance(_) => {
            "CoinbaseTransactionError::InvalidTransparentValueBalance"
        }
        _ => "CoinbaseTransactionError::Other",
    }
}

fn policy_coinbase_input(
    height: Height,
    upgrade: NetworkUpgrade,
    transparent_value: Amount<NonNegative>,
    input_kind: CoinbaseInput,
) -> Result<Transaction, String> {
    let inputs = vec![Input::Coinbase {
        height,
        data: Vec::new(),
        sequence: u32::MAX,
    }];
    let outputs = vec![Output::new(transparent_value, Script::new(&[]))];
    match input_kind {
        CoinbaseInput::TransparentOnly => match upgrade {
            NetworkUpgrade::Genesis | NetworkUpgrade::BeforeOverwinter => {
                Ok(Transaction::test_v1(inputs, outputs, LockTime::unlocked()))
            }
            NetworkUpgrade::Overwinter => Ok(Transaction::test_v3(
                inputs,
                outputs,
                LockTime::unlocked(),
                height,
            )),
            NetworkUpgrade::Sapling
            | NetworkUpgrade::Blossom
            | NetworkUpgrade::Heartwood
            | NetworkUpgrade::Canopy => Ok(Transaction::test_v4(
                inputs,
                outputs,
                LockTime::unlocked(),
                height,
            )),
            NetworkUpgrade::Nu5 | NetworkUpgrade::Nu6 | NetworkUpgrade::Nu6_1
            | NetworkUpgrade::Nu6_2 | NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => Ok(Transaction::test_v5(
                upgrade,
                inputs,
                outputs,
                LockTime::unlocked(),
                height,
            )),
        },
        CoinbaseInput::SignedShieldedComponents => {
            let source = SIGNED_COMPONENT_COINBASE.as_ref().map_err(Clone::clone)?;
            let transaction = Transaction::zcash_deserialize(source.as_slice())
                .map_err(|error| format!("deserializing constructed signed coinbase: {error}"))?
                .with_transparent_inputs(inputs)
                .with_transparent_outputs(outputs);
            if transaction.sapling_value_balance().sapling_amount().zatoshis() != SIGNED_SAPLING_VALUE_BALANCE
                || transaction.orchard_value_balance().orchard_amount().zatoshis() != SIGNED_ORCHARD_VALUE_BALANCE
            {
                return Err("constructed signed coinbase changed a shielded value balance".into());
            }
            Ok(transaction)
        }
    }
}

fn build_signed_component_coinbase() -> Result<Vec<u8>, String> {
    let network = Network::Mainnet;
    let height = BlockHeight::from_u32(2_726_400);
    let orchard_key = Option::<orchard::keys::SpendingKey>::from(
        orchard::keys::SpendingKey::from_bytes([0x42; 32]),
    )
    .ok_or_else(|| "invalid deterministic Orchard spending key".to_owned())?;
    let orchard_fvk = orchard::keys::FullViewingKey::from(&orchard_key);
    let orchard_address = orchard_fvk.address_at(0u32, orchard::keys::Scope::External);
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[0x43; 32])
        .ok_or_else(|| "invalid deterministic Sapling spending key".to_owned())?;
    let (_, sapling_address) = sapling_key.default_address();
    let mut builder = Builder::new(&network, height, BuildConfig::Coinbase { miner_data: None });
    builder
        .add_orchard_output::<Infallible>(
            Some(orchard::keys::OutgoingViewingKey::from([0; 32])),
            orchard_address,
            Zatoshis::try_from((-SIGNED_ORCHARD_VALUE_BALANCE) as u64)
                .map_err(|error| format!("constructing Orchard component amount: {error}"))?,
            MemoBytes::empty(),
        )
        .map_err(|error| format!("constructing Orchard component: {error}"))?;
    builder
        .add_sapling_output::<Infallible>(
            Some(sapling_crypto::keys::OutgoingViewingKey([0; 32])),
            sapling_address,
            Zatoshis::try_from((-SIGNED_SAPLING_VALUE_BALANCE) as u64)
                .map_err(|error| format!("constructing Sapling component amount: {error}"))?,
            MemoBytes::empty(),
        )
        .map_err(|error| format!("constructing Sapling component: {error}"))?;
    let _ = zcash_primitives::transaction::builder::cached_orchard_proving_key(
        orchard::circuit::OrchardCircuitVersion::InsecurePreNu6_2,
    );
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([0x44; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| format!("building signed shielded coinbase components: {error}"))?;
    let mut raw = Vec::new();
    built
        .transaction()
        .write(&mut raw)
        .map_err(|error| format!("serializing signed shielded coinbase components: {error}"))?;
    let transaction = Transaction::zcash_deserialize(raw.as_slice())
        .map_err(|error| format!("reparsing signed shielded coinbase components: {error}"))?;
    if !transaction.is_coinbase()
        || transaction.sapling_value_balance().sapling_amount().zatoshis() != SIGNED_SAPLING_VALUE_BALANCE
        || transaction.orchard_value_balance().orchard_amount().zatoshis() != SIGNED_ORCHARD_VALUE_BALANCE
    {
        return Err("constructed coinbase lacks the requested signed shielded components".into());
    }
    Ok(raw)
}

fn policy_era(upgrade: NetworkUpgrade) -> &'static str {
    match upgrade {
        NetworkUpgrade::Genesis | NetworkUpgrade::BeforeOverwinter => "sprout",
        NetworkUpgrade::Overwinter => "overwinter",
        NetworkUpgrade::Sapling => "sapling",
        NetworkUpgrade::Blossom => "blossom",
        NetworkUpgrade::Heartwood => "heartwood",
        NetworkUpgrade::Canopy => "canopy",
        NetworkUpgrade::Nu5 => "nu5",
        NetworkUpgrade::Nu6 => "nu6",
        NetworkUpgrade::Nu6_1 => "nu6_1",
        NetworkUpgrade::Nu6_2 => "nu6_2",
        NetworkUpgrade::Nu6_3 => "nu6_3",
        NetworkUpgrade::Nu7 => "nu7",
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    schema_version: u32,
    command: String,
    raw_block: Option<String>,
    commit: Option<bool>,
    jobs: Option<Value>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SnapshotPage<'a> {
    schema_version: u32,
    outcome: &'static str,
    component: &'a str,
    ordinal: u64,
    entries: &'a [Value],
}

async fn run_primitives(
    profile: PathBuf,
    prefix_index: Option<PathBuf>,
    prefix_only: bool,
    disabled: nu5_primitives::DisabledOperations,
) -> Result<(), String> {
    let mut session = if prefix_only {
        let index = prefix_index.as_deref().ok_or("--sigops-prefix requires --prefix-index")?;
        nu5_primitives::Session::configured_prefix(&profile, index)
    } else {
        nu5_primitives::Session::initialize(&profile, prefix_index.as_deref())
    };
    let stdin = io::stdin();
    let mut stdin = stdin.lock();
    let stdout = io::stdout();
    let mut stdout = stdout.lock();
    let mut respond = |mut reply: Value| {
        if let Some(calls) = &disabled.covered_proof_calls {
            reply["coveredProofCalls"] = json!(calls.get());
        }
        write_frame(&mut stdout, reply)
    };
    let mut line = Vec::new();
    loop {
        line.clear();
        let bytes = (&mut stdin)
            .take((MAX_FRAME_BYTES + 1) as u64)
            .read_until(b'\n', &mut line)
            .map_err(|error| format!("reading transport frame: {error}"))?;
        if bytes == 0 {
            return Ok(());
        }
        if bytes > MAX_FRAME_BYTES || line.last() != Some(&b'\n') {
            if line.last() != Some(&b'\n') {
                loop {
                    let buffered = stdin
                        .fill_buf()
                        .map_err(|error| format!("draining oversized transport frame: {error}"))?;
                    if buffered.is_empty() {
                        break;
                    }
                    let newline = buffered.iter().position(|byte| *byte == b'\n');
                    let consumed = newline.map_or(buffered.len(), |position| position + 1);
                    stdin.consume(consumed);
                    if newline.is_some() {
                        break;
                    }
                }
            }
            respond(primitive_operational("transport", "frame_too_large"))?;
            continue;
        }
        let request: Request = match serde_json::from_slice(&line[..line.len() - 1]) {
            Ok(request) => request,
            Err(error) => {
                respond(primitive_operational("transport", &error.to_string()))?;
                continue;
            }
        };
        if request.schema_version != 2 {
            respond(primitive_operational("transport", "unsupported_schema_version"))?;
            continue;
        }
        match request.command.as_str() {
            "hello" if request.raw_block.is_none() && request.commit.is_none() && request.jobs.is_none() => {
                match &session {
                    Ok(session) => respond(session.hello())?,
                    Err(error) => respond(primitive_operational("initialize", error))?,
                }
            }
            "project" if request.commit.is_none() && request.jobs.is_none() => {
                let Some(raw_block) = request.raw_block else {
                    respond(primitive_operational("transport", "project requires rawBlock"))?;
                    continue;
                };
                match &mut session {
                    Ok(session) => match session.project(&raw_block) {
                        Ok(reply) => respond(reply)?,
                        Err(error) => respond(primitive_operational("project", &error))?,
                    },
                    Err(error) => respond(primitive_operational("initialize", error))?,
                }
            }
            "execute" if request.raw_block.is_none() && request.commit.is_none() => {
                let Some(jobs) = request.jobs else {
                    respond(primitive_operational("transport", "execute requires jobs"))?;
                    continue;
                };
                match &session {
                    Ok(session) => match session.execute(&jobs, &disabled).await {
                        Ok(reply) => respond(reply)?,
                        Err(error) => respond(primitive_operational("execute", &error))?,
                    },
                    Err(error) => respond(primitive_operational("initialize", error))?,
                }
            }
            "close" if request.raw_block.is_none() && request.commit.is_none() && request.jobs.is_none() => {
                respond(json!({ "schemaVersion": 2, "outcome": "closed" }))?;
                return Ok(());
            }
            _ => respond(primitive_operational("transport", "invalid primitive command shape"))?,
        }
    }
}

fn primitive_operational(stage: &str, code: &str) -> Value {
    json!({
        "schemaVersion": 2,
        "outcome": "operational",
        "code": code,
        "stage": stage,
    })
}

fn parse_primitive_arguments(
    arguments: impl Iterator<Item = OsString>,
) -> Result<(PathBuf, Option<PathBuf>, nu5_primitives::DisabledOperations), String> {
    let mut arguments = arguments.collect::<Vec<_>>();
    let mut disabled = nu5_primitives::DisabledOperations::default();
    while let Some(flag) = arguments.last() {
        match flag.to_str() {
            Some("--without-sapling-batch") if !disabled.sapling_batch => disabled.sapling_batch = true,
            Some("--fail-covered-action-proof") if disabled.covered_proof_calls.is_none() => {
                disabled.covered_proof_calls = Some(Default::default());
            }
            _ => break,
        }
        arguments.pop();
    }
    match arguments.as_slice() {
        [flag, profile] if flag == "--profile" => Ok((profile.into(), None, disabled)),
        [flag, profile, index_flag, index] if flag == "--profile" && index_flag == "--prefix-index" =>
            Ok((profile.into(), Some(index.into()), disabled)),
        _ => Err("--primitives requires --profile PATH [--prefix-index PATH] [--without-sapling-batch] [--fail-covered-action-proof]".into()),
    }
}

fn parse_arguments(arguments: impl Iterator<Item = OsString>) -> Result<Arguments, String> {
    let mut profile = None;
    let mut prefix_index = None;
    let mut corpus_root = None;
    let mut lookahead_root = None;
    let mut state_dir = None;
    let mut evidence_dir = None;
    let mut parent_height = None;
    let mut arguments = arguments;
    while let Some(flag) = arguments.next() {
        let flag = flag
            .to_str()
            .ok_or_else(|| "CLI flag is not UTF-8".to_owned())?;
        let value = arguments
            .next()
            .ok_or_else(|| format!("{flag} requires a value"))?;
        match flag {
            "--profile" => set_once(&mut profile, PathBuf::from(value), flag)?,
            "--prefix-index" => set_once(&mut prefix_index, PathBuf::from(value), flag)?,
            "--corpus-root" => set_once(&mut corpus_root, PathBuf::from(value), flag)?,
            "--lookahead-root" => set_once(&mut lookahead_root, PathBuf::from(value), flag)?,
            "--state-dir" => set_once(&mut state_dir, PathBuf::from(value), flag)?,
            "--evidence-dir" => set_once(&mut evidence_dir, PathBuf::from(value), flag)?,
            "--parent-height" => {
                let value = value
                    .to_str()
                    .ok_or_else(|| "--parent-height is not UTF-8".to_owned())?
                    .parse::<u32>()
                    .map_err(|error| format!("invalid --parent-height: {error}"))?;
                set_once(&mut parent_height, value, flag)?;
            }
            _ => return Err(format!("unknown CLI flag {flag:?}")),
        }
    }
    Ok(Arguments {
        profile: profile.ok_or_else(|| "missing --profile".to_owned())?,
        prefix_index: prefix_index.ok_or_else(|| "missing --prefix-index".to_owned())?,
        corpus_root: corpus_root.ok_or_else(|| "missing --corpus-root".to_owned())?,
        lookahead_root: lookahead_root.ok_or_else(|| "missing --lookahead-root".to_owned())?,
        state_dir: state_dir.ok_or_else(|| "missing --state-dir".to_owned())?,
        evidence_dir: evidence_dir.ok_or_else(|| "missing --evidence-dir".to_owned())?,
        parent_height: parent_height.ok_or_else(|| "missing --parent-height".to_owned())?,
    })
}

fn set_once<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() {
        Err(format!("duplicate {flag}"))
    } else {
        Ok(())
    }
}

fn decode_raw(raw: &str) -> Result<Vec<u8>, String> {
    if raw.len() > MAX_FRAME_BYTES.saturating_sub(512) || raw.len() % 2 != 0 {
        return Err("rawBlock is too large or has an odd hex length".into());
    }
    let raw = hex::decode(raw).map_err(|error| format!("rawBlock is not hex: {error}"))?;
    if raw.len() > 2_000_000 {
        return Err("rawBlock exceeds the 2,000,000-byte block bound".into());
    }
    Ok(raw)
}

fn hello(engine: &Engine) -> Value {
    let nu7 = profile::supports_upgrade(engine.profile(), NetworkUpgrade::Nu7);
    json!({
        "schemaVersion": 2,
        "outcome": "ok",
        "stage": "initialize",
        "reasonCode": "ok",
        "profileId": engine.profile().profile_id,
        "profileSha256": engine.profile_sha256(),
        "sourcePin": validation_core::historical::ZEBRA_PIN,
        "parent": { "height": engine.parent_height(), "hash": engine.parent_hash() },
        "checkpointAdmission": engine.admission(),
        "genesis": {
            "hash": engine.profile().consensus.genesis.block_hash,
            "rawSha256": engine.profile().consensus.genesis.raw_sha256,
        },
        "capabilities": {
            "semanticCommit": true,
            "checkpointPrefix": true,
            "persistentState": true,
            "streamedSnapshot": true,
            "equihash200_9": true,
            "nu5": true,
            "nu6": true,
            "nu6_1": true,
            "nu6_2": true,
            "nu6_3": true,
            "nu7": nu7,
            "v4": true,
            "v5": true,
            "v6": true,
            "orchardCircuits": ["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"],
            "nu7BranchId": 0x7719_0ad9u32,
            "nu7HistoryVersion": "V3",
            "nu7ActionCircuit": "PostNu6_3",
            "nu7V4Eligible": false,
            "nu7V5Eligible": nu7,
            "nu7V6Eligible": nu7,
            "preCanopyProvenance": "external_historical_validation_required; zebra_checkpoint_verified",
            "zip216EncodingDomain": "Canopy canonical/settled-compatible bytes only; not historical rejection-language equivalence",
        },
    })
}

fn initialization_failure(error: &InitError) -> Value {
    match error {
        InitError::Unsupported(error) => json!({
            "schemaVersion": 2,
            "outcome": "unsupported",
            "stage": "initialize",
            "reasonCode": "UnsupportedProfile",
            "reason": error.to_string(),
        }),
        InitError::Operational(reason) => json!({
            "schemaVersion": 2,
            "outcome": "operational",
            "stage": "initialize",
            "reasonCode": "initialization_failed",
            "reason": reason,
        }),
    }
}

fn invalid_command_shape(stdout: &mut impl Write, command: &str) -> Result<(), String> {
    write_frame(stdout, json!({
        "schemaVersion": 2,
        "outcome": "operational",
        "stage": "transport",
        "reasonCode": "invalid_command_shape",
        "command": command,
    }))
}

async fn write_snapshot(
    stdout: &mut impl Write,
    snapshot: snapshot::Snapshot<'_>,
) -> Result<(), String> {
    write_frame(stdout, json!({
        "schemaVersion": 2,
        "outcome": "snapshot_begin",
        "state": snapshot.metadata(),
        "storedNsmValueBalance": snapshot.stored_nsm_value_balance(),
    }))?;
    snapshot
        .visit_pages(|component, ordinal, entries| {
            write_frame(
                stdout,
                SnapshotPage {
                    schema_version: 2,
                    outcome: "snapshot_page",
                    component,
                    ordinal,
                    entries,
                },
            )
        })
        .await?;
    write_frame(stdout, json!({
        "schemaVersion": 2,
        "outcome": "snapshot_end",
        "counts": snapshot.counts(),
    }))
}

fn write_frame<T: Serialize>(stdout: &mut impl Write, value: T) -> Result<(), String> {
    serde_json::to_writer(&mut *stdout, &value)
        .map_err(|error| format!("encoding transport response: {error}"))?;
    stdout
        .write_all(b"\n")
        .and_then(|_| stdout.flush())
        .map_err(|error| format!("writing transport response: {error}"))
}
