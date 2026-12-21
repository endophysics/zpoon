//! Partial Zebra component observations, not block or transaction acceptance.
//! The configured network reproduces the selected profile only at heights >= 479,
//! where its funding streams and disbursements have already expired. It is not a
//! claim of equivalent genesis, checkpoint, PoW or earlier funding configuration.
use anyhow::{bail, Context, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{collections::HashMap, io::Cursor, sync::Arc};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{self, Block, Height},
    parameters::{
        subsidy,
        testnet::{ConfiguredActivationHeights, RegtestParameters},
        Network, NetworkUpgrade,
    },
    serialization::ZcashDeserialize,
    transaction::Transaction,
    transparent,
    value_balance::ValueBalance,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Member {
    transaction: String,
    previous_values: Vec<u64>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    network: String,
    height: u32,
    parent_nsm: u64,
    fees: u64,
    #[serde(default)]
    transaction: Option<String>,
    #[serde(default)]
    previous_values: Vec<u64>,
    #[serde(default)]
    members: Vec<Member>,
}

pub(super) fn network(name: &str, height: u32) -> Result<Option<Network>> {
    Ok(Some(match name {
        "mainnet" => Network::Mainnet,
        "testnet" => Network::new_default_testnet(),
        "configured" if height >= 479 => {
            let heights = ConfiguredActivationHeights {
                overwinter: Some(2),
                sapling: Some(4),
                blossom: Some(6),
                heartwood: Some(8),
                canopy: Some(106),
                nu5: Some(108),
                nu6: Some(280),
                nu6_1: Some(296),
                nu6_2: Some(412),
                nu6_3: Some(420),
                nu7: Some(480),
                nu8: Some(600),
                ..Default::default()
            };
            Network::new_configured_testnet(
                zebra_chain::parameters::testnet::Parameters::new_regtest(RegtestParameters {
                    activation_heights: heights,
                    initial_nsm_value_balance: Some(20001u64.try_into()?),
                    nsm_reissuance_height: Some(Height(600)),
                    ..Default::default()
                })?,
            )
        }
        "configured" => return Ok(None),
        _ => bail!("unknown network"),
    }))
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let input: Input = serde_json::from_value(input)?;
    let height = Height::try_from(input.height).map_err(anyhow::Error::msg)?;
    let parent: Amount<NonNegative> = input
        .parent_nsm
        .try_into()
        .context("parent NSM out of range")?;
    let fees: Amount<NonNegative> = input.fees.try_into().context("fees out of range")?;
    let Some(net) = network(&input.network, input.height)? else {
        return Ok(json!({"status":"unsupported","stage":"configuration"}));
    };
    if input.transaction.is_none()
        && (!input.previous_values.is_empty() || !input.members.is_empty())
    {
        return Ok(json!({"status":"precondition","stage":"spent_outputs"}));
    }
    let nu = NetworkUpgrade::current(&net, height);
    // The production helper assumes an empty pre-activation reserve.
    if NetworkUpgrade::Nu7.activation_height(&net) == Some(height) && input.parent_nsm != 0 {
        return Ok(json!({"status":"precondition","stage":"parent_nsm"}));
    }
    let mut pools = ValueBalance::<NonNegative>::zero();
    pools.set_nsm_amount(parent);
    let scheduled = subsidy::scheduled_block_subsidy(height, &net)?;
    let total = subsidy::block_subsidy_with_parent_pools(height, &net, pools)?;
    let additional = subsidy::additional_block_subsidy(
        height,
        &net,
        subsidy::nsm_value_balance_before(height, &net, parent),
    );
    let contribution = subsidy::nsm_fee_contribution(height, &net, fees);
    let nsm_change = subsidy::nsm_value_balance_change(height, &net, pools, fees)?;
    let mut funding: Vec<_> = subsidy::funding_stream_values(height, &net, total)?
        .into_iter()
        .map(|(receiver, amount)| (format!("{receiver:?}"), u64::from(amount)))
        .collect();
    funding.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let deposits: Vec<_> = subsidy::v7_lockbox_deposits(height, &net, total)?
        .into_iter()
        .map(|(id, amount)| (id, u64::from(amount)))
        .collect();
    let mut result = json!({"status":"ok", "network":input.network, "height":input.height,
        "upgrade":format!("{nu:?}"), "branch":nu.branch_id().map(|b| b.to_string()),
        "scheduled":u64::from(scheduled), "additional":u64::from(additional),
        "subsidy":u64::from(total), "contribution":u64::from(contribution),
        "nsm_change":nsm_change.zatoshis(), "funding":funding, "deposits":deposits,
        "transaction":null});
    if let Some(encoded) = input.transaction {
        let bytes = hex::decode(&encoded).context("transaction is not hex")?;
        let mut cursor = Cursor::new(bytes.as_slice());
        let tx = match Transaction::zcash_deserialize(&mut cursor) {
            Ok(tx) if cursor.position() == bytes.len() as u64 => tx,
            _ => return Ok(json!({"status":"refused","stage":"codec"})),
        };
        if tx.has_pq_transparent_data() {
            return Ok(json!({"status":"unsupported","stage":"pq_transparent_data"}));
        }
        let coinbase = tx.is_coinbase();
        let declared_fee = tx
            .value_pool_deltas()
            .value_delta(zcash_primitives::transaction::zip248::BundleType::FEE)
            .map(i64::from);
        let coinbase_fields = tx.coinbase_bundle().map(|bundle| {
            json!({
                "height":u32::from(bundle.block_height()), "subsidy":u64::from(bundle.block_subsidy()),
                "deposits":bundle.lockbox_deposits().iter()
                    .map(|(id, amount)| (id.to_u64(), u64::from(*amount))).collect::<Vec<_>>()
            })
        });
        if coinbase && tx.coinbase_height() != Some(height) {
            return Ok(json!({"status":"precondition","stage":"coinbase_height"}));
        }
        let inputs = tx.inputs();
        let outpoints: Vec<_> = inputs.iter().filter_map(|input| input.outpoint()).collect();
        if outpoints.len() != input.previous_values.len() {
            return Ok(json!({"status":"precondition","stage":"spent_outputs"}));
        }
        let mut utxos: HashMap<transparent::OutPoint, transparent::Utxo> = HashMap::new();
        for (outpoint, &value) in outpoints.iter().zip(&input.previous_values) {
            let value: Amount<NonNegative> =
                value.try_into().context("spent value out of range")?;
            let output = transparent::Output::new(value, transparent::Script::new(&[]));
            let utxo = transparent::Utxo::new(output, Height(1), false);
            if utxos.insert(*outpoint, utxo).is_some() {
                return Ok(json!({"status":"precondition","stage":"duplicate_outpoint"}));
            }
        }
        let balance = tx.value_balance(&utxos)?;
        let gross_fee = if coinbase {
            None
        } else {
            match balance.remaining_transaction_value() {
                Ok(fee) => Some(fee.zatoshis()),
                Err(_) => return Ok(json!({"status":"refused","stage":"remaining_value"})),
            }
        };
        let mut check = Value::Null;
        if !coinbase && !input.members.is_empty() {
            return Ok(json!({"status":"precondition","stage":"block_coinbase"}));
        }
        if coinbase {
            let mut transactions = vec![Arc::new(tx)];
            let mut member_observations = Vec::new();
            for member in &input.members {
                let bytes =
                    hex::decode(&member.transaction).context("member transaction is not hex")?;
                let mut cursor = Cursor::new(bytes.as_slice());
                let member_tx = match Transaction::zcash_deserialize(&mut cursor) {
                    Ok(tx) if cursor.position() == bytes.len() as u64 => tx,
                    _ => return Ok(json!({"status":"refused","stage":"member_codec"})),
                };
                if member_tx.is_coinbase() {
                    return Ok(json!({"status":"precondition","stage":"member_coinbase"}));
                }
                if member_tx.has_pq_transparent_data() {
                    return Ok(json!({"status":"unsupported","stage":"pq_transparent_data"}));
                }
                let inputs = member_tx.inputs();
                let outpoints: Vec<_> =
                    inputs.iter().filter_map(|input| input.outpoint()).collect();
                if outpoints.len() != member.previous_values.len() {
                    return Ok(json!({"status":"precondition","stage":"spent_outputs"}));
                }
                for (outpoint, &value) in outpoints.iter().zip(&member.previous_values) {
                    let value: Amount<NonNegative> =
                        value.try_into().context("spent value out of range")?;
                    let output = transparent::Output::new(value, transparent::Script::new(&[]));
                    if utxos
                        .insert(*outpoint, transparent::Utxo::new(output, Height(1), false))
                        .is_some()
                    {
                        return Ok(json!({"status":"precondition","stage":"duplicate_outpoint"}));
                    }
                }
                let balance = member_tx.value_balance(&utxos)?;
                let fee = match balance.remaining_transaction_value() {
                    Ok(fee) => fee.zatoshis(),
                    Err(_) => return Ok(json!({"status":"refused","stage":"remaining_value"})),
                };
                let declared = member_tx
                    .value_pool_deltas()
                    .value_delta(zcash_primitives::transaction::zip248::BundleType::FEE)
                    .map(i64::from);
                member_observations.push(json!({"bytes":member.transaction,
                    "previous_values":member.previous_values, "version":member_tx.version(),
                    "gross_fee":fee,"declared_fee":declared,
                    "nsm_delta":balance.nsm_amount().zatoshis()}));
                transactions.push(Arc::new(member_tx));
            }
            let block = Block {
                header: Arc::clone(&block::genesis::regtest_genesis_block().header),
                transactions,
            };
            let actual_fees = block.transaction_fees(&utxos)?;
            let checked_fees = if input.members.is_empty() {
                fees
            } else {
                actual_fees
            };
            let subsidy_check = subsidy::subsidy_is_valid(&block, &net, total);
            let fee_check = match &subsidy_check {
                Ok(deferred) => Some(
                    subsidy::miner_fees_are_valid(
                        &block.transactions[0],
                        height,
                        checked_fees,
                        total,
                        *deferred,
                        &net,
                    )
                    .is_ok(),
                ),
                Err(_) => None,
            };
            let effects = if let Ok(deferred) = &subsidy_check {
                let (change, block_fees) =
                    block.chain_value_pool_change_and_fees(&utxos, *deferred, &net, pools)?;
                let installed = pools.add_chain_value_pool_change(change)?;
                Some(json!({
                    "gross_fees": block_fees.map(u64::from),
                    "change": [change.transparent_amount().zatoshis(), change.sprout_amount().zatoshis(),
                        change.sapling_amount().zatoshis(), change.orchard_amount().zatoshis(),
                        change.deferred_amount().zatoshis(), change.ironwood_amount().zatoshis(),
                        change.nsm_amount().zatoshis(), change.fdldf_amount().zatoshis()],
                    "installed": [installed.transparent_amount().zatoshis(), installed.sprout_amount().zatoshis(),
                        installed.sapling_amount().zatoshis(), installed.orchard_amount().zatoshis(),
                        installed.deferred_amount().zatoshis(), installed.ironwood_amount().zatoshis(),
                        installed.nsm_amount().zatoshis(), installed.fdldf_amount().zatoshis()]
                }))
            } else {
                None
            };
            check =
                json!({"subsidy":subsidy_check.is_ok(), "miner_fees":fee_check, "effects":effects});
            if !input.members.is_empty() {
                check["members"] = json!(member_observations);
            }
        }
        result["transaction"] = json!({"bytes":encoded, "version":
            u32::from_le_bytes(bytes[0..4].try_into().unwrap()) & 0x7fff_ffff,
            "coinbase":coinbase, "gross_fee":gross_fee, "previous_values":input.previous_values,
            "declared_fee":declared_fee, "coinbase_fields":coinbase_fields,
            "nsm_delta":balance.nsm_amount().zatoshis(), "coinbase_checks":check});
    }
    Ok(result)
}
