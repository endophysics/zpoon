use anyhow::{anyhow, bail, ensure, Context, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Hash, Height},
    parameters::{
        subsidy::{funding_stream_address, FundingStreamReceiver, ParameterSubsidy},
        testnet::{
            ConfiguredActivationHeights, ConfiguredCheckpoints, ConfiguredFundingStreamRecipient,
            ConfiguredFundingStreams, ConfiguredLockboxDisbursement, Parameters,
        },
        Magic, Network, NetworkKind, NetworkUpgrade,
    },
    sapling, sprout,
    transparent::Address,
    work::difficulty::{CompactDifficulty, ParameterDifficulty},
};

fn number(v: &Value, key: &str) -> Result<u32> {
    Ok(u32::try_from(
        v.get(key)
            .and_then(Value::as_u64)
            .with_context(|| format!("missing {key}"))?,
    )?)
}
fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v.get(key)
        .and_then(Value::as_str)
        .with_context(|| format!("missing {key}"))
}
fn array<'a>(v: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    v.get(key)
        .and_then(Value::as_array)
        .with_context(|| format!("missing {key}"))
}
fn address(encoded: &str, script: &str) -> Result<Address> {
    let address: Address = encoded
        .parse()
        .map_err(|e| anyhow!("invalid transparent address: {e}"))?;
    ensure!(
        address.network_kind() == NetworkKind::Testnet
            && hex::encode(address.script().as_raw_bytes()) == script,
        "address/script mismatch"
    );
    Ok(address)
}
fn receiver(id: u32) -> Result<FundingStreamReceiver> {
    use FundingStreamReceiver::*;
    Ok(match id {
        0 => Ecc,
        1 => ZcashFoundation,
        2 => MajorGrants,
        3 => Deferred,
        _ => bail!("unsupported funding receiver {id}"),
    })
}
fn receiver_name(receiver: FundingStreamReceiver) -> &'static str {
    use FundingStreamReceiver::*;
    match receiver {
        Ecc => "ecc",
        ZcashFoundation => "foundation",
        MajorGrants => "major_grants",
        Deferred => "deferred",
        FutureDevAndLegalDefenseFund => "fdldf",
    }
}

pub(super) fn build(profile: &Value, checkpoints: Vec<(Height, Hash)>) -> Result<(Network, Value)> {
    let net = &profile["network"];
    let c = &profile["consensus"];
    let a = &c["activations"];
    let p = &c["pow"];
    let s = &c["subsidy"];
    let n = &c["nu7"];
    let activation = match text(profile, "profileId")? {
        "configured-regtest-nu7" if a.get("nu8").is_none() => 600,
        _ => number(a, "nu8")?,
    };
    ensure!(
        text(net, "kind")? == "configured_regtest"
            && text(net, "addressNetwork")? == "testnet"
            && net["zebraCompatible"] == true,
        "unsupported network kind"
    );
    ensure!(activation > number(a, "nu7")?, "unordered NU8 schedule");
    ensure!(
        p["equihashN"] == 200
            && p["equihashK"] == 9
            && p["powLimit"] == "0f0f0f0000000000000000000000000000000000000000000000000000000000"
            && p["averagingWindow"] == 17
            && p["maxAdjustUp"] == 16
            && p["maxAdjustDown"] == 32
            && p["preBlossomSpacing"] == 150
            && p["postBlossomSpacing"] == 75
            && p["noRetargeting"] == false
            && p["minDifficultyAfterParentHeight"] == 299187,
        "unsupported proof-of-work profile"
    );
    ensure!(
        number(a, "canopy")? == 106
            && checkpoints.len() == 106
            && checkpoints
                .iter()
                .enumerate()
                .all(|(i, (h, _))| h.0 as usize == i),
        "checkpoints must be the explicit 0..105 original prefix"
    );
    let genesis: Hash = text(&c["genesis"], "blockHash")?
        .parse()
        .map_err(|e| anyhow!("invalid genesis: {e}"))?;
    ensure!(checkpoints[0].1 == genesis, "checkpoint genesis mismatch");
    let magic: [u8; 4] = hex::decode(text(net, "magic")?)?
        .try_into()
        .map_err(|_| anyhow!("invalid magic length"))?;
    let activations = ConfiguredActivationHeights {
        before_overwinter: Some(1),
        overwinter: Some(number(a, "overwinter")?),
        sapling: Some(number(a, "sapling")?),
        blossom: Some(number(a, "blossom")?),
        heartwood: Some(number(a, "heartwood")?),
        canopy: Some(number(a, "canopy")?),
        nu5: Some(number(a, "nu5")?),
        nu6: Some(number(a, "nu6")?),
        nu6_1: Some(number(a, "nu6_1")?),
        nu6_2: Some(number(a, "nu6_2")?),
        nu6_3: Some(number(a, "nu6_3")?),
        nu7: Some(number(a, "nu7")?),
        nu8: Some(activation),
        ..Default::default()
    };
    let mut groups: BTreeMap<(u32, u32), Vec<&Value>> = BTreeMap::new();
    for stream in array(s, "fundingStreams")? {
        ensure!(
            stream["denominator"] == 100,
            "unsupported funding denominator"
        );
        groups
            .entry((number(stream, "startHeight")?, number(stream, "endHeight")?))
            .or_default()
            .push(stream);
    }
    let mut funding = Vec::new();
    for ((start, end), streams) in groups {
        ensure!(start < end, "empty funding range");
        let cuts = if start < activation && activation < end {
            vec![(start, activation), (activation, end)]
        } else {
            vec![(start, end)]
        };
        for (lo, hi) in cuts {
            let mut recipients = Vec::new();
            let mut ids = Vec::new();
            for stream in &streams {
                let id = number(stream, "id")?;
                ensure!(!ids.contains(&id), "duplicate funding receiver");
                ids.push(id);
                let mut dest = receiver(id)?;
                let source = array(stream, "recipients")?;
                let addresses = if id == 3 {
                    ensure!(
                        source.len() == 1 && source[0]["kind"] == "deferred",
                        "invalid deferred recipient"
                    );
                    None
                } else {
                    let mut addresses = Vec::new();
                    for entry in source {
                        ensure!(
                            entry["kind"] == "transparent",
                            "invalid transparent recipient"
                        );
                        let encoded = text(entry, "encoded")?;
                        address(encoded, text(entry, "scriptPubKey")?)?;
                        addresses.push(encoded.to_owned());
                    }
                    ensure!(!addresses.is_empty(), "empty funding addresses");
                    if id == 2 && lo >= activation {
                        dest = FundingStreamReceiver::FutureDevAndLegalDefenseFund;
                        None
                    } else {
                        Some(addresses)
                    }
                };
                recipients.push(ConfiguredFundingStreamRecipient {
                    receiver: dest,
                    numerator: u64::from(number(stream, "numerator")?),
                    addresses,
                });
            }
            funding.push(ConfiguredFundingStreams {
                height_range: Some(Height(lo)..Height(hi)),
                recipients: Some(recipients),
            });
        }
    }
    let mut disbursements = Vec::new();
    for d in array(s, "lockboxDisbursements")? {
        let encoded = text(d, "address")?;
        address(encoded, text(d, "scriptPubKey")?)?;
        let value = d["value"].as_u64().context("missing disbursement value")?;
        disbursements.push(ConfiguredLockboxDisbursement {
            address: encoded.to_owned(),
            amount: Amount::<NonNegative>::try_from(value)?,
        });
    }
    let compact = CompactDifficulty::from_bytes_in_display_order(&0x200f0f0fu32.to_be_bytes())
        .map_err(|_| anyhow!("invalid compact target"))?;
    let target = compact.to_expanded().context("invalid expanded target")?;
    let orchard = number(c, "orchardRestrictionStart")?;
    let network = Parameters::build()
        .with_network_name(text(net, "name")?)?
        .with_network_magic(Magic(magic))?
        .with_genesis_hash(genesis)?
        .with_activation_heights(activations)?
        .with_slow_start_interval(Height(number(s, "slowStartInterval")?))
        .with_halving_interval(i64::from(number(s, "preBlossomHalvingInterval")?))?
        .with_funding_streams(funding)
        .with_target_difficulty_limit(target)?
        .with_disable_pow(false)
        .with_unshielded_coinbase_spends(
            !s["coinbaseMustBeShielded"]
                .as_bool()
                .context("missing coinbase shielding")?,
        )
        .with_initial_nsm_value_balance(Amount::<NonNegative>::try_from(
            n["initialNsmValueBalance"]
                .as_u64()
                .context("missing NSM seed")?,
        )?)
        .with_nsm_reissuance_height(Height(number(n, "nsmReissuanceHeight")?))
        .with_lockbox_disbursements(disbursements)
        .with_checkpoints(ConfiguredCheckpoints::HeightsAndHashes(checkpoints.clone()))?
        .with_temporary_orchard_disabling_soft_fork_height(Height(orchard))
        .to_network()?;
    ensure!(
        !network.disable_pow() && !network.is_regtest(),
        "unexpected network proof-of-work semantics"
    );
    let upgrades = [
        ("genesis", NetworkUpgrade::Genesis),
        ("before_overwinter", NetworkUpgrade::BeforeOverwinter),
        ("overwinter", NetworkUpgrade::Overwinter),
        ("sapling", NetworkUpgrade::Sapling),
        ("blossom", NetworkUpgrade::Blossom),
        ("heartwood", NetworkUpgrade::Heartwood),
        ("canopy", NetworkUpgrade::Canopy),
        ("nu5", NetworkUpgrade::Nu5),
        ("nu6", NetworkUpgrade::Nu6),
        ("nu6_1", NetworkUpgrade::Nu6_1),
        ("nu6_2", NetworkUpgrade::Nu6_2),
        ("nu6_3", NetworkUpgrade::Nu6_3),
        ("nu7", NetworkUpgrade::Nu7),
        ("nu8", NetworkUpgrade::Nu8),
    ];
    let schedule: BTreeMap<_,_> = upgrades.into_iter().map(|(name, upgrade)| (name, json!({"height": upgrade.activation_height(&network).map(|h| h.0), "branchId": upgrade.branch_id().map(|id| format!("{:08x}", u32::from(id))), "spacing": upgrade.target_spacing().num_seconds(), "window": upgrade.averaging_window()}))).collect();
    let observed_streams: Vec<_> = network.all_funding_streams().iter().map(|group| {
        let mut recipients: Vec<_> = group.recipients().iter().map(|(&id, r)| json!({"receiver":receiver_name(id),"numerator":r.numerator(),"addresses":r.addresses().iter().map(|a| json!({"address":a.to_string(),"script":hex::encode(a.script().as_raw_bytes())})).collect::<Vec<_>>()})).collect();
        recipients.sort_by(|a,b| a["receiver"].as_str().cmp(&b["receiver"].as_str()));
        json!({"start":group.height_range().start.0,"end":group.height_range().end.0,"recipients":recipients})
    }).collect();
    let selected: Vec<_> = (106..=636.max(activation.saturating_add(1)))
        .map(|h| {
            let entries: Vec<_> = [
                FundingStreamReceiver::Ecc,
                FundingStreamReceiver::ZcashFoundation,
                FundingStreamReceiver::MajorGrants,
            ]
            .into_iter()
            .filter_map(|r| {
                funding_stream_address(Height(h), &network, r)
                    .map(|a| json!({"receiver":receiver_name(r),"address":a.to_string()}))
            })
            .collect();
            json!({"height":h,"addresses":entries})
        })
        .collect();
    ensure!(
        network
            .checkpoint_list()
            .iter_cloned()
            .eq(checkpoints.iter().copied()),
        "effective checkpoints differ from supplied prefix"
    );
    let observed_checkpoints: Vec<_> = network
        .checkpoint_list()
        .iter_cloned()
        .map(|(h, hash)| json!({"height":h.0,"hash":hash.to_string()}))
        .collect();
    let empty_sprout = sprout::tree::NoteCommitmentTree::default();
    let empty_sapling = sapling::tree::NoteCommitmentTree::default();
    let empty_trees = json!({"sproutRoot":hex::encode(empty_sprout.root().bytes_in_display_order()),"saplingRoot":hex::encode(empty_sapling.root().bytes_in_display_order()),"saplingFrontier":hex::encode(empty_sapling.to_rpc_bytes())});
    let payout: Vec<_> = network.lockbox_disbursements(Height(number(a,"nu6_1")?)).into_iter().map(|(addr, amount)| json!({"address":addr.to_string(),"script":hex::encode(addr.script().as_raw_bytes()),"value":u64::from(amount)})).collect();
    let founders: Vec<_> = network.founder_address_list().iter().map(|encoded| {
        let address: Address = encoded.parse().expect("Zebra founder address parses");
        json!({"address":address.to_string(),"scriptPubKey":hex::encode(address.script().as_raw_bytes())})
    }).collect();
    let result = json!({"name":network.to_string(),"magic":hex::encode(network.magic().0),"kind":format!("{:?}",network.kind()),"regtest":network.is_regtest(),"genesis":network.genesis_hash().to_string(),"emptyTrees":empty_trees,"powDisabled":network.disable_pow(),"powLimit":network.target_difficulty_limit().to_string(),"schedule":schedule,"slowStart":network.slow_start_interval().0,"preHalving":network.pre_blossom_halving_interval(),"postHalving":network.post_blossom_halving_interval(),"postNu7Halving":network.post_nu7_halving_interval(),"fundingPeriod":network.funding_stream_address_change_interval(),"coinbaseUnshielded":network.should_allow_unshielded_coinbase_spends(),"nsmSeed":u64::from(network.initial_nsm_value_balance()),"nsmReissuance":network.nsm_reissuance_height().map(|h|h.0),"orchardRestriction":network.temporary_orchard_disabling_soft_fork_height().map(|h|h.0),"mandatoryCheckpoint":network.mandatory_checkpoint_height().0,"checkpoints":observed_checkpoints,"funding":observed_streams,"selectedAddresses":selected,"lockboxDisbursements":payout,"founders":founders});
    Ok((network, result))
}
