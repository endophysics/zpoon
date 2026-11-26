//! Configured monetary and branch witnesses built on the continuous historical fixture.

use super::*;

const HALVING: u32 = 282;
const ROTATION: u32 = 288;
const EXPIRY: u32 = 292;

pub(super) async fn pre_nu6_underclaim(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    template: &CandidateTemplate,
    coinbase: &Transaction,
) -> Result<Arc<Transaction>> {
    reject_coinbase(engine, controls, template, "pre-nu6-overclaim", "subsidy", change_miner(coinbase, 1)?).await?;
    reject_coinbase(engine, controls, template, "pre-nu6-false-nu6-height", "coinbase_height",
        coinbase_with_height_claim(coinbase, template.candidate_height.0 + 1)?).await?;
    change_miner(coinbase, -1)
}
pub(super) struct Nu6State {
    pub(super) orchard: OwnedOrchard,
    pub(super) commitments: Vec<orchard::tree::MerkleHashOrchard>,
}


#[allow(clippy::too_many_arguments)]
pub(super) async fn extend(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    controls: &mut Vec<PendingControl>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    key: &TransparentKey,
    activation: u32,
    boundary: u32,
    withdrawals: &SproutWithdrawals,
    retained: OwnedOrchard,
    prefix_commitments: [orchard::tree::MerkleHashOrchard; 2],
) -> Result<Nu6State> {
    ensure((activation, boundary) == (280, 296), "unexpected configured monetary fixture schedule")?;
    let template = next_template(engine, clock).await?;
    require_template_height(&template, activation)?;
    let previous_epoch_root = template.parent_history_root;
    let transparent = transparent_coinbase(engine.network(), &template, 0xa0, &key.address)?;
    reject_coinbase(engine, controls, &template, "nu6-false-nu5-height", "coinbase_height",
        coinbase_with_height_claim(&transparent, activation - 1)?).await?;

    let [first, second] = prefix_commitments;
    let retained_commitment = retained.commitment;
    let prior = [first, second, retained_commitment];
    let (coinbase, opened) = orchard_coinbase(engine.network(), &template, 0xa1, true, &key.address, &prior)?;
    let raw = serialize_block(&candidate(&template, vec![coinbase])?)?;
    append_accepted(engine, output, index, raw, activation).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, activation + 1)?;
    let prior = [first, second, retained_commitment, opened.commitment];
    let (anchor, path) = orchard_witness(&prior, 2)?;
    let retained = OwnedOrchard { anchor, path, ..retained };
    let sapling = Zatoshis::from_u64(1).map_err(display)?;
    let change = split_value(retained.value, 2, 0)?;
    let to_transparent = subtract_value(subtract_value(retained.value, change)?, sapling)?;
    let (v5, retained, previous) = orchard_spend_to_transparent(engine.network(), &template, &retained,
        change, to_transparent, &key.address, 0xa2, &prior, Some(sapling))?;
    let v4 = v4_transparent_spend(engine.network(), &template, &previous, key, 0xa3)?;
    let sprout = withdrawals.good.clone();
    let sprout_fee = sprout.input_values_from_sprout().into_iter().sum::<i64>()
        - sprout.output_values_to_sprout().into_iter().sum::<i64>()
        - sprout.transparent_bundle().ok_or("withdrawal lacks transparent effects")?.vout.iter()
            .map(|out| u64::from(out.value()) as i64).sum::<i64>();
    ensure(sprout_fee > 0, "positive Sprout withdrawal must pay a derived fee")?;
    let fees = TRANSPARENT_SPEND_FEE as i64 + sprout_fee;
    let base = transparent_coinbase(engine.network(), &template, 0xa4, &key.address)?;
    let coinbase = change_miner(&base, fees)?;
    let block = candidate(&template, vec![coinbase.clone(), v5, v4, sprout])?;
    let original = serialize_block(&block)?;
    for (name, delta) in [("nu6-underclaim-one", -1), ("nu6-overclaim-one", 1)] {
        let mut altered = block.clone();
        altered.transactions[0] = change_miner(&coinbase, delta)?;
        recommit_and_mine(&mut altered, template.parent_history_root)?;
        controls.push(rejected_control(engine, name, &template, serialize_block(&altered)?, "subsidy", None).await?);
    }
    let mut old = block.clone();
    recommit_and_mine(&mut old, previous_epoch_root)?;
    controls.push(rejected_control(engine, "nu6-old-history-root", &template, serialize_block(&old)?,
        "history_reset", None).await?);
    controls.push(rejected_control(engine, "nu6-wrong-v5-branch", &template,
        replace_v5_branch_id(&original, 1, BranchId::Nu5, template.parent_history_root)?,
        "nu5_branch_id", None).await?);
    for (name, transaction, target, kind) in [
        ("nu6-old-v4-authorization", withdrawals.old_branch_authorization.as_ref()
            .ok_or("NU6 source did not sign the old-branch control")?, "joinsplit_signature", 2),
        ("nu6-malformed-sprout-proof", &withdrawals.malformed, "sprout_groth16", 5),
    ] {
        let mut altered = block.clone();
        *altered.transactions.last_mut().ok_or("missing withdrawal")? = transaction.clone();
        recommit_and_mine(&mut altered, template.parent_history_root)?;
        controls.push(rejected_control(engine, name, &template, serialize_block(&altered)?, target, Some(kind)).await?);
    }
    controls.push(rejected_control(engine, "nu6-malformed-orchard-proof", &template,
        mutate_orchard_field(&original, 1, OrchardField::Proof, template.parent_history_root)?,
        "orchard_proof", Some(11)).await?);
    append_accepted(engine, output, index, original, activation + 1).await?;

    for height in activation + 2..boundary {
        let template = next_template(engine, clock).await?;
        require_template_height(&template, height)?;
        let mut coinbase = transparent_coinbase(engine.network(), &template, 0xa5, &key.address)?;
        match height {
            HALVING => {
                let subsidy = |h| block_subsidy_with_parent_pools(Height(h), engine.network(), template.parent_pools)
                    .map(|amount| amount.zatoshis()).map_err(display);
                let old_minus_new = subsidy(height - 1)? - subsidy(height)?;
                ensure(old_minus_new > 0, "fixture did not reach the expected halving")?;
                let old_reward = change_miner(&coinbase, old_minus_new)?;
                let deferred = contribution(engine.network(), &template, Height(height))?;
                reject_coinbase(engine, controls, &template, "nu6-old-subsidy", "subsidy", old_reward).await?;
                reject_coinbase(engine, controls, &template, "nu6-deferred-allocated-to-miner", "subsidy",
                    change_miner(&coinbase, deferred)?).await?;
            }
            h if h == HALVING + 1 => {
                let outputs = coinbase_outputs(&coinbase)?;
                ensure(outputs.len() == 2, "expected exactly one required direct output")?;
                let direct = &outputs[1];
                let direct_value = u64::from(direct.value()) as i64;
                for (name, replacement, compensation) in [
                    ("nu6-missing-direct-payment", None, direct_value),
                    ("nu6-wrong-direct-script", Some(TxOut::new(direct.value(), key.address.script().into())), 0),
                    ("nu6-wrong-direct-value", Some(with_value_delta(direct, -1)?), 1),
                ] {
                    let mut outputs = vec![with_value_delta(&outputs[0], compensation)?];
                    outputs.extend(replacement);
                    reject_coinbase(engine, controls, &template, name, "funding_stream", rebuild(&coinbase, outputs)?).await?;
                }
                coinbase = rebuild(&coinbase, vec![with_value_delta(&outputs[0], -direct_value)?, direct.clone(), direct.clone()])?;
            }
            ROTATION => {
                let old_address = funding_stream_address(Height(height - 1), engine.network(), FundingStreamReceiver::MajorGrants)
                    .ok_or("recipient before rotation is missing")?;
                let old_script = TransparentAddress::try_from(*old_address).map_err(display)?.script();
                let mut outputs = coinbase_outputs(&coinbase)?.to_vec();
                ensure(outputs.len() == 2, "expected one rotated direct output")?;
                let old = TxOut::new(outputs[1].value(), old_script.into());
                ensure(old.script_pubkey() != outputs[1].script_pubkey(), "configured address did not rotate")?;
                outputs[1] = old;
                reject_coinbase(engine, controls, &template, "nu6-stale-recipient", "funding_stream", rebuild(&coinbase, outputs)?).await?;
            }
            EXPIRY => {
                let stale = contribution(engine.network(), &template, Height(height - 1))?;
                reject_coinbase(engine, controls, &template, "nu6-stale-contribution", "subsidy", change_miner(&coinbase, -stale)?).await?;
            }
            h if h == EXPIRY + 1 => {
                reject_coinbase(engine, controls, &template, "nu6-tail-underclaim", "subsidy", change_miner(&coinbase, -1)?).await?;
            }
            h if h == boundary - 1 => {
                reject_coinbase(engine, controls, &template, "nu6-false-nu61-height", "coinbase_height",
                    coinbase_with_height_claim(&coinbase, boundary)?).await?;
            }
            _ => {}
        }
        let raw = serialize_block(&candidate(&template, vec![coinbase])?)?;
        append_accepted(engine, output, index, raw, height).await?;
    }

    Ok(Nu6State {
        commitments: vec![
            first,
            second,
            retained_commitment,
            opened.commitment,
            retained.commitment,
        ],
        orchard: retained,
    })
}

fn contribution(network: &Network, template: &CandidateTemplate, height: Height) -> Result<i64> {
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools).map_err(display)?;
    let values = funding_stream_values(height, network, subsidy).map_err(display)?;
    let value = values.get(&FundingStreamReceiver::Deferred).ok_or("fixture requires a positive deferred allocation")?;
    ensure(value.zatoshis() > 0, "fixture requires a positive deferred allocation")?;
    Ok(value.zatoshis())
}

fn coinbase_outputs(tx: &Transaction) -> Result<&[TxOut]> {
    Ok(&tx.transparent_bundle().ok_or("coinbase lacks transparent effects")?.vout)
}

fn rebuild(tx: &Transaction, outputs: Vec<TxOut>) -> Result<Arc<Transaction>> {
    let inputs = tx.inputs();
    let [zebra_chain::transparent::Input::Coinbase { height, .. }] = inputs.as_slice() else {
        return Err("coinbase lacks contextual height".into());
    };
    rebuild_transparent_coinbase(tx, height.0, outputs)
}

fn with_value_delta(output: &TxOut, delta: i64) -> Result<TxOut> {
    let value = u64::from(output.value()).checked_add_signed(delta).ok_or("fixture output amount overflow")?;
    Ok(TxOut::new(Zatoshis::from_u64(value).map_err(display)?, output.script_pubkey().clone()))
}

fn change_miner(tx: &Transaction, delta: i64) -> Result<Arc<Transaction>> {
    let mut outputs = coinbase_outputs(tx)?.to_vec();
    let miner = outputs.first_mut().ok_or("fixture coinbase has no miner output")?;
    *miner = with_value_delta(miner, delta)?;
    rebuild(tx, outputs)
}

async fn reject_coinbase(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    template: &CandidateTemplate,
    name: &'static str,
    target: &'static str,
    coinbase: Arc<Transaction>,
) -> Result<()> {
    let raw = serialize_block(&candidate(template, vec![coinbase])?)?;
    controls.push(rejected_control(engine, name, template, raw, target, None).await?);
    Ok(())
}
