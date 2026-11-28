//! Deterministic NU7 tails for the historical fixture producer.
//!
//! Unlike the short-lived NU6.3 capability boundary, these lanes commit
//! branch-correct NU7 blocks into the same Zebra state used for the retained
//! raw prefix.  Every positive raw block is therefore both mined and accepted
//! by the pinned Zebra Commit path.

use super::*;

use zebra_chain::{
    amount::{Amount, NonNegative},
    parameters::{
        subsidy::{
            funding_stream_address, funding_stream_values, nsm_fee_contribution,
            nsm_value_balance_before, scheduled_block_subsidy, FundingStreamReceiver,
        },
        NetworkUpgrade,
    },
    transparent::Script,
};

pub(super) const PRIMARY_TERMINAL_HEIGHT: u32 = 780;
pub(super) const FUNDING_TERMINAL_HEIGHT: u32 = 507;

const ACTIVATION: u32 = 480;
const PRIMARY_REISSUANCE: u32 = 600;
const FUNDING_REISSUANCE: u32 = 486;
const PRIMARY_HALVING: u32 = 750;
const INITIAL_RESERVE: u64 = 20_001;
const PRIMARY_SCHEDULED_TO_H479: u64 = 240_625_000_000;
const PRIMARY_ISSUED_AT_H479: u64 = 240_624_979_999;
const SINGLE_ZAT_FEE: u64 = 1;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Lane {
    Primary,
    Funding,
}

#[derive(Clone, Copy)]
pub(super) struct Plan {
    lane: Lane,
    activation: u32,
    reissuance: u32,
    halving: Option<u32>,
    terminal: u32,
}

pub(super) struct Evidence {
    plan: Plan,
    primary_scheduled: Option<u64>,
    primary_issued: Option<u64>,
    fee_contribution: u64,
}

impl Evidence {
    pub(super) fn manifest(&self) -> Value {
        let mut result = json!({
            "activation": self.plan.activation,
            "activationHeight": self.plan.activation,
            "reissuanceHeight": self.plan.reissuance,
            "terminalHeight": self.plan.terminal,
            "initialNsmValueBalanceZat": INITIAL_RESERVE,
            "aggregateTwoOneZatFeesContributionZat": self.fee_contribution,
            "branchId": format!("0x{:08x}", u32::from(BranchId::Nu7)),
            "proofCircuit": "PostNu6_3",
        });
        if self.plan.lane == Lane::Primary {
            result["headerContextCompleteHeight"] = json!(593);
            result["headerContext"] =
                json!({"activation": 480, "completeAt": 593, "window": 102, "medianTimeAncestors": 11});
            result["mixedShieldedBudget"] = json!({
                "height": 483,
                "distinctTransactionCount": 111,
                "orchardActions": 222,
                "ironwoodActions": 111,
                "globalActions": 333,
                "globalLimit": 330,
                "authorizationReached": false,
            });
        }
        if let Some(halving) = self.plan.halving {
            result["configuredHalvingHeight"] = json!(halving);
        }
        if let (Some(scheduled), Some(issued)) = (self.primary_scheduled, self.primary_issued) {
            result["seedBridge"] = json!({
                "range": "H1-H479",
                "scheduledZat": scheduled,
                "capturedIssuedZat": issued,
                "derivedUnclaimedZat": scheduled.checked_sub(issued),
                "verifiedFromAcceptedRawPrefix": true,
            });
        }
        if self.plan.lane == Lane::Funding {
            result["regeneratedAfterHeight"] = json!(411);
            result["funding"] = json!({
                "regeneratedAfterHeight": 411,
                "sourcePrefixLastHeight": 411,
                "activationDirectAndDeferred": true,
                "recipientRotationHeight": 498,
                "recipientIndex": 32,
                "exclusiveEndHeight": 506,
            });
        } else {
            result["retainedPrefixThrough"] = json!(479);
            result["retainedPrefix"] = json!({"firstHeight": 0, "lastHeight": 479, "byteExact": true});
        }
        result
    }
}

pub(super) fn plan(profile: &LoadedProfile, schedule: FixtureSchedule) -> Result<Plan> {
    let lane = match schedule.flavor {
        FixtureFlavor::Nu7 => Lane::Primary,
        FixtureFlavor::Nu7Funding => Lane::Funding,
        _ => return Err("NU7 plan requested for a non-NU7 fixture".into()),
    };
    ensure(schedule.nu7 == Some(ACTIVATION), "NU7 fixture activation must be H480")?;
    let nu7 = serde_json::from_slice::<Value>(&profile.raw)
        .map_err(display)?
        .get("consensus")
        .and_then(|value| value.get("nu7"))
        .cloned()
        .ok_or("NU7 profile omits consensus.nu7 parameters")?;
    let object = nu7
        .as_object()
        .ok_or("consensus.nu7 must be an object")?;
    ensure(
        object.keys().map(String::as_str).collect::<BTreeSet<_>>()
            == BTreeSet::from(["initialNsmValueBalance", "nsmReissuanceHeight"]),
        "consensus.nu7 has an unexpected parameter shape",
    )?;
    let seed = object
        .get("initialNsmValueBalance")
        .and_then(Value::as_i64)
        .ok_or("consensus.nu7.initialNsmValueBalance must be i64")?;
    let reissuance = object
        .get("nsmReissuanceHeight")
        .and_then(Value::as_u64)
        .and_then(|value| u32::try_from(value).ok())
        .ok_or("consensus.nu7.nsmReissuanceHeight must be u32")?;
    ensure(seed == i64::try_from(INITIAL_RESERVE).map_err(display)?, "NU7 fixture seed differs from the retained-prefix bridge")?;
    let (expected_reissuance, halving, terminal) = match lane {
        Lane::Primary => (PRIMARY_REISSUANCE, Some(PRIMARY_HALVING), PRIMARY_TERMINAL_HEIGHT),
        Lane::Funding => (FUNDING_REISSUANCE, None, FUNDING_TERMINAL_HEIGHT),
    };
    ensure(reissuance == expected_reissuance, "NU7 fixture reissuance height is not the declared lane override")?;
    Ok(Plan { lane, activation: ACTIVATION, reissuance, halving, terminal })
}

#[allow(clippy::too_many_arguments)]
pub(super) async fn extend(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    controls: &mut Vec<PendingControl>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    key: &TransparentKey,
    plan: Plan,
) -> Result<Evidence> {
    let activation_template = verify_plan(engine, index, clock, plan).await?;
    let first_new_control = controls.len();

    // NU7's V3 Orchard coinbase bundle is deliberately unavailable. Bootstrap
    // from the retained, unspent H424 Orchard note instead.
    let activation_coinbase = transparent_coinbase(
        engine.network(),
        &activation_template,
        0x70,
        &key.address,
    )?;
    ensure(
        activation_coinbase.version() == 6
            && activation_coinbase.consensus_branch_id() == BranchId::Nu7
            && activation_coinbase.orchard_bundle().is_none(),
        "NU7 activation coinbase is not a branch-correct transparent V6 transaction",
    )?;
    if plan.lane == Lane::Funding {
        assert_live_funding(engine.network(), &activation_template, &activation_coinbase, None)?;
    }
    controls.push(
        rejected_control(
            engine,
            "nu7-activation-claim",
            &activation_template,
            serialize_block(&candidate(
                &activation_template,
                vec![nu61_fixture::coinbase_with_miner_delta(
                    &activation_coinbase,
                    ACTIVATION,
                    1,
                )?],
            )?)?,
            "subsidy",
            None,
        )
        .await?,
    );
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&activation_template, vec![activation_coinbase])?)?,
        ACTIVATION,
    )
    .await?;
    let (mut orchard_commitments, retained_orchard) =
        retained_nu63_orchard_note(output, index)?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 1)?;
    let retained_change = split_value(retained_orchard.value, 2, 0)?;
    let (v5_first, first_change, first_transparent) = orchard_spend_to_transparent_with_fee(
        engine.network(),
        &template,
        &retained_orchard,
        retained_change,
        subtract_values(
            retained_orchard.value,
            &[
                retained_change,
                Zatoshis::from_u64(SINGLE_ZAT_FEE).map_err(display)?,
            ],
        )?,
        &key.address,
        0x71,
        &orchard_commitments,
        Zatoshis::from_u64(SINGLE_ZAT_FEE).map_err(display)?,
    )?;
    ensure(
        v5_first.version() == 5 && v5_first.consensus_branch_id() == BranchId::Nu7,
        "NU7 V5 witness is not authorized for the NU7 branch",
    )?;
    // Keep the exact decoded order, including the action paired with a dummy note.
    orchard_commitments.extend(
        v5_first.orchard_actions().map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())),
    );
    let coinbase = nu7_coinbase(engine.network(), &template, 0x72, &key.address, SINGLE_ZAT_FEE)?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![coinbase, v5_first])?)?,
        ACTIVATION + 1,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 2)?;
    let fee = Zatoshis::from_u64(SINGLE_ZAT_FEE).map_err(display)?;
    let change_value = split_value(first_change.value, 2, 0)?;
    let (v5_second, second_change, _) = orchard_spend_to_transparent_with_fee(
        engine.network(),
        &template,
        &first_change,
        change_value,
        subtract_values(first_change.value, &[change_value, fee])?,
        &key.address,
        0x73,
        &orchard_commitments,
        fee,
    )?;
    let transparent_v5 = nu62_fixture::transparent_spend_with_branch_and_fee(
        TxVersion::V5,
        &first_transparent,
        key,
        BlockHeight::from_u32(template.candidate_height.0),
        BranchId::Nu7,
        0x74,
        fee,
    )?;
    ensure(
        transparent_v5.version() == 5 && transparent_v5.consensus_branch_id() == BranchId::Nu7,
        "NU7 transparent V5 witness is not branch-bound to NU7",
    )?;
    let contribution = nsm_fee_contribution(
        template.candidate_height,
        engine.network(),
        Amount::<NonNegative>::try_from(2_u64).map_err(display)?,
    );
    ensure(u64::from(contribution) == 1, "two one-zatoshi fees must make one aggregate NSM contribution")?;
    let coinbase = nu7_coinbase(engine.network(), &template, 0x75, &key.address, 2)?;
    let healthy = candidate(&template, vec![coinbase.clone(), v5_second.clone(), transparent_v5.clone()])?;
    let healthy_raw = serialize_block(&healthy)?;

    if plan.lane == Lane::Primary {
    controls.push(rejected_control(
        engine,
        "nu7-gross-miner-fees",
        &template,
        serialize_block(&candidate(&template, vec![
            nu61_fixture::coinbase_with_miner_delta(&coinbase, template.candidate_height.0, 1)?,
            v5_second.clone(),
            transparent_v5.clone(),
        ])?)?,
        "miner_fees",
        None,
    ).await?);
    controls.push(rejected_control(
        engine,
        "nu7-double-deducted-fees",
        &template,
        serialize_block(&candidate(&template, vec![
            nu61_fixture::coinbase_with_miner_delta(&coinbase, template.candidate_height.0, -1)?,
            v5_second.clone(),
            transparent_v5.clone(),
        ])?)?,
        "miner_fees",
        None,
    ).await?);
    let old_v5 = nu62_fixture::transparent_spend_with_branch_and_fee(
        TxVersion::V5,
        &first_transparent,
        key,
        BlockHeight::from_u32(template.candidate_height.0),
        BranchId::Nu6_3,
        0x76,
        fee,
    )?;
    let old_v5_raw = serialize_block(&candidate(
        &template,
        vec![coinbase.clone(), v5_second.clone(), old_v5],
    )?)?;
    controls.push(rejected_control(
        engine,
        "nu7-v5-old-branch-authorization",
        &template,
        replace_v5_branch_id(&old_v5_raw, 2, BranchId::Nu7, template.parent_history_root)?,
        "transparent_ecdsa",
        Some(1),
    ).await?);
    let v4 = nu62_fixture::transparent_spend_with_branch_and_fee(
        TxVersion::V4,
        &first_transparent,
        key,
        BlockHeight::from_u32(template.candidate_height.0),
        BranchId::Nu7,
        0x77,
        fee,
    )?;
    controls.push(rejected_control(
        engine,
        "nu7-v4-post-activation",
        &template,
        serialize_block(&candidate(&template, vec![coinbase.clone(), v5_second.clone(), v4])?)?,
        "transaction_version",
        None,
    ).await?);
    }
    append_accepted(engine, output, index, healthy_raw, ACTIVATION + 2).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 3)?;
    let ironwood = ironwood_commitments(output, index)?;
    let (v6, _) = nu63_fixture::v6_orchard_to_ironwood(
        engine.network(),
        &template,
        &second_change,
        &ironwood,
        0x78,
    )?;
    ensure(
        v6.version() == 6
            && v6.consensus_branch_id() == BranchId::Nu7
            && v6.orchard_bundle().is_some()
            && v6.ironwood_bundle().is_some(),
        "NU7 V6 witness is not a branch-correct mixed-pool transaction",
    )?;
    let coinbase = nu7_coinbase(engine.network(), &template, 0x79, &key.address, TRANSPARENT_SPEND_FEE)?;
    let raw = serialize_block(&candidate(&template, vec![coinbase.clone(), v6.clone()])?)?;
    if plan.lane == Lane::Primary {
    controls.push(rejected_control(
        engine,
        "nu7-v6-wrong-wire-branch",
        &template,
        nu63_fixture::replace_v6_branch_id_and_recommit(&raw, 1, BranchId::Nu6_3, template.parent_history_root)?,
        "nu7_branch_id",
        None,
    ).await?);
    let repeated = zebra_consensus::block::GLOBAL_SHIELDED_BUDGET / 3 + 1;
    let gross_fees = TRANSPARENT_SPEND_FEE
        .checked_mul(u64::try_from(repeated).map_err(display)?)
        .ok_or("mixed budget fee total overflow")?;
    let structural_coinbase = nu7_coinbase(engine.network(), &template, 0x7a, &key.address, gross_fees)?;
    let mut transactions = Vec::with_capacity(repeated + 1);
    transactions.push(structural_coinbase);
    let healthy_mix = v6.as_ref().clone();
    let mut hashes = BTreeSet::new();
    let mut actions = zebra_consensus::block::ShieldedActionCounts::default();
    ensure(
        hashes.insert(healthy_mix.hash().0),
        "mixed-budget control must use distinct transaction IDs",
    )?;
    actions = actions.saturating_add(
        zebra_consensus::block::ShieldedActionCounts::from_transaction(&healthy_mix),
    );
    transactions.push(Arc::new(healthy_mix));
    for offset in 1..repeated {
        let mut variant = transactions[1].as_ref().clone();
        variant.set_expiry_height(
            zebra_chain::block::Height(ACTIVATION + 4 + u32::try_from(offset).map_err(display)?),
        );
        ensure(
            hashes.insert(variant.hash().0),
            "mixed-budget control must use distinct transaction IDs",
        )?;
        actions = actions.saturating_add(
            zebra_consensus::block::ShieldedActionCounts::from_transaction(&variant),
        );
        transactions.push(Arc::new(variant));
    }
    ensure(
        actions.orchard_actions == repeated * 2
            && actions.ironwood_actions == repeated
            && actions.shielded_cost() == zebra_consensus::block::GLOBAL_SHIELDED_BUDGET + 3
            && actions.exceeded_limit()
                == Some((
                    "shielded actions across all pools",
                    zebra_consensus::block::GLOBAL_SHIELDED_BUDGET + 3,
                    zebra_consensus::block::GLOBAL_SHIELDED_BUDGET,
                )),
        "mixed-budget control does not produce the exact distinct-transaction 333-action overrun",
    )?;
    // Expiry changes produce distinct transaction IDs without reauthorization.
    // Both verifiers must reject these decoded actions before checking proofs.
    let structural = rejected_control(
        engine,
        "nu7-mixed-shielded-budget",
        &template,
        serialize_block(&candidate(&template, transactions)?)?,
        "shielded_action_limit",
        None,
    )
    .await?;
    ensure(
        structural.source_stage == "commit"
            && structural.source_detail.as_deref().is_some_and(|reason| {
                reason.starts_with("Block { source: TooManyShieldedActions {")
                    && reason.contains("pool: \"shielded actions across all pools\", count: 333, limit: 330")
            }),
        "mixed-budget control did not preserve Zebra's detailed 333-action rejection",
    )?;
    controls.push(structural);
    }
    append_accepted(engine, output, index, raw, ACTIVATION + 3).await?;

    let mut prior_direct = None;
    for height in ACTIVATION + 4..=plan.terminal {
        let template = next_template(engine, clock).await?;
        require_template_height(&template, height)?;
        let coinbase = nu7_coinbase(engine.network(), &template, 0x7b, &key.address, 0)?;
        if plan.lane == Lane::Funding {
            if height == 498 {
                funding_rotation_controls(engine, controls, &template, &coinbase).await?;
            }
            if height == 506 {
                funding_end_control(
                    engine,
                    controls,
                    &template,
                    &coinbase,
                    prior_direct.as_ref().ok_or("funding lane has no H505 direct payment to test exclusive end")?,
                )
                .await?;
            }
            if height < 506 {
                prior_direct = active_direct_output(engine.network(), &template, &coinbase)?;
            }
        }
        if height == plan.reissuance {
            let scheduled = scheduled_block_subsidy(template.candidate_height, engine.network()).map_err(display)?;
            let total = zebra_chain::parameters::subsidy::block_subsidy_with_parent_pools(
                template.candidate_height,
                engine.network(),
                template.parent_pools,
            )
            .map_err(display)?;
            ensure(
                total > scheduled && !template.parent_pools.nsm_amount().is_zero(),
                "NU7 delayed reissuance did not draw positive subsidy from the parent reserve",
            )?;
        }
        if plan.halving == Some(height) {
            let before = scheduled_block_subsidy(Height(height - 1), engine.network()).map_err(display)?;
            let at = scheduled_block_subsidy(Height(height), engine.network()).map_err(display)?;
            ensure(before > at, "NU7 fixture did not reach the configured scheduled-subsidy halving")?;
        }
        append_accepted(
            engine,
            output,
            index,
            serialize_block(&candidate(&template, vec![coinbase])?)?,
            height,
        )
        .await?;
    }

    for control in &mut controls[first_new_control..] {
        control.witness_height = Some(control.parent_height + 1);
    }
    Ok(Evidence {
        plan,
        primary_scheduled: (plan.lane == Lane::Primary).then_some(PRIMARY_SCHEDULED_TO_H479),
        primary_issued: (plan.lane == Lane::Primary).then_some(PRIMARY_ISSUED_AT_H479),
        fee_contribution: u64::from(contribution),
    })
}

async fn verify_plan(
    engine: &Engine,
    index: &[PrefixEntry],
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    plan: Plan,
) -> Result<CandidateTemplate> {
    ensure(index.last().map(|entry| entry.height) == Some(ACTIVATION - 1), "NU7 fixture must begin at its exact H479 predecessor")?;
    ensure(
        u64::from(engine.network().initial_nsm_value_balance()) == INITIAL_RESERVE
            && engine.network().nsm_reissuance_height() == Some(Height(plan.reissuance)),
        "Zebra network did not install the profile's effective NU7 reserve parameters",
    )?;
    let template = next_template(engine, clock).await?;
    require_template_height(&template, plan.activation)?;
    ensure(
        NetworkUpgrade::current(engine.network(), Height(plan.activation))
            == NetworkUpgrade::Nu7,
        "Zebra network did not activate NU7 at H480",
    )?;
    ensure(
        u64::from(nsm_value_balance_before(
            template.candidate_height,
            engine.network(),
            template.parent_pools.nsm_amount(),
        )) == INITIAL_RESERVE,
        "NU7 activation does not expose the seed through Zebra's parent-reserve interpretation",
    )?;
    if plan.lane == Lane::Primary {
        let scheduled = (1..=ACTIVATION - 1).try_fold(0_u64, |total, height| -> Result<u64> {
            let subsidy = scheduled_block_subsidy(Height(height), engine.network()).map_err(display)?;
            total
                .checked_add(u64::from(subsidy))
                .ok_or_else(|| "primary scheduled issuance overflows".to_owned())
        })?;
        let pools = template.parent_pools;
        let issued = [
            pools.transparent_amount(),
            pools.sprout_amount(),
            pools.sapling_amount(),
            pools.orchard_amount(),
            pools.ironwood_amount(),
            pools.deferred_amount(),
        ]
        .into_iter()
        .try_fold(0_u64, |total, value| -> Result<u64> {
            total
                .checked_add(u64::from(value))
                .ok_or_else(|| "primary issued ledger overflows".to_owned())
        })?;
        ensure(
            scheduled == PRIMARY_SCHEDULED_TO_H479 && issued == PRIMARY_ISSUED_AT_H479,
            "primary retained H479 ledger does not match the independently calculated seed bridge",
        )?;
        ensure(scheduled.checked_sub(issued) == Some(INITIAL_RESERVE), "primary H479 ledger does not derive the declared NSM seed")?;
    }
    Ok(template)
}

fn nu7_coinbase(
    network: &Network,
    template: &CandidateTemplate,
    domain: u8,
    address: &TransparentAddress,
    gross_fees: u64,
) -> Result<Arc<Transaction>> {
    let base = transparent_coinbase(network, template, domain, address)?;
    let fees = Amount::<NonNegative>::try_from(gross_fees).map_err(display)?;
    let contribution = nsm_fee_contribution(template.candidate_height, network, fees);
    let net = gross_fees
        .checked_sub(u64::from(contribution))
        .ok_or("NSM contribution exceeds aggregate fees")?;
    let net = i64::try_from(net).map_err(display)?;
    nu61_fixture::coinbase_with_miner_delta(&base, template.candidate_height.0, net)
}

fn subtract_values(value: Zatoshis, amounts: &[Zatoshis]) -> Result<Zatoshis> {
    let value = amounts.iter().try_fold(u64::from(value), |remaining, amount| {
        remaining.checked_sub(u64::from(*amount)).ok_or("NU7 transaction outputs and fee exceed its input")
    })?;
    ensure(value > 0, "NU7 transaction would create a zero-valued output")?;
    Zatoshis::from_u64(value).map_err(display)
}
fn retained_nu63_orchard_note(
    output: &Path,
    index: &[PrefixEntry],
) -> Result<(Vec<orchard::tree::MerkleHashOrchard>, OwnedOrchard)> {
    let key = Option::<orchard::keys::SpendingKey>::from(
        orchard::keys::SpendingKey::from_bytes([0xd0; 32]),
    )
    .ok_or("invalid retained H413 Orchard spending key")?;
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let ivk = orchard::keys::PreparedIncomingViewingKey::new(
        &fvk.to_ivk(orchard::keys::Scope::Internal),
    );
    let mut commitments = Vec::new();
    let mut nullifiers = Vec::new();
    let mut notes = Vec::new();
    for entry in index {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for transaction in &block.transactions {
            for action in transaction.orchard_actions() {
                let position = commitments.len();
                if let Some((note, _, _)) = try_note_decryption(
                    &orchard::note_encryption::OrchardDomain::for_action(action),
                    &ivk,
                    action,
                ) {
                    notes.push((note, position, entry.height));
                }
                nullifiers.push(action.nullifier().to_bytes());
                commitments.push(orchard::tree::MerkleHashOrchard::from_cmx(action.cmx()));
            }
        }
    }
    let (note, position, _) = notes
        .into_iter()
        .filter(|(note, _, origin_height)| {
            *origin_height == 424 && !nullifiers.contains(&note.nullifier(&fvk).to_bytes())
        })
        .max_by_key(|(note, position, _)| (note.value().inner(), std::cmp::Reverse(*position)))
        .ok_or("NU7 fixture cannot locate an unspent H424 NU6.3 Orchard change note")?;
    let (anchor, path) = orchard_witness(&commitments, position)?;
    let value = Zatoshis::from_u64(note.value().inner()).map_err(display)?;
    let first_change = split_value(value, 2, 0)?;
    let second_change = split_value(first_change, 2, 0)?;
    let orchard_change = split_value(second_change, 3, 0)?;
    subtract_values(second_change, &[orchard_change, Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?])?;
    let commitment = *commitments
        .get(position)
        .ok_or("retained NU6.3 Orchard commitment is absent")?;
    Ok((
        commitments,
        OwnedOrchard {
            key,
            note,
            anchor,
            path,
            value,
            commitment,
        },
    ))
}


fn ironwood_commitments(output: &Path, index: &[PrefixEntry]) -> Result<Vec<orchard::tree::MerkleHashOrchard>> {
    let mut commitments = Vec::new();
    for entry in index {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for transaction in &block.transactions {
            if let Some(bundle) = transaction.ironwood_bundle() {
                commitments.extend(bundle.actions().iter().map(|action| {
                    orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())
                }));
            }
        }
    }
    ensure(!commitments.is_empty(), "NU7 mixed-pool witness needs the retained Ironwood tree")?;
    Ok(commitments)
}

fn active_direct_output(
    network: &Network,
    template: &CandidateTemplate,
    coinbase: &Transaction,
) -> Result<Option<TxOut>> {
    let subsidy = zebra_chain::parameters::subsidy::block_subsidy_with_parent_pools(
        template.candidate_height,
        network,
        template.parent_pools,
    )
    .map_err(display)?;
    let funding = funding_stream_values(template.candidate_height, network, subsidy).map_err(display)?;
    let Some(value) = funding.get(&FundingStreamReceiver::MajorGrants) else {
        return Ok(None);
    };
    let address = funding_stream_address(template.candidate_height, network, FundingStreamReceiver::MajorGrants)
        .ok_or("active direct funding stream has no selected recipient")?;
    let expected_value = Zatoshis::try_from(*value).map_err(display)?;
    let expected = TxOut::new(
        expected_value,
        TransparentAddress::try_from(*address).map_err(display)?.script().into(),
    );
    let output = coinbase
        .transparent_bundle()
        .ok_or("funding coinbase has no transparent bundle")?
        .vout
        .iter()
        .find(|output| {
            output.value() == expected.value()
                && output.script_pubkey() == expected.script_pubkey()
        })
        .cloned()
        .ok_or("funding coinbase omits the selected direct output")?;
    Ok(Some(output))
}

fn assert_live_funding(
    network: &Network,
    template: &CandidateTemplate,
    coinbase: &Transaction,
    expected_previous: Option<&TxOut>,
) -> Result<()> {
    let direct = active_direct_output(network, template, coinbase)?
        .ok_or("funding lane activation has no positive direct payment")?;
    let subsidy = zebra_chain::parameters::subsidy::block_subsidy_with_parent_pools(
        template.candidate_height,
        network,
        template.parent_pools,
    )
    .map_err(display)?;
    let funding = funding_stream_values(template.candidate_height, network, subsidy).map_err(display)?;
    ensure(
        funding.get(&FundingStreamReceiver::Deferred).is_some_and(|value| !value.is_zero()),
        "funding lane activation has no positive deferred stream contribution",
    )?;
    if let Some(previous) = expected_previous {
        ensure(previous.script_pubkey() != direct.script_pubkey(), "funding recipient did not rotate")?;
    }
    Ok(())
}

async fn funding_rotation_controls(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    template: &CandidateTemplate,
    coinbase: &Transaction,
) -> Result<()> {
    let previous = funding_stream_address(
        Height(template.candidate_height.0 - 1),
        engine.network(),
        FundingStreamReceiver::MajorGrants,
    )
    .ok_or("funding recipient before H498 is absent")?;
    let old = TransparentAddress::try_from(*previous).map_err(display)?;
    let direct = active_direct_output(engine.network(), template, coinbase)?
        .ok_or("funding rotation coinbase has no direct output")?;
    assert_live_funding(engine.network(), template, coinbase, Some(&TxOut::new(direct.value(), old.script().into())))?;
    let outputs = coinbase.transparent_bundle().ok_or("funding coinbase has no outputs")?.vout.clone();
    let index = outputs.iter().position(|output| output == &direct).ok_or("funding direct output has no stable index")?;

    let mut stale = outputs.clone();
    stale[index] = TxOut::new(direct.value(), old.script().into());
    reject_funding_coinbase(engine, controls, template, "nu7-funding-stale-recipient", rebuild_transparent_coinbase(coinbase, template.candidate_height.0, stale)?).await?;

    let script = direct.script_pubkey().0.0.clone();
    let noncanonical = match script.as_slice() {
        [0x76, 0xa9, 0x14, hash @ .., 0x88, 0xac] if hash.len() == 20 => {
            let mut script = vec![0x76, 0xa9, 0x4c, 0x14];
            script.extend_from_slice(hash);
            script.extend([0x88, 0xac]);
            script
        }
        [0xa9, 0x14, hash @ .., 0x87] if hash.len() == 20 => {
            let mut script = vec![0xa9, 0x4c, 0x14];
            script.extend_from_slice(hash);
            script.push(0x87);
            script
        }
        _ => return Err("configured direct recipient is not canonical P2PKH or P2SH".into()),
    };
    let mut malformed_push = outputs.clone();
    malformed_push[index] = TxOut::new(direct.value(), Script::new(&noncanonical).into());
    reject_funding_coinbase(engine, controls, template, "nu7-funding-noncanonical-push", rebuild_transparent_coinbase(coinbase, template.candidate_height.0, malformed_push)?).await?;

    let mut wrong_amount = outputs;
    wrong_amount[index] = TxOut::new(
        Zatoshis::from_u64(u64::from(direct.value()) - 1).map_err(display)?,
        direct.script_pubkey().clone(),
    );
    let miner = wrong_amount.first().ok_or("funding coinbase has no miner output")?.clone();
    wrong_amount[0] = TxOut::new(
        Zatoshis::from_u64(u64::from(miner.value()) + 1).map_err(display)?,
        miner.script_pubkey().clone(),
    );
    reject_funding_coinbase(engine, controls, template, "nu7-funding-wrong-amount", rebuild_transparent_coinbase(coinbase, template.candidate_height.0, wrong_amount)?).await
}

async fn funding_end_control(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    template: &CandidateTemplate,
    coinbase: &Transaction,
    stale: &TxOut,
) -> Result<()> {
    let subsidy = zebra_chain::parameters::subsidy::block_subsidy_with_parent_pools(
        template.candidate_height,
        engine.network(),
        template.parent_pools,
    )
    .map_err(display)?;
    ensure(
        funding_stream_values(template.candidate_height, engine.network(), subsidy)
            .map_err(display)?
            .is_empty(),
        "funding stream is not exclusive at its declared end",
    )?;
    let mut outputs = coinbase
        .transparent_bundle()
        .ok_or("post-end coinbase has no outputs")?
        .vout
        .clone();
    ensure(
        !outputs.iter().any(|output| output == stale),
        "healthy post-end coinbase unexpectedly retains the expired funding payment",
    )?;
    // H506 has no funding obligation; retaining the old payment only fails
    // because it overclaims the subsidy.
    outputs.push(stale.clone());
    controls.push(rejected_control(
        engine,
        "nu7-funding-post-end-payment",
        template,
        serialize_block(&candidate(
            template,
            vec![rebuild_transparent_coinbase(coinbase, template.candidate_height.0, outputs)?],
        )?)?,
        "subsidy",
        None,
    ).await?);
    Ok(())
}

async fn reject_funding_coinbase(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    template: &CandidateTemplate,
    name: &'static str,
    coinbase: Arc<Transaction>,
) -> Result<()> {
    controls.push(rejected_control(
        engine,
        name,
        template,
        serialize_block(&candidate(template, vec![coinbase])?)?,
        "funding_stream",
        None,
    ).await?);
    Ok(())
}
