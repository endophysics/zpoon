use super::*;

use sapling_crypto::{
    note_encryption::{try_sapling_note_decryption, Zip212Enforcement},
    Node as SaplingNode,
};
use zcash_primitives::transaction::{
    builder::cached_orchard_proving_key,
    sighash::{PrecomputedSighashData, SignableInput},
    Unauthorized,
};
use zcash_transparent::builder::TransparentBuilder;

#[derive(Clone)]
struct OwnedSapling {
    key: sapling_crypto::zip32::ExtendedSpendingKey,
    note: sapling_crypto::Note,
    anchor: sapling_crypto::Anchor,
    path: sapling_crypto::MerklePath,
    value: Zatoshis,
}

#[allow(clippy::too_many_arguments)]
pub(super) async fn extend(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    controls: &mut Vec<PendingControl>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    transparent_key: &TransparentKey,
    schedule: FixtureSchedule,
    mut state: reward_fixture::Nu6State,
) -> Result<()> {
    ensure(
        (schedule.nu6, schedule.nu6_1, schedule.orchard_restriction_start, schedule.nu6_2)
            == (280, Some(296), Some(408), Some(412)),
        "unexpected configured NU6.1 fixture schedule",
    )?;

    let lockbox_key = lockbox_key(engine.network())?;
    let (_, configured_lockbox, _) = lockbox_signing_set(&lockbox_key)?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 296)?;
    let root_before_activation = template.parent_history_root;
    ensure(
        u64::from(template.parent_pools.deferred_amount()) == 525_000_000,
        "NU6.1 parent deferred pool is not 525000000 zatoshi",
    )?;
    let activation_coinbase = transparent_coinbase(engine.network(), &template, 0xb0, &transparent_key.address)?;
    let activation_outputs = coinbase_outputs(&activation_coinbase)?;
    ensure(
        activation_outputs.len() == 12
            && u64::from(activation_outputs[0].value()) == 250_000_000
            && u64::from(activation_outputs[1].value()) == 25_000_000,
        "NU6.1 activation must use the net miner coordinate, 8% direct payment, and ten lockbox outputs",
    )?;
    let lockbox_outputs = lockbox_outputs(engine.network(), template.candidate_height)?;
    ensure(
        lockbox_outputs.len() == 10
            && lockbox_outputs
                .iter()
                .all(|(address, value)| *address == configured_lockbox && u64::from(*value) == 52_500_000),
        "NU6.1 activation lockbox configuration differs from the owned P2SH disbursements",
    )?;
    let configured_script = configured_lockbox.script().into();
    for output in activation_outputs.iter().skip(2) {
        ensure(
            output.script_pubkey() == &configured_script
                && u64::from(output.value()) == 52_500_000,
            "NU6.1 activation coinbase does not pay a configured lockbox chunk",
        )?;
    }
    let lockbox = SpendableTransparent {
        transaction: activation_coinbase.clone(),
        output: activation_outputs[2].clone(),
        output_index: 2,
        value: activation_outputs[2].value(),
    };

    let false_height = candidate(
        &template,
        vec![coinbase_with_height_claim(&activation_coinbase, 295)?],
    )?;
    record_rejection(
        engine,
        controls,
        "nu61-false-nu6-height",
        &template,
        serialize_block(&false_height)?,
        "coinbase_height",
        None,
    )
    .await?;

    let activation_block = candidate(&template, vec![activation_coinbase.clone()])?;
    let activation_raw = serialize_block(&activation_block)?;
    record_rejection(
        engine,
        controls,
        "nu61-wrong-v5-branch",
        &template,
        replace_v5_branch_id(&activation_raw, 0, BranchId::Nu6, template.parent_history_root)?,
        "nu6_1_branch_id",
        None,
    )
    .await?;

    let mut missing = activation_outputs.to_vec();
    let omitted = missing.pop().ok_or("activation coinbase lacks a lockbox output")?;
    missing[0] = output_with_delta(&missing[0], i64::try_from(u64::from(omitted.value())).map_err(display)?)?;
    let missing_lockbox = rebuild_transparent_coinbase(&activation_coinbase, 296, missing)?;
    record_rejection(
        engine,
        controls,
        "nu61-missing-lockbox-chunk",
        &template,
        serialize_block(&candidate(&template, vec![missing_lockbox])?)?,
        "funding_stream",
        None,
    )
    .await?;

    append_accepted(engine, output, index, activation_raw, 296).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 297)?;
    ensure(
        u64::from(template.parent_pools.deferred_amount()) == 37_500_000,
        "NU6.1 activation did not leave a 37500000-zatoshi deferred pool",
    )?;
    let orchard_value = split_value(state.orchard.value, 2, 0)?;
    let sapling_value = Zatoshis::from_u64(50_000).map_err(display)?;
    let transparent_value = subtract_value(subtract_value(state.orchard.value, orchard_value)?, sapling_value)?;
    let (orchard_spend, orchard_change, previous) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &state.orchard,
        orchard_value,
        transparent_value,
        &transparent_key.address,
        0xb1,
        &state.commitments,
        Some(sapling_value),
    )?;
    state.commitments.push(orchard_change.commitment);
    state.orchard = orchard_change;
    let sapling_tree = sapling_tree(output, index)?;
    let sapling = owned_sapling_output(&orchard_spend, [0xb1; 32], sapling_value, sapling_tree)?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xb2, &transparent_key.address)?;
    let block = candidate(&template, vec![coinbase, orchard_spend])?;
    let raw = serialize_block(&block)?;
    let mut old_root = block.clone();
    recommit_and_mine(&mut old_root, root_before_activation)?;
    record_rejection(
        engine,
        controls,
        "nu61-old-history-root",
        &template,
        serialize_block(&old_root)?,
        "history_reset",
        None,
    )
    .await?;
    append_accepted(engine, output, index, raw, 297).await?;

    append_transparent_blocks(engine, output, index, clock, transparent_key, 298..300, 0xb3).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 300)?;
    let base_coinbase = transparent_coinbase(engine.network(), &template, 0xb4, &transparent_key.address)?;
    let old_v4_sapling = branch_sapling_spend(engine.network(), &sapling, 295, 0xb5)?;
    let fee_coinbase = coinbase_with_miner_delta(&base_coinbase, 300, TRANSPARENT_SPEND_FEE as i64)?;
    record_rejection(
        engine,
        controls,
        "nu61-old-v4-sapling-authorization",
        &template,
        serialize_block(&candidate(&template, vec![fee_coinbase.clone(), old_v4_sapling])?)?,
        "sapling_spend_auth",
        Some(6),
    )
    .await?;

    let mut stale = coinbase_outputs(&base_coinbase)?.to_vec();
    ensure(stale.len() >= 2, "NU6.1 direct funding output is absent")?;
    let old_recipient = funding_stream_address(Height(299), engine.network(), FundingStreamReceiver::MajorGrants)
        .ok_or("NU6.1 previous direct funding recipient is absent")?;
    let old_script = TransparentAddress::try_from(*old_recipient).map_err(display)?.script().into();
    ensure(&old_script != stale[1].script_pubkey(), "NU6.1 recipient did not rotate at H300")?;
    stale[1] = TxOut::new(stale[1].value(), old_script);
    record_rejection(
        engine,
        controls,
        "nu61-stale-direct-recipient",
        &template,
        serialize_block(&candidate(&template, vec![rebuild_transparent_coinbase(&base_coinbase, 300, stale)?])?)?,
        "funding_stream",
        None,
    )
    .await?;
    let expires = BlockHeight::from_u32(340);
    let old_v5 = v5_p2pkh(&previous, transparent_key, expires, BranchId::Nu6, None, 0xd0)?;
    let v5 = v5_p2pkh(&previous, transparent_key, expires, BranchId::Nu6_1, None, 0xd0)?;
    record_rejection(
        engine,
        controls,
        "nu61-old-v5-transparent-authorization",
        &template,
        serialize_block(&candidate(&template, vec![fee_coinbase.clone(), old_v5])?)?,
        "transparent_ecdsa",
        Some(1),
    )
    .await?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![fee_coinbase, v5])?)?,
        300,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 301)?;
    let v4 = branch_sapling_spend(engine.network(), &sapling, 301, 0xb5)?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xb6, &transparent_key.address)?;
    let coinbase = coinbase_with_miner_delta(&coinbase, 301, TRANSPARENT_SPEND_FEE as i64)?;
    append_accepted(
        engine, output, index, serialize_block(&candidate(&template, vec![coinbase, v4])?)?, 301,
    ).await?;
    append_transparent_blocks(engine, output, index, clock, transparent_key, 302..395, 0xb6).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 395)?;
    let immature_spend = v4_lockbox_spend(engine.network(), &template, &lockbox, &lockbox_key, 0xb7)?;
    let coinbase = coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xb8, &transparent_key.address)?.as_ref(),
        395,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    record_rejection(
        engine,
        controls,
        "nu61-lockbox-spend-before-maturity",
        &template,
        serialize_block(&candidate(&template, vec![coinbase, immature_spend])?)?,
        "coinbase_maturity",
        None,
    )
    .await?;
    append_standard_block(engine, output, index, clock, transparent_key, 395, 0xb9).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 396)?;
    let mature_spend = v4_lockbox_spend(engine.network(), &template, &lockbox, &lockbox_key, 0xba)?;
    let coinbase = coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xbb, &transparent_key.address)?.as_ref(),
        396,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![coinbase, mature_spend])?)?,
        396,
    )
    .await?;

    append_transparent_blocks(engine, output, index, clock, transparent_key, 397..407, 0xbc).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 407)?;
    let orchard_value = split_value(state.orchard.value, 2, 0)?;
    let transparent_value = subtract_value(state.orchard.value, orchard_value)?;
    let (allowed_orchard, orchard_change, output_to_transparent) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &state.orchard,
        orchard_value,
        transparent_value,
        &transparent_key.address,
        0xbd,
        &state.commitments,
        None,
    )?;
    state.commitments.push(orchard_change.commitment);
    state.orchard = orchard_change;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xbe, &transparent_key.address)?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![coinbase, allowed_orchard])?)?,
        407,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, 408)?;
    let orchard_value = split_value(state.orchard.value, 2, 0)?;
    let transparent_value = subtract_value(state.orchard.value, orchard_value)?;
    let (ordinary_orchard, _, _) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &state.orchard,
        orchard_value,
        transparent_value,
        &transparent_key.address,
        0xbf,
        &state.commitments,
        None,
    )?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xc0, &transparent_key.address)?;
    record_rejection(
        engine,
        controls,
        "nu61-orchard-restricted-ordinary",
        &template,
        serialize_block(&candidate(&template, vec![coinbase, ordinary_orchard])?)?,
        "orchard_restricted",
        None,
    )
    .await?;

    let (orchard_coinbase, _) = orchard_coinbase(
        engine.network(),
        &template,
        0xc1,
        true,
        &transparent_key.address,
        &state.commitments,
    )?;
    record_rejection(
        engine,
        controls,
        "nu61-orchard-restricted-coinbase",
        &template,
        serialize_block(&candidate(&template, vec![orchard_coinbase])?)?,
        "orchard_restricted",
        None,
    )
    .await?;

    let output_only = orchard_output_only(&output_to_transparent, transparent_key, 0xc2)?;
    let coinbase = coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xc3, &transparent_key.address)?.as_ref(),
        408,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    record_rejection(
        engine,
        controls,
        "nu61-orchard-restricted-output-only",
        &template,
        serialize_block(&candidate(&template, vec![coinbase.clone(), output_only])?)?,
        "orchard_restricted",
        None,
    )
    .await?;
    let v4 = v4_transparent_spend(engine.network(), &template, &output_to_transparent, transparent_key, 0xc4)?;
    append_accepted(
        engine, output, index, serialize_block(&candidate(&template, vec![coinbase, v4])?)?, 408,
    ).await?;

    append_transparent_blocks(engine, output, index, clock, transparent_key, 409..411, 0xc5).await?;
    let template = next_template(engine, clock).await?;
    require_template_height(&template, 411)?;
    let orchard_value = split_value(state.orchard.value, 2, 0)?;
    let transparent_value = subtract_value(state.orchard.value, orchard_value)?;
    let (late_orchard, _, _) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &state.orchard,
        orchard_value,
        transparent_value,
        &transparent_key.address,
        0xc6,
        &state.commitments,
        None,
    )?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xc7, &transparent_key.address)?;
    record_rejection(
        engine,
        controls,
        "nu61-orchard-restricted-late",
        &template,
        serialize_block(&candidate(&template, vec![coinbase, late_orchard])?)?,
        "orchard_restricted",
        None,
    )
    .await?;
    append_standard_block(engine, output, index, clock, transparent_key, 411, 0xc8).await?;
    ensure(index.last().map(|entry| entry.height) == Some(411), "NU6.1 history did not stop before NU6.2")?;
    Ok(())
}

async fn append_transparent_blocks(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    key: &TransparentKey,
    heights: std::ops::Range<u32>,
    domain: u8,
) -> Result<()> {
    for height in heights {
        append_standard_block(engine, output, index, clock, key, height, domain).await?;
    }
    Ok(())
}

async fn append_standard_block(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    key: &TransparentKey,
    height: u32,
    domain: u8,
) -> Result<()> {
    let template = next_template(engine, clock).await?;
    require_template_height(&template, height)?;
    let coinbase = transparent_coinbase(engine.network(), &template, domain, &key.address)?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![coinbase])?)?,
        height,
    )
    .await
}

async fn record_rejection(
    engine: &mut Engine,
    controls: &mut Vec<PendingControl>,
    name: &'static str,
    template: &CandidateTemplate,
    raw: Vec<u8>,
    target: &'static str,
    kind: Option<u32>,
) -> Result<()> {
    let mut control = rejected_control(engine, name, template, raw, target, kind).await?;
    control.witness_height = Some(template.candidate_height.0);
    controls.push(control);
    Ok(())
}

fn coinbase_outputs(transaction: &Transaction) -> Result<&[TxOut]> {
    transaction
        .transparent_bundle()
        .map(|bundle| bundle.vout.as_slice())
        .ok_or("coinbase has no transparent outputs".to_owned())
}

pub(super) fn coinbase_with_miner_delta(coinbase: &Transaction, height: u32, delta: i64) -> Result<Arc<Transaction>> {
    let mut outputs = coinbase_outputs(coinbase)?.to_vec();
    outputs[0] = output_with_delta(&outputs[0], delta)?;
    rebuild_transparent_coinbase(coinbase, height, outputs)
}

fn output_with_delta(output: &TxOut, delta: i64) -> Result<TxOut> {
    let value = i64::try_from(u64::from(output.value())).map_err(display)?;
    let value = value.checked_add(delta).ok_or("coinbase value adjustment overflows")?;
    ensure(value >= 0, "coinbase value adjustment underflows")?;
    Ok(TxOut::new(
        Zatoshis::from_u64(u64::try_from(value).map_err(display)?).map_err(display)?,
        output.script_pubkey().clone(),
    ))
}

fn sapling_tree(output: &Path, index: &[PrefixEntry]) -> Result<CommitmentTree<SaplingNode, 32>> {
    let mut tree = CommitmentTree::empty();
    for entry in index {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for commitment in block.sapling_note_commitments() {
            tree.append(SaplingNode::from_cmu(&commitment))
                .map_err(|()| "Sapling commitment tree overflow".to_owned())?;
        }
    }
    Ok(tree)
}

fn owned_sapling_output(
    transaction: &Transaction,
    seed: [u8; 32],
    value: Zatoshis,
    mut tree: CommitmentTree<SaplingNode, 32>,
) -> Result<OwnedSapling> {
    let key = sapling_crypto::zip32::ExtendedSpendingKey::master(&seed)
        .ok_or("invalid deterministic Sapling spending key")?;
    let dfvk = key.to_diversifiable_full_viewing_key();
    let ivk = sapling_crypto::note_encryption::PreparedIncomingViewingKey::new(&dfvk.fvk().vk.ivk());
    let mut outputs = transaction.sapling_outputs();
    let (note, mut witness) = loop {
        let output = outputs.next().ok_or("could not decrypt NU6.1 Sapling funding output")?;
        tree.append(SaplingNode::from_cmu(output.cmu()))
            .map_err(|()| "Sapling commitment tree overflow".to_owned())?;
        if let Some((note, _, _)) = try_sapling_note_decryption(&ivk, output, Zip212Enforcement::On) {
            break (note, IncrementalWitness::from_tree(tree).ok_or("Sapling witness unavailable")?);
        }
    };
    for output in outputs {
        witness.append(SaplingNode::from_cmu(output.cmu()))
            .map_err(|()| "Sapling witness overflow".to_owned())?;
    }
    let anchor = witness.root().into();
    let path = witness.path().ok_or("Sapling witness path unavailable")?;
    Ok(OwnedSapling { key, note, anchor, path, value })
}

fn branch_sapling_spend(
    network: &Network,
    owned: &OwnedSapling,
    authorization_height: u32,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let value = subtract_value(owned.value, fee)?;
    let dfvk = owned.key.to_diversifiable_full_viewing_key();
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(authorization_height),
        BuildConfig::Standard {
            sapling_anchor: Some(owned.anchor),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    )
    .with_expiry_height(BlockHeight::from_u32(340));
    builder
        .add_sapling_spend::<Infallible>(dfvk.fvk().clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    builder
        .add_transparent_output(&TransparentAddress::PublicKeyHash([domain; 20]), value)
        .map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V4).map_err(display)?;
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            std::slice::from_ref(&owned.key),
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(transaction.version() == 4, "old-branch Sapling control is not V4")?;
    Ok(transaction)
}

fn v5_p2pkh(
    previous: &SpendableTransparent,
    key: &TransparentKey,
    expiry: BlockHeight,
    signing_branch: BranchId,
    orchard: Option<orchard::builder::UnauthorizedBundle<zcash_protocol::value::ZatBalance>>,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let mut signing = TransparentSigningSet::new();
    let public = signing.add_key(key.account.derive_external_secret_key(NonHardenedChildIndex::ZERO).map_err(display)?);
    let mut transparent = TransparentBuilder::empty();
    transparent.add_p2pkh_input(
        public,
        OutPoint::new(previous.transaction.hash().0, previous.output_index),
        previous.output.clone(),
    ).map_err(display)?;
    if orchard.is_none() {
        let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
        transparent.add_output(
            &TransparentAddress::PublicKeyHash([domain; 20]),
            subtract_value(previous.value, fee)?,
        ).map_err(display)?;
    }
    let digests = PrecomputedSighashData::new(TransactionData::<Unauthorized>::from_parts(
        TxVersion::V5, signing_branch, 0, expiry, transparent.build(), None, None, orchard,
    ));
    let transparent = digests.tx().transparent_bundle().ok_or("V5 control lacks its signing input")?
        .clone().apply_signatures(
            |input| *digests.signature_hash(&SignableInput::Transparent(input)).as_ref(),
            &signing,
        ).map_err(display)?;
    let sighash = *digests.signature_hash(&SignableInput::Shielded).as_ref();
    let orchard = digests.tx().orchard_bundle().cloned().map(|bundle| {
        let mut rng = StdRng::from_seed([domain; 32]);
        bundle.create_proof(cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::InsecurePreNu6_2), &mut rng)
            .and_then(|bundle| bundle.apply_signatures(&mut rng, sighash, &[]))
            .map_err(display)
    }).transpose()?;
    // Both V5 authorization cases encode the active branch; only the signing digest differs.
    let transaction = TransactionData::<Authorized>::from_parts(
        TxVersion::V5, BranchId::Nu6_1, 0, expiry, Some(transparent), None, None, orchard,
    ).freeze().map_err(display)?;
    parsed_transaction(&transaction)
}

fn orchard_output_only(
    previous: &SpendableTransparent,
    key: &TransparentKey,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let value = subtract_value(previous.value, fee)?;
    let spending_key = Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes([domain; 32]))
        .ok_or("invalid deterministic Orchard output key")?;
    let address = orchard::keys::FullViewingKey::from(&spending_key).address_at(0u32, orchard::keys::Scope::External);
    let mut builder = orchard::builder::Builder::new(
        orchard::builder::BundleType::UNPADDED,
        orchard::bundle::BundleVersion::orchard_insecure_v1(),
        orchard::bundle::Flags::SPENDS_DISABLED,
        orchard::Anchor::empty_tree(),
    ).map_err(display)?;
    builder.add_output(
        Some(orchard::keys::OutgoingViewingKey::from([domain; 32])),
        address,
        orchard::value::NoteValue::from_raw(u64::from(value)),
        *MemoBytes::empty().as_array(),
    ).map_err(display)?;
    let (bundle, _) = builder.build(StdRng::from_seed([domain; 32])).map_err(display)?
        .ok_or("missing output-only Orchard bundle")?;
    let transaction = v5_p2pkh(previous, key, BlockHeight::from_u32(408), BranchId::Nu6_1, Some(bundle), domain)?;
    ensure(
        transaction
            .orchard_flags()
            .is_some_and(|flags| flags.outputs_enabled() && !flags.spends_enabled()),
        "restricted output-only control contains an Orchard spend",
    )?;
    Ok(transaction)
}
