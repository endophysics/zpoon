use super::*;

use zcash_primitives::transaction::{
    builder::cached_orchard_proving_key,
    sighash::{PrecomputedSighashData, SignableInput},
    Authorized, TransactionData, TxVersion, Unauthorized,
};
use zcash_transparent::builder::TransparentBuilder;
use zebra_chain::{parameters::NetworkUpgrade, transaction::HashType};
use zebra_consensus::halo2::{Item, VERIFYING_KEY_PRE_NU6_2};

const ACTIVATION: u32 = 412;
const NU63_ACTIVATION: u32 = 420;
const LAST_NU62_HEIGHT: u32 = NU63_ACTIVATION - 1;
const RETAINED_NOTE_SEED: [u8; 32] = [0x32; 32];

#[allow(clippy::too_many_arguments)]
pub(super) async fn extend(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    controls: &mut Vec<PendingControl>,
    clock: &mut Option<chrono::DateTime<chrono::Utc>>,
    transparent_key: &TransparentKey,
    schedule: FixtureSchedule,
) -> Result<()> {
    ensure(
        (
            schedule.nu6,
            schedule.nu6_1,
            schedule.orchard_restriction_start,
            schedule.nu6_2,
            schedule.nu6_3,
        ) == (280, Some(296), Some(408), Some(ACTIVATION), Some(NU63_ACTIVATION)),
        "unexpected configured NU6.2 fixture handoff",
    )?;
    ensure(
        index.last().map(|entry| entry.height) == Some(ACTIVATION - 1),
        "NU6.2 fixture must start from the regenerated H411 NU6.1 tip",
    )?;
    let first_new_control = controls.len();

    let (mut commitments, retained) = recover_orchard_note(
        output,
        index,
        407,
        RETAINED_NOTE_SEED,
        orchard::keys::Scope::Internal,
    )?;
    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION)?;
    let root_before_activation = template.parent_history_root;
    let (activation_coinbase, activation_note) = orchard_coinbase(
        engine.network(),
        &template,
        0xd0,
        true,
        &transparent_key.address,
        &commitments,
    )?;
    ensure(
        activation_coinbase
            .orchard_bundle()
            .is_some_and(|bundle| bundle.actions().len() == 1)
            && proof_length(&activation_coinbase)? == canonical_proof_length(1)?,
        "NU6.2 activation coinbase did not use a one-action canonical fixed-circuit proof",
    )?;
    let activation = candidate(&template, vec![activation_coinbase.clone()])?;
    let activation_raw = serialize_block(&activation)?;

    controls.push(
        rejected_control(
            engine,
            "nu62-proof-invalid",
            &template,
            mutate_orchard_field(
                &activation_raw,
                0,
                OrchardField::Proof,
                template.parent_history_root,
            )?,
            "orchard_proof",
            Some(11),
        )
        .await?,
    );
    for (name, delta) in [("nu62-proof-short", -1), ("nu62-proof-long", 1)] {
        controls.push(
            rejected_control(
                engine,
                name,
                &template,
                change_orchard_proof_length(&activation_raw, 0, delta)?,
                "orchard_proof_length",
                None,
            )
            .await?,
        );
    }

    let historical = historical_circuit_spend(&retained, 0xd1)?;
    let historical_coinbase = transparent_coinbase(
        engine.network(),
        &template,
        0xd2,
        &transparent_key.address,
    )?;
    controls.push(
        rejected_control(
            engine,
            "nu62-historical-circuit-at-activation",
            &template,
            serialize_block(&candidate(&template, vec![historical_coinbase, historical])?)?,
            "orchard_proof",
            Some(11),
        )
        .await?,
    );

    append_accepted(engine, output, index, activation_raw, ACTIVATION).await?;
    commitments.push(activation_note.commitment);

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 1)?;
    ensure(
        template.parent_history_root != root_before_activation,
        "NU6.2 activation did not initialize a distinct history epoch",
    )?;
    // Spend against the H407 anchor, which must still be valid after H412.
    let retained_change_value = split_value(retained.value, 2, 0)?;
    let retained_transparent_value = subtract_value(retained.value, retained_change_value)?;
    let (retained_spend, _, retained_output) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &retained,
        retained_change_value,
        retained_transparent_value,
        &transparent_key.address,
        0xd3,
        &commitments,
        None,
    )?;
    let activation_note = reanchor(&activation_note, &commitments)?;
    let activation_change_value = split_value(activation_note.value, 2, 0)?;
    let activation_transparent_value = subtract_value(activation_note.value, activation_change_value)?;
    let (activation_spend, _, activation_output) = orchard_spend_to_transparent(
        engine.network(),
        &template,
        &activation_note,
        activation_change_value,
        activation_transparent_value,
        &transparent_key.address,
        0xd4,
        &commitments,
        None,
    )?;
    ensure(
        retained_spend
            .orchard_bundle()
            .is_some_and(|bundle| bundle.actions().len() == 1)
            && activation_spend
                .orchard_bundle()
                .is_some_and(|bundle| bundle.actions().len() == 1)
            && proof_length(&retained_spend)? == canonical_proof_length(1)?
            && proof_length(&activation_spend)? == canonical_proof_length(1)?,
        "NU6.2 reactivation spends did not use one-action canonical fixed-circuit proofs",
    )?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xd5, &transparent_key.address)?;
    let post_reactivation = candidate(&template, vec![coinbase, retained_spend, activation_spend])?;
    let post_reactivation_raw = serialize_block(&post_reactivation)?;
    let mut old_epoch = post_reactivation.clone();
    recommit_and_mine(&mut old_epoch, root_before_activation)?;
    controls.push(
        rejected_control(
            engine,
            "nu62-old-history-root",
            &template,
            serialize_block(&old_epoch)?,
            "history_reset",
            None,
        )
        .await?,
    );
    append_accepted(
        engine,
        output,
        index,
        post_reactivation_raw,
        ACTIVATION + 1,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 2)?;
    let expiry = BlockHeight::from_u32(LAST_NU62_HEIGHT);
    let [v4, old_v4] = [BranchId::Nu6_2, BranchId::Nu6_1].map(|signing_branch| {
        transparent_spend_with_branch(
            TxVersion::V4, &retained_output, transparent_key, expiry, signing_branch, 0xd6,
        )
    });
    let [v5, old_v5] = [BranchId::Nu6_2, BranchId::Nu6_1].map(|signing_branch| {
        transparent_spend_with_branch(
            TxVersion::V5, &activation_output, transparent_key, expiry, signing_branch, 0xd8,
        )
    });
    let (v4, old_v4, v5, old_v5) = (v4?, old_v4?, v5?, old_v5?);
    let base_coinbase = transparent_coinbase(engine.network(), &template, 0xda, &transparent_key.address)?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        &base_coinbase,
        ACTIVATION + 2,
        (2 * TRANSPARENT_SPEND_FEE) as i64,
    )?;
    let v4_v5 = candidate(&template, vec![coinbase.clone(), v4.clone(), v5.clone()])?;
    let v4_v5_raw = serialize_block(&v4_v5)?;
    controls.push(
        rejected_control(
            engine,
            "nu62-v4-wrong-signing-branch",
            &template,
            serialize_block(&candidate(&template, vec![coinbase.clone(), old_v4, v5.clone()])?)?,
            "transparent_ecdsa",
            Some(1),
        )
        .await?,
    );
    controls.push(
        rejected_control(
            engine,
            "nu62-v5-wrong-signing-branch",
            &template,
            serialize_block(&candidate(&template, vec![coinbase.clone(), v4.clone(), old_v5])?)?,
            "transparent_ecdsa",
            Some(1),
        )
        .await?,
    );
    controls.push(
        rejected_control(
            engine,
            "nu62-v5-wrong-wire-branch",
            &template,
            replace_v5_branch_id(
                &v4_v5_raw,
                2,
                BranchId::Nu6_1,
                template.parent_history_root,
            )?,
            "nu6_2_branch_id",
            None,
        )
        .await?,
    );
    controls.push(
        rejected_control(
            engine,
            "nu62-v6-disabled",
            &template,
            v6_disabled_raw(&template, &base_coinbase)?,
            "transaction_version",
            None,
        )
        .await?,
    );
    append_accepted(engine, output, index, v4_v5_raw, ACTIVATION + 2).await?;

    // H407's retained note originates from the NU6 Orchard coinbase seed; H413
    // returns its real change under the same internal viewing key.
    let (_commitments, reactivated_change) = recover_orchard_note(
        output,
        index,
        ACTIVATION + 1,
        RETAINED_NOTE_SEED,
        orchard::keys::Scope::Internal,
    )?;
    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 3)?;
    let multi = fixed_multi_action_spend(
        engine.network(),
        &template,
        &reactivated_change,
        0xdb,
    )?;
    ensure(
        multi
            .orchard_bundle()
            .is_some_and(|bundle| bundle.actions().len() == 2),
        "NU6.2 multi-action witness does not contain exactly two actions",
    )?;
    ensure(
        proof_length(&multi)? == canonical_proof_length(2)?,
        "NU6.2 multi-action witness does not use the canonical proof length",
    )?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xdc, &transparent_key.address)?;
    let multi_block = candidate(&template, vec![coinbase, multi])?;
    let multi_raw = serialize_block(&multi_block)?;
    for (name, delta) in [
        ("nu62-multi-proof-short", -1),
        ("nu62-multi-proof-long", 1),
    ] {
        controls.push(
            rejected_control(
                engine,
                name,
                &template,
                change_orchard_proof_length(&multi_raw, 1, delta)?,
                "orchard_proof_length",
                None,
            )
            .await?,
        );
    }
    append_accepted(engine, output, index, multi_raw, ACTIVATION + 3).await?;

    for height in ACTIVATION + 4..=LAST_NU62_HEIGHT {
        let template = next_template(engine, clock).await?;
        require_template_height(&template, height)?;
        let coinbase = transparent_coinbase(engine.network(), &template, 0xdd, &transparent_key.address)?;
        append_accepted(
            engine,
            output,
            index,
            serialize_block(&candidate(&template, vec![coinbase])?)?,
            height,
        )
        .await?;
    }

    ensure(
        controls[first_new_control..]
            .iter()
            .all(|control| control.parent_height < LAST_NU62_HEIGHT),
        "NU6.2 fixture emitted a candidate at the NU6.3 handoff",
    )?;

    for control in &mut controls[first_new_control..] {
        control.witness_height = Some(control.parent_height + 1);
    }

    ensure(
        index.last().map(|entry| entry.height) == Some(LAST_NU62_HEIGHT),
        "NU6.2 fixture did not stop at the final supported height",
    )?;
    Ok(())
}

fn recover_orchard_note(
    output: &Path,
    index: &[PrefixEntry],
    note_height: u32,
    seed: [u8; 32],
    scope: orchard::keys::Scope,
) -> Result<(Vec<orchard::tree::MerkleHashOrchard>, OwnedOrchard)> {
    let key = Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes(seed))
        .ok_or("invalid deterministic retained Orchard spending key")?;
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let ivk = orchard::keys::PreparedIncomingViewingKey::new(&fvk.to_ivk(scope));
    let mut commitments = Vec::new();
    let mut found = None;
    for entry in index.iter().filter(|entry| entry.height <= note_height) {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for transaction in &block.transactions {
            for action in transaction.orchard_actions() {
                let commitment = orchard::tree::MerkleHashOrchard::from_cmx(action.cmx());
                if entry.height == note_height {
                    if let Some((note, _, _)) = try_note_decryption(
                        &orchard::note_encryption::OrchardDomain::for_action(action),
                        &ivk,
                        action,
                    ) {
                        ensure(
                            found.is_none(),
                            "configured fixture has more than one selected retained Orchard note",
                        )?;
                        found = Some((note, commitments.len(), commitment));
                    }
                }
                commitments.push(commitment);
            }
        }
    }
    let (note, position, commitment) = found.ok_or("configured fixture did not retain the expected Orchard note")?;
    let (anchor, path) = orchard_witness(&commitments, position)?;
    let value = Zatoshis::from_u64(note.value().inner()).map_err(display)?;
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

fn reanchor(
    owned: &OwnedOrchard,
    commitments: &[orchard::tree::MerkleHashOrchard],
) -> Result<OwnedOrchard> {
    let positions = commitments
        .iter()
        .enumerate()
        .filter_map(|(position, commitment)| (*commitment == owned.commitment).then_some(position))
        .collect::<Vec<_>>();
    ensure(
        positions.len() == 1,
        "retained Orchard note commitment is not uniquely present in the reconstructed tree",
    )?;
    let (anchor, path) = orchard_witness(commitments, positions[0])?;
    Ok(OwnedOrchard {
        anchor,
        path,
        ..owned.clone()
    })
}

fn historical_circuit_spend(
    owned: &OwnedOrchard,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let fvk = orchard::keys::FullViewingKey::from(&owned.key);
    let version = orchard::bundle::BundleVersion::orchard_insecure_v1();
    let mut builder = orchard::builder::Builder::new(
        orchard::builder::BundleType::UNPADDED,
        version,
        version.default_flags(),
        owned.anchor,
    )
    .map_err(display)?;
    builder
        .add_spend(fvk.clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    builder
        .add_output(
            None,
            fvk.address_at(1u32, orchard::keys::Scope::Internal),
            orchard::value::NoteValue::from_raw(u64::from(owned.value)),
            *MemoBytes::empty().as_array(),
        )
        .map_err(display)?;
    let (bundle, _) = builder
        .build(StdRng::from_seed([domain; 32]))
        .map_err(display)?
        .ok_or("historical-circuit control has no Orchard bundle")?;
    let transaction = v5_orchard_only(
        bundle,
        orchard::keys::SpendAuthorizingKey::from(&owned.key),
        BlockHeight::from_u32(ACTIVATION),
        BranchId::Nu6_2,
        orchard::circuit::OrchardCircuitVersion::InsecurePreNu6_2,
        domain,
    )?;
    ensure(
        transaction
            .orchard_bundle()
            .is_some_and(|bundle| bundle.actions().len() == 1)
            && proof_length(&transaction)? == canonical_proof_length(1)?,
        "historical-circuit control is not a canonical one-action Orchard proof",
    )?;
    let sighash = transaction
        .sighash(NetworkUpgrade::Nu6_2, HashType::ALL, Arc::new(Vec::new()), None)
        .map_err(display)?;
    let bundle = transaction.orchard_bundle().ok_or("historical-circuit control omits its bundle")?;
    ensure(
        Item::new(bundle.clone(), sighash).verify_single(&VERIFYING_KEY_PRE_NU6_2),
        "NU6.2 contextual wrong-key control does not verify under its genuine historical circuit",
    )?;
    Ok(transaction)
}

fn fixed_multi_action_spend(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedOrchard,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let first = split_value(owned.value, 2, 0)?;
    let second = subtract_value(owned.value, first)?;
    let fvk = orchard::keys::FullViewingKey::from(&owned.key);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: Some(owned.anchor),
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_orchard_spend::<Infallible>(fvk.clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    builder
        .add_orchard_output::<Infallible>(
            None,
            fvk.address_at(1u32, orchard::keys::Scope::Internal),
            first,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    builder
        .add_orchard_output::<Infallible>(
            None,
            fvk.address_at(2u32, orchard::keys::Scope::External),
            second,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::FixedPostNu6_2);
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[orchard::keys::SpendAuthorizingKey::from(&owned.key)],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(
        transaction.consensus_branch_id() == BranchId::Nu6_2,
        "multi-action Orchard transaction was not built on the NU6.2 branch",
    )?;
    Ok(transaction)
}

fn v5_orchard_only(
    bundle: orchard::builder::UnauthorizedBundle<zcash_protocol::value::ZatBalance>,
    authorizing_key: orchard::keys::SpendAuthorizingKey,
    expiry: BlockHeight,
    branch: BranchId,
    circuit: orchard::circuit::OrchardCircuitVersion,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let data = TransactionData::<Unauthorized>::from_parts(
        TxVersion::V5,
        branch,
        0,
        expiry,
        None,
        None,
        None,
        Some(bundle),
    );
    let digests = PrecomputedSighashData::new(data);
    let sighash = *digests.signature_hash(&SignableInput::Shielded).as_ref();
    let mut rng = StdRng::from_seed([domain; 32]);
    let orchard = digests
        .tx()
        .orchard_bundle()
        .cloned()
        .ok_or("historical-circuit transaction omitted its Orchard bundle")?
        .create_proof(cached_orchard_proving_key(circuit), &mut rng)
        .and_then(|bundle| bundle.apply_signatures(&mut rng, sighash, &[authorizing_key]))
        .map_err(display)?;
    let transaction = TransactionData::<Authorized>::from_parts(
        TxVersion::V5,
        branch,
        0,
        expiry,
        None,
        None,
        None,
        Some(orchard),
    )
    .freeze()
    .map_err(display)?;
    parsed_transaction(&transaction)
}

// Legacy callers keep the active NU6.2 wire branch while varying only the
// branch used to authorize the transparent signature.
pub(super) fn transparent_spend_with_branch(
    version: TxVersion,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    expiry: BlockHeight,
    signing_branch: BranchId,
    domain: u8,
) -> Result<Arc<Transaction>> {
    transparent_spend_with_signing_branch_and_wire_branch_and_fee(
        version,
        previous,
        key,
        expiry,
        signing_branch,
        BranchId::Nu6_2,
        domain,
        Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?,
    )
}

pub(super) fn transparent_spend_with_branch_and_fee(
    version: TxVersion,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    expiry: BlockHeight,
    signing_branch: BranchId,
    domain: u8,
    fee: Zatoshis,
) -> Result<Arc<Transaction>> {
    transparent_spend_with_signing_branch_and_wire_branch_and_fee(
        version,
        previous,
        key,
        expiry,
        signing_branch,
        signing_branch,
        domain,
        fee,
    )
}

fn transparent_spend_with_signing_branch_and_wire_branch_and_fee(
    version: TxVersion,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    expiry: BlockHeight,
    signing_branch: BranchId,
    wire_branch: BranchId,
    domain: u8,
    fee: Zatoshis,
) -> Result<Arc<Transaction>> {
    let mut signing = TransparentSigningSet::new();
    let public = signing.add_key(
        key.account
            .derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .map_err(display)?,
    );
    let mut transparent = TransparentBuilder::empty();
    transparent
        .add_p2pkh_input(
            public,
            OutPoint::new(previous.transaction.hash().0, previous.output_index),
            previous.output.clone(),
        )
        .map_err(display)?;
    transparent
        .add_output(
            &TransparentAddress::PublicKeyHash([domain; 20]),
            subtract_value(previous.value, fee)?,
        )
        .map_err(display)?;
    let digests = PrecomputedSighashData::new(TransactionData::<Unauthorized>::from_parts(
        version,
        signing_branch,
        0,
        expiry,
        transparent.build(),
        None,
        None,
        None,
    ));
    let transparent = digests
        .tx()
        .transparent_bundle()
        .ok_or("signing witness lacks its transparent input")?
        .clone()
        .apply_signatures(
            |input| *digests.signature_hash(&SignableInput::Transparent(input)).as_ref(),
            &signing,
        )
        .map_err(display)?;
    let transaction = TransactionData::<Authorized>::from_parts(
        version,
        wire_branch,
        0,
        expiry,
        Some(transparent),
        None,
        None,
        None,
    )
    .freeze()
    .map_err(display)?;
    parsed_transaction(&transaction)
}

fn v6_disabled_raw(template: &CandidateTemplate, coinbase: &Transaction) -> Result<Vec<u8>> {
    let raw = serialize_block(&candidate(template, vec![Arc::new(coinbase.clone())])?)?;
    let transaction = serialize_transaction(coinbase)?;
    let offset = unique_offset(&raw, &transaction, "V5 coinbase transaction")?;
    ensure(
        offset.checked_add(transaction.len()) == Some(raw.len()),
        "V6 control requires a single trailing coinbase transaction",
    )?;
    let mut v6 = raw;
    v6[offset..offset + 4].copy_from_slice(&0x8000_0006u32.to_le_bytes());
    v6[offset + 4..offset + 8].copy_from_slice(&0xd884_b698u32.to_le_bytes());
    // A V6 transaction has an explicit empty Ironwood bundle after the V5 fields.
    v6.push(0);
    Ok(v6)
}

fn change_orchard_proof_length(
    raw: &[u8],
    transaction_index: usize,
    delta: i8,
) -> Result<Vec<u8>> {
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(transaction_index)
        .ok_or("Orchard proof-length control transaction is absent")?;
    let proof = transaction
        .orchard_bundle()
        .map(|bundle| bundle.authorization().proof().as_ref())
        .ok_or("Orchard proof-length control has no bundle")?;
    let new_length = match delta {
        -1 => proof.len().checked_sub(1).ok_or("Orchard proof cannot be shortened")?,
        1 => proof.len().checked_add(1).ok_or("Orchard proof length overflow")?,
        _ => return Err("Orchard proof-length controls must differ by exactly one byte".into()),
    };
    let prefix = compact_size(proof.len())?;
    let replacement = compact_size(new_length)?;
    ensure(
        prefix.len() == replacement.len(),
        "Orchard proof-length control unexpectedly changes its CompactSize width",
    )?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let mut encoded = prefix.clone();
    encoded.extend_from_slice(proof);
    let vector_offset = transaction_offset
        + unique_offset(&transaction_bytes, &encoded, "Orchard proof vector")?;
    let proof_offset = vector_offset + prefix.len();
    let mut altered = raw.to_vec();
    altered[vector_offset..proof_offset].copy_from_slice(&replacement);
    match delta {
        -1 => {
            altered.remove(proof_offset + proof.len() - 1);
        }
        1 => {
            altered.insert(proof_offset + proof.len(), 0);
        }
        _ => unreachable!(),
    }
    // The native decoder rejects the selected NU6.2 canonical-length violation before any
    // proof-verification job. Keeping the original header isolates that parse-time rule.
    Ok(altered)
}

fn compact_size(value: usize) -> Result<Vec<u8>> {
    let value = u64::try_from(value).map_err(display)?;
    let mut bytes = Vec::new();
    match value {
        0..=252 => bytes.push(value as u8),
        253..=65_535 => {
            bytes.push(253);
            bytes.extend_from_slice(&(value as u16).to_le_bytes());
        }
        65_536..=4_294_967_295 => {
            bytes.push(254);
            bytes.extend_from_slice(&(value as u32).to_le_bytes());
        }
        _ => {
            bytes.push(255);
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    Ok(bytes)
}

fn proof_length(transaction: &Transaction) -> Result<u32> {
    let proof = transaction
        .orchard_bundle()
        .map(|bundle| bundle.authorization().proof())
        .ok_or("transaction has no Orchard proof")?;
    u32::try_from(proof.as_ref().len()).map_err(display)
}

fn canonical_proof_length(actions: usize) -> Result<u32> {
    u32::try_from(orchard::Proof::expected_proof_size(actions)).map_err(display)
}
