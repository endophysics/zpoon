use super::*;

#[path = "action_context_fixture.rs"]
mod action_context_fixture;
pub(super) use action_context_fixture::{generate as generate_context, ContextMode};

use zcash_note_encryption::{try_note_decryption, try_output_recovery_with_ovk};
use sapling_crypto::{
    note_encryption::{try_sapling_note_decryption, Zip212Enforcement},
    Node as SaplingNode,
};
use zcash_primitives::transaction::{
    builder::cached_orchard_proving_key,
    components::orchard::write_action_without_auth,
    sighash::{PrecomputedSighashData, SignableInput},
    Authorized, TransactionData, TxVersion, Unauthorized,
};
use zebra_chain::{parameters::NetworkUpgrade, transaction::HashType};
use zebra_consensus::halo2::{Item, VERIFYING_KEY_NU6_2, VERIFYING_KEY_NU6_3_ONWARD};

const ACTIVATION: u32 = 420;
const CUTOFF: u32 = 480;
const RETAINED_INDEX_SHA256: &str =
    "f92eed3586dc37b443615d985f2a84f944d52479512e3098e6e223a77ed77ce5";
const RETAINED_TIP_HASH: &str =
    "001a6a8bb20b81b235589de8ddeefaefcda2feaf68c769c607bda40b9a0da7f5";
const SPENT_H407_SEED: [u8; 32] = [0x32; 32];
const UNSPENT_H413_SEED: [u8; 32] = [0xd0; 32];

#[derive(Clone)]
pub(super) struct OwnedIronwood {
    key: orchard::keys::SpendingKey,
    note: orchard::Note,
    anchor: orchard::Anchor,
    path: orchard::tree::MerklePath,
    value: Zatoshis,
    commitment: orchard::tree::MerkleHashOrchard,
}

struct RetainedOrchard {
    owned: OwnedOrchard,
    origin_height: u32,
    position: usize,
}

#[derive(Clone)]
struct OwnedSapling {
    key: sapling_crypto::zip32::ExtendedSpendingKey,
    note: sapling_crypto::Note,
    anchor: sapling_crypto::Anchor,
    path: sapling_crypto::MerklePath,
    prior_anchor: sapling_crypto::Anchor,
    prior_path: sapling_crypto::MerklePath,
    value: Zatoshis,
    position: usize,
}

struct V6SaplingOutput {
    transaction: Arc<Transaction>,
    transparent: SpendableTransparent,
}
struct FixedCircuitWitness {
    source_transaction: Arc<Transaction>,
    bundle: orchard::bundle::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>,
    sighash: [u8; 32],
}

struct UnsignedIronwoodCoinbase;

impl zcash_primitives::transaction::Authorization for UnsignedIronwoodCoinbase {
    type TransparentAuth = zcash_transparent::builder::Coinbase;
    type SaplingAuth = sapling_crypto::bundle::Authorized;
    type OrchardAuth = <Unauthorized as zcash_primitives::transaction::Authorization>::OrchardAuth;
}

#[derive(Clone, Copy)]
enum BundlePool {
    Orchard,
    Ironwood,
}

pub(super) fn assert_retained_prefix(index: &[PrefixEntry], index_sha256: &str) -> Result<()> {
    ensure(
        index_sha256 == RETAINED_INDEX_SHA256,
        "NU6.3 fixture source index does not match the authenticated H0-419 corpus",
    )?;
    ensure(
        index.len() == usize::try_from(ACTIVATION).map_err(display)?,
        "NU6.3 fixture source index does not contain exactly H0-419",
    )?;
    let tip = index.last().ok_or("NU6.3 fixture source index is empty")?;
    ensure(
        tip.height == ACTIVATION - 1 && tip.block_hash == RETAINED_TIP_HASH,
        "NU6.3 fixture source tip is not the authenticated H419 block",
    )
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
) -> Result<()> {
    ensure(
        (
            schedule.nu6,
            schedule.nu6_1,
            schedule.orchard_restriction_start,
            schedule.nu6_2,
            schedule.nu6_3,
            schedule.nu7,
        ) == (280, Some(296), Some(408), Some(412), Some(ACTIVATION), Some(CUTOFF)),
        "unexpected configured NU6.3 fixture schedule",
    )?;
    ensure(
        index.last().map(|entry| entry.height) == Some(ACTIVATION - 1),
        "NU6.3 fixture must start from the authenticated H419 NU6.2 tip",
    )?;
    let first_new_control = controls.len();

    let (orchard_commitments, spent_h407, retained_orchard) =
        recover_retained_orchard_notes(output, index)?;
    ensure(
        spent_h407.origin_height == 407,
        "NU6.3 fixture did not locate the historical H407 Orchard note",
    )?;
    ensure(
        retained_orchard.origin_height == 413
            && retained_orchard.position < orchard_commitments.len(),
        "NU6.3 fixture did not retain the checked H413 Orchard note coordinate",
    )?;
    let mut ironwood_commitments = Vec::new();

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION)?;
    let pre_activation_history_root = template.parent_history_root;
    let (activation_coinbase, activation_ironwood) = ironwood_coinbase(
        engine.network(),
        &template,
        0xe0,
        &transparent_key.address,
        [0; 32],
        &ironwood_commitments,
    )?;
    assert_bundle_shape(&activation_coinbase, BundlePool::Ironwood, 1)?;
    ensure(zero_ovk_recovery(&activation_coinbase)?, "activation coinbase does not recover as Ironwood V3")?;
    let action = activation_coinbase.ironwood_bundle().expect("checked Ironwood bundle").actions().first();
    ensure(try_output_recovery_with_ovk(
        &orchard::note_encryption::OrchardDomain::for_action(action),
        &orchard::keys::OutgoingViewingKey::from([0; 32]),
        action, action.cv_net(), &action.encrypted_note().out_ciphertext,
    ).is_none(), "Ironwood output must not recover in the Orchard domain")?;
    verify_nu63_bundle(&activation_coinbase, BundlePool::Ironwood)?;
    let activation = candidate(&template, vec![activation_coinbase.clone()])?;
    let activation_raw = serialize_block(&activation)?;

    controls.push(
        rejected_control(
            engine,
            "nu63-ironwood-proof-invalid",
            &template,
            mutate_ironwood_field(
                &activation_raw,
                0,
                OrchardField::Proof,
                template.parent_history_root,
            )?,
            "ironwood_proof",
            Some(15),
        )
        .await?,
    );
    for (name, delta) in [
        ("nu63-ironwood-proof-short", -1),
        ("nu63-ironwood-proof-long", 1),
    ] {
        let raw = change_ironwood_proof_length(&activation_raw, 0, delta)?;
        controls.push(parser_control(engine, name, &template, raw, "ironwood_proof_length").await?);
    }
    // Bind the wrong recovery ciphertext to a fresh proof and signatures.
    // Flipping ciphertext in a signed V6 would fail the preceding proof job's sighash.
    let (wrong_ovk, _) = ironwood_coinbase(
        engine.network(), &template, 0x35, &transparent_key.address, [1; 32], &ironwood_commitments,
    )?;
    verify_nu63_bundle(&wrong_ovk, BundlePool::Ironwood)?;
    ensure(!zero_ovk_recovery(&wrong_ovk)?, "nonzero-OVK control unexpectedly recovers under zero OVK")?;
    controls.push(
        rejected_control(
            engine,
            "nu63-ironwood-coinbase-recovery",
            &template,
            serialize_block(&candidate(&template, vec![wrong_ovk])?)?,
            "ironwood_recovery",
            Some(17),
        )
        .await?,
    );
    let spends_enabled = spend_enabled_ironwood_coinbase(&activation_coinbase, 0x36)?;
    verify_nu63_bundle(&spends_enabled, BundlePool::Ironwood)?;
    ensure(zero_ovk_recovery(&spends_enabled)?, "coinbase spend-flag control has unrelated recovery failure")?;
    controls.push(
        rejected_control(
            engine,
            "nu63-ironwood-coinbase-spends-enabled",
            &template,
            serialize_block(&candidate(&template, vec![spends_enabled])?)?,
            "coinbase_enable_spends_ironwood",
            None,
        )
        .await?,
    );
    append_accepted(engine, output, index, activation_raw, ACTIVATION).await?;
    ironwood_commitments.push(activation_ironwood.commitment);

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 1)?;
    ensure(
        template.parent_history_root != pre_activation_history_root,
        "NU6.3 activation did not install its separate history epoch",
    )?;
    let activation_change_value = split_value(activation_ironwood.value, 2, 0)?;
    let activation_transparent_value =
        subtract_value(activation_ironwood.value, activation_change_value)?;
    let (activation_spend, activation_change, activation_transparent) = ironwood_spend_to_transparent(
        engine.network(),
        &template,
        &activation_ironwood,
        activation_change_value,
        activation_transparent_value,
        &transparent_key.address,
        0xe1,
        BundlePadding::UNPADDED,
        &ironwood_commitments,
    )?;
    assert_bundle_shape(&activation_spend, BundlePool::Ironwood, 1)?;
    verify_nu63_bundle(&activation_spend, BundlePool::Ironwood)?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xe2, &transparent_key.address)?;
    let activation_spend_block = candidate(&template, vec![coinbase, activation_spend])?;
    let activation_spend_raw = serialize_block(&activation_spend_block)?;
    let mut old_epoch = activation_spend_block.clone();
    recommit_and_mine(&mut old_epoch, pre_activation_history_root)?;
    controls.push(
        rejected_control(
            engine,
            "nu63-old-history-root",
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
        activation_spend_raw,
        ACTIVATION + 1,
    )
    .await?;
    ironwood_commitments.push(activation_change.commitment);

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 2)?;
    let orchard_change_value = split_value(retained_orchard.owned.value, 2, 0)?;
    let orchard_transparent_value =
        subtract_value(retained_orchard.owned.value, orchard_change_value)?;
    let (v5_orchard, v5_orchard_change, v5_orchard_transparent) = v5_orchard_post_nu63(
        engine.network(),
        &template,
        &retained_orchard.owned,
        orchard_change_value,
        orchard_transparent_value,
        &transparent_key.address,
        0xe3,
        &orchard_commitments,
        &[],
        Zatoshis::ZERO,
    )?;
    assert_bundle_shape(&v5_orchard, BundlePool::Orchard, 2)?;
    ensure(
        v5_orchard.version() == 5
            && v5_orchard.consensus_branch_id() == BranchId::Nu6_3
            && v5_orchard
                .orchard_flags()
                .is_some_and(|flags| !flags.cross_address_enabled()),
        "post-NU6.3 V5 Orchard witness does not use the restricted V3 circuit input",
    )?;
    verify_nu63_bundle(&v5_orchard, BundlePool::Orchard)?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xe4, &transparent_key.address)?;
    let v5_block = candidate(&template, vec![coinbase.clone(), v5_orchard.clone()])?;
    let v5_raw = serialize_block(&v5_block)?;

    let historical = fixed_circuit_v5_orchard_spend(&retained_orchard.owned, 0xe5)?;
    verify_fixed_nu62_bundle(&historical)?;
    controls.push(
        rejected_control(
            engine,
            "nu63-fixed-circuit-v5-orchard",
            &template,
            serialize_block(&candidate(
                &template,
                vec![coinbase.clone(), historical.source_transaction],
            )?)?,
            "orchard_proof",
            Some(11),
        )
        .await?,
    );
    controls.push(
        rejected_control(
            engine,
            "nu63-v5-wrong-wire-branch",
            &template,
            replace_v5_branch_id(
                &v5_raw,
                1,
                BranchId::Nu6_2,
                template.parent_history_root,
            )?,
            "nu6_3_branch_id",
            None,
        )
        .await?,
    );
    let mut stale_carry = v5_block.clone();
    recommit_and_mine(&mut stale_carry, pre_activation_history_root)?;
    controls.push(
        rejected_control(
            engine,
            "nu63-stale-history-carry",
            &template,
            serialize_block(&stale_carry)?,
            "history_carry",
            None,
        )
        .await?,
    );
    append_accepted(engine, output, index, v5_raw, ACTIVATION + 2).await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 3)?;
    let v4 = v4_transparent_spend(
        engine.network(),
        &template,
        &activation_transparent,
        transparent_key,
        0xe6,
    )?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xe7, &transparent_key.address)?.as_ref(),
        ACTIVATION + 3,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![coinbase, v4])?)?,
        ACTIVATION + 3,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 4)?;
    let (v6_transfer, transferred_ironwood) = v6_orchard_to_ironwood(
        engine.network(),
        &template,
        &v5_orchard_change,
        &ironwood_commitments,
        0xe8,
    )?;
    assert_bundle_shape(&v6_transfer, BundlePool::Orchard, 2)?;
    assert_bundle_shape(&v6_transfer, BundlePool::Ironwood, 1)?;
    verify_nu63_bundle(&v6_transfer, BundlePool::Orchard)?;
    verify_nu63_bundle(&v6_transfer, BundlePool::Ironwood)?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xe9, &transparent_key.address)?.as_ref(),
        ACTIVATION + 4,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    let v6_transfer_block = candidate(&template, vec![coinbase, v6_transfer.clone()])?;
    let v6_transfer_raw = serialize_block(&v6_transfer_block)?;
    controls.push(
        rejected_control(
            engine,
            "nu63-orchard-proof-invalid",
            &template,
            mutate_orchard_field(
                &v6_transfer_raw,
                1,
                OrchardField::Proof,
                template.parent_history_root,
            )?,
            "orchard_proof",
            Some(11),
        )
        .await?,
    );
    controls.push(
        rejected_control(
            engine,
            "nu63-mixed-ironwood-proof-invalid",
            &template,
            mutate_ironwood_field(
                &v6_transfer_raw,
                1,
                OrchardField::Proof,
                template.parent_history_root,
            )?,
            "ironwood_proof",
            Some(15),
        )
        .await?,
    );
    for (name, delta) in [
        ("nu63-orchard-proof-short", -1),
        ("nu63-orchard-proof-long", 1),
    ] {
        let raw = change_orchard_proof_length(&v6_transfer_raw, 1, delta)?;
        controls.push(parser_control(engine, name, &template, raw, "orchard_proof_length").await?);
    }
    for (name, delta) in [
        ("nu63-mixed-ironwood-proof-short", -1),
        ("nu63-mixed-ironwood-proof-long", 1),
    ] {
        let raw = change_ironwood_proof_length(&v6_transfer_raw, 1, delta)?;
        controls.push(parser_control(engine, name, &template, raw, "ironwood_proof_length").await?);
    }
    controls.push(
        parser_control(
            engine,
            "nu63-orchard-cross-address-enabled",
            &template,
            mutate_bundle_flags(
                &v6_transfer_raw,
                1,
                BundlePool::Orchard,
                0b0000_0100,
            )?,
            "orchard_cross_address_flag",
        )
        .await?,
    );
    controls.push(parser_control(
        engine, "nu63-ironwood-reserved-flag", &template,
        mutate_bundle_flags(&v6_transfer_raw, 1, BundlePool::Ironwood, 0x80)?,
        "ironwood_reserved_flag",
    ).await?);
    controls.push(
        parser_control(
            engine,
            "nu63-v6-wrong-wire-branch",
            &template,
            replace_v6_branch_id(&v6_transfer_raw, 1, BranchId::Nu6_2)?,
            "nu6_3_branch_id",
        )
        .await?,
    );
    append_accepted(engine, output, index, v6_transfer_raw, ACTIVATION + 4).await?;
    ironwood_commitments.push(transferred_ironwood.commitment);

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 5)?;
    let v6_sapling = v6_sapling_from_transparent(
        engine.network(),
        &template,
        &v5_orchard_transparent,
        transparent_key,
        0xea,
    )?;
    ensure(
        v6_sapling.transaction.version() == 6
            && v6_sapling.transaction.consensus_branch_id() == BranchId::Nu6_3
            && v6_sapling
                .transaction
                .sapling_bundle()
                .is_some_and(|bundle| {
                    bundle.shielded_spends().is_empty() && bundle.shielded_outputs().len() == 2
                })
            && v6_sapling.transaction.orchard_bundle().is_none()
            && v6_sapling.transaction.ironwood_bundle().is_none(),
        "V6 Sapling output-only witness did not preserve its exact pool shape",
    )?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xeb, &transparent_key.address)?.as_ref(),
        ACTIVATION + 5,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    let sapling_raw =
        serialize_block(&candidate(&template, vec![coinbase, v6_sapling.transaction.clone()])?)?;
    controls.push(parser_control(
        engine, "nu63-v6-invalid-version-group", &template,
        replace_v6_version_group(&sapling_raw, 1)?, "nu63_version_group",
    ).await?);
    let mut truncated = sapling_raw.clone();
    ensure(truncated.ends_with(&[0, 0]), "expected two absent Orchard-family wire action counts")?;
    truncated.pop();
    controls.push(parser_control(
        engine, "nu63-v6-missing-ironwood-count", &template, truncated, "nu63_conditional_fields",
    ).await?);
    append_accepted(engine, output, index, sapling_raw, ACTIVATION + 5)
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 6)?;
    let transferred_change_value = split_value(transferred_ironwood.value, 2, 0)?;
    let transferred_transparent_value =
        subtract_value(transferred_ironwood.value, transferred_change_value)?;
    let (transferred_spend, transferred_change, _) = ironwood_spend_to_transparent(
        engine.network(),
        &template,
        &transferred_ironwood,
        transferred_change_value,
        transferred_transparent_value,
        &transparent_key.address,
        0xec,
        BundlePadding::UNPADDED,
        &ironwood_commitments,
    )?;
    let sapling_ancestor = v6_sapling_from_transparent(
        engine.network(),
        &template,
        &v6_sapling.transparent,
        transparent_key,
        0xf4,
    )?;
    assert_bundle_shape(&transferred_spend, BundlePool::Ironwood, 1)?;
    verify_nu63_bundle(&transferred_spend, BundlePool::Ironwood)?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xed, &transparent_key.address)?.as_ref(),
        ACTIVATION + 6,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(
            &template,
            vec![coinbase, transferred_spend, sapling_ancestor.transaction],
        )?)?,
        ACTIVATION + 6,
    )
    .await?;
    ironwood_commitments.push(transferred_change.commitment);

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 7)?;
    let absent_coinbase = transparent_coinbase(engine.network(), &template, 0xee, &transparent_key.address)?;
    ensure(
        absent_coinbase.ironwood_bundle().is_none(),
        "absent-Ironwood continuation unexpectedly carries an Ironwood bundle",
    )?;
    let (duplicate, _, _) = ironwood_spend_to_transparent(
        engine.network(), &template, &transferred_ironwood, transferred_change_value,
        transferred_transparent_value, &transparent_key.address, 0x37, BundlePadding::UNPADDED,
        &ironwood_commitments,
    )?;
    verify_nu63_bundle(&duplicate, BundlePool::Ironwood)?;
    controls.push(rejected_control(
        engine, "nu63-ironwood-double-spend", &template,
        serialize_block(&candidate(&template, vec![absent_coinbase.clone(), duplicate])?)?,
        "duplicate_nullifier", None,
    ).await?);
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&candidate(&template, vec![absent_coinbase])?)?,
        ACTIVATION + 7,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 8)?;
    let first_change_value = split_value(activation_change.value, 2, 0)?;
    let first_transparent_value = subtract_value(activation_change.value, first_change_value)?;
    let (first_multiple, _, _) = ironwood_spend_to_transparent(
        engine.network(),
        &template,
        &activation_change,
        first_change_value,
        first_transparent_value,
        &transparent_key.address,
        0xef,
        BundlePadding::UNPADDED,
        &ironwood_commitments,
    )?;
    let second_change_value = split_value(transferred_change.value, 2, 0)?;
    let second_transparent_value = subtract_value(transferred_change.value, second_change_value)?;
    let (second_multiple, _, _) = ironwood_spend_to_transparent(
        engine.network(),
        &template,
        &transferred_change,
        second_change_value,
        second_transparent_value,
        &transparent_key.address,
        0xf0,
        BundlePadding::DEFAULT,
        &ironwood_commitments,
    )?;
    assert_bundle_shape(&first_multiple, BundlePool::Ironwood, 1)?;
    assert_bundle_shape(&second_multiple, BundlePool::Ironwood, 2)?;
    let coinbase = transparent_coinbase(engine.network(), &template, 0xf1, &transparent_key.address)?;
    let multiple = candidate(
        &template,
        vec![coinbase, first_multiple, second_multiple],
    )?;
    ensure(
        multiple
            .transactions
            .iter()
            .skip(1)
            .filter(|transaction| transaction.ironwood_bundle().is_some())
            .count()
            == 2,
        "NU6.3 multi-Ironwood block does not contain exactly two Ironwood-bearing transactions",
    )?;
    append_accepted(
        engine,
        output,
        index,
        serialize_block(&multiple)?,
        ACTIVATION + 8,
    )
    .await?;

    let template = next_template(engine, clock).await?;
    require_template_height(&template, ACTIVATION + 9)?;
    let retained_sapling = recover_h425_sapling_note(output, index)?;
    ensure(
        retained_sapling.position > 0 && retained_sapling.anchor != retained_sapling.prior_anchor,
        "H425 Sapling note does not retain distinct accepted ancestry anchors",
    )?;
    let sapling_spend = v6_sapling_spend_to_transparent(
        engine.network(),
        &template,
        &retained_sapling,
        retained_sapling.anchor,
        retained_sapling.path.clone(),
        0xf5,
    )?;
    let reanchored_sapling = v6_sapling_spend_to_transparent(
        engine.network(),
        &template,
        &retained_sapling,
        retained_sapling.prior_anchor,
        retained_sapling.prior_path.clone(),
        0xf5,
    )?;
    verify_v6_sapling_bundle(&sapling_spend)?;
    verify_v6_sapling_bundle(&reanchored_sapling)?;
    ensure(
        sapling_spend.hash() == reanchored_sapling.hash(),
        "V6 Sapling reanchoring unexpectedly changed the TXID",
    )?;
    ensure(
        sapling_spend.inputs().is_empty()
            && sapling_spend
                .sapling_bundle()
                .is_some_and(|bundle| {
                    bundle.shielded_spends().len() == 1 && bundle.shielded_outputs().len() == 2
                })
            && sapling_spend.orchard_bundle().is_none()
            && sapling_spend.ironwood_bundle().is_none(),
        "V6 Sapling spend did not preserve the required genuine-spend pool shape",
    )?;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), &template, 0xf6, &transparent_key.address)?.as_ref(),
        ACTIVATION + 9,
        TRANSPARENT_SPEND_FEE as i64,
    )?;
    let sapling_spend_raw =
        serialize_block(&candidate(&template, vec![coinbase.clone(), sapling_spend.clone()])?)?;
    let reanchored_raw =
        serialize_block(&candidate(&template, vec![coinbase, reanchored_sapling])?)?;
    controls.push(
        rejected_control(
            engine,
            "nu63-v6-sapling-known-anchor-proof-binding",
            &template,
            reuse_sapling_proof_at_known_anchor(
                &reanchored_raw,
                1,
                &sapling_spend,
                template.parent_history_root,
            )?,
            "sapling_anchor_proof_binding",
            Some(6),
        )
        .await?,
    );
    append_accepted(
        engine,
        output,
        index,
        sapling_spend_raw,
        ACTIVATION + 9,
    )
    .await?;

    for height in ACTIVATION + 10..CUTOFF {
        let template = next_template(engine, clock).await?;
        require_template_height(&template, height)?;
        let coinbase = transparent_coinbase(engine.network(), &template, 0xf2, &transparent_key.address)?;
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

    if schedule.flavor == FixtureFlavor::Nu63 {
        let template = next_template(engine, clock).await?;
        require_template_height(&template, CUTOFF)?;
        let coinbase = transparent_coinbase(engine.network(), &template, 0xf3, &transparent_key.address)?;
        for (name, candidate) in [
            (
                "nu7-actual-boundary",
                candidate(&template, vec![coinbase.clone()])?,
            ),
            (
                "nu7-false-claimed-height",
                candidate(
                    &template,
                    vec![coinbase_with_height_claim(&coinbase, CUTOFF - 1)?],
                )?,
            ),
        ] {
            let control = unsupported_control(
                engine,
                name,
                &template,
                serialize_block(&candidate)?,
                "nu7_boundary",
                "nu7",
            )
            .await?;
            ensure(
                control.witness_height == Some(CUTOFF),
                "NU7 boundary control omitted its configured witness height",
            )?;
            controls.push(control);
        }
    }
    ensure(
        index.last().map(|entry| entry.height) == Some(CUTOFF - 1),
        "NU6.3 fixture did not stop at the final supported height",
    )?;
    Ok(())
}

fn recover_retained_orchard_notes(
    output: &Path,
    index: &[PrefixEntry],
) -> Result<(Vec<orchard::tree::MerkleHashOrchard>, RetainedOrchard, RetainedOrchard)> {
    let spent_key = orchard_key(SPENT_H407_SEED, "historical H407")?;
    let retained_key = orchard_key(UNSPENT_H413_SEED, "retained H413")?;
    let spent_fvk = orchard::keys::FullViewingKey::from(&spent_key);
    let retained_fvk = orchard::keys::FullViewingKey::from(&retained_key);
    let spent_ivk = orchard::keys::PreparedIncomingViewingKey::new(
        &spent_fvk.to_ivk(orchard::keys::Scope::Internal),
    );
    let retained_ivk = orchard::keys::PreparedIncomingViewingKey::new(
        &retained_fvk.to_ivk(orchard::keys::Scope::Internal),
    );
    let mut commitments = Vec::new();
    let mut nullifiers = Vec::new();
    let mut spent = None;
    let mut retained = None;

    for entry in index {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for transaction in &block.transactions {
            for action in transaction.orchard_actions() {
                let position = commitments.len();
                if entry.height == 407 {
                    if let Some((note, _, _)) = try_note_decryption(
                        &orchard::note_encryption::OrchardDomain::for_action(action),
                        &spent_ivk,
                        action,
                    ) {
                        ensure(
                            spent.replace((note, position)).is_none(),
                            "NU6.3 fixture found more than one H407 historical Orchard note",
                        )?;
                    }
                }
                if entry.height == 413 {
                    if let Some((note, _, _)) = try_note_decryption(
                        &orchard::note_encryption::OrchardDomain::for_action(action),
                        &retained_ivk,
                        action,
                    ) {
                        ensure(
                            retained.replace((note, position)).is_none(),
                            "NU6.3 fixture found more than one retained H413 Orchard note",
                        )?;
                    }
                }
                nullifiers.push(action.nullifier().to_bytes());
                commitments.push(orchard::tree::MerkleHashOrchard::from_cmx(action.cmx()));
            }
        }
    }

    let (spent_note, spent_position) = spent.ok_or("NU6.3 fixture cannot locate its H407 note")?;
    ensure(
        nullifiers.contains(&spent_note.nullifier(&spent_fvk).to_bytes()),
        "H407 Orchard note was not spent by the retained NU6.2 prefix",
    )?;
    let (retained_note, retained_position) =
        retained.ok_or("NU6.3 fixture cannot locate its H413 note")?;
    ensure(
        !nullifiers.contains(&retained_note.nullifier(&retained_fvk).to_bytes()),
        "selected H413 Orchard note was already spent by the retained NU6.2 prefix",
    )?;

    let retained_owned = |key: orchard::keys::SpendingKey,
                          note: orchard::Note,
                          position: usize,
                          origin_height: u32|
     -> Result<RetainedOrchard> {
        let commitment = *commitments
            .get(position)
            .ok_or("retained Orchard position is absent from the reconstructed tree")?;
        let (anchor, path) = orchard_witness(&commitments, position)?;
        let value = Zatoshis::from_u64(note.value().inner()).map_err(display)?;
        Ok(RetainedOrchard {
            owned: OwnedOrchard {
                key,
                note,
                anchor,
                path,
                value,
                commitment,
            },
            origin_height,
            position,
        })
    };
    let spent = retained_owned(spent_key, spent_note, spent_position, 407)?;
    let retained = retained_owned(retained_key, retained_note, retained_position, 413)?;
    Ok((commitments, spent, retained))
}

fn recover_h425_sapling_note(output: &Path, index: &[PrefixEntry]) -> Result<OwnedSapling> {
    ensure(
        index.last().map(|entry| entry.height) == Some(ACTIVATION + 8),
        "V6 Sapling spend must reconstruct its witness from accepted H0-428 ancestry",
    )?;
    let key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[0xea; 32])
        .ok_or("invalid deterministic H425 Sapling spending key")?;
    let dfvk = key.to_diversifiable_full_viewing_key();
    let ivk = sapling_crypto::note_encryption::PreparedIncomingViewingKey::new(
        &dfvk.fvk().vk.ivk(),
    );
    let mut tree = Some(CommitmentTree::<SaplingNode, 32>::empty());
    let mut witness: Option<IncrementalWitness<SaplingNode, 32>> = None;
    let mut retained = None;
    let mut prior = None;

    for entry in index {
        let block = parse_block(&checked_raw(output, entry)?)?;
        for transaction in &block.transactions {
            for note_output in transaction.sapling_outputs() {
                let node = SaplingNode::from_cmu(note_output.cmu());
                if let Some(witness) = witness.as_mut() {
                    witness
                        .append(node)
                        .map_err(|()| "Sapling witness append overflow".to_owned())?;
                    continue;
                }

                let position = tree
                    .as_ref()
                    .ok_or("Sapling tree was consumed before finding the H425 note")?
                    .size();
                tree.as_mut()
                    .ok_or("Sapling tree was consumed before appending the H425 note")?
                    .append(node)
                    .map_err(|()| "Sapling commitment tree overflow".to_owned())?;
                if entry.height != ACTIVATION + 5 {
                    continue;
                }
                let Some((note, _, _)) =
                    try_sapling_note_decryption(&ivk, note_output, Zip212Enforcement::On)
                else {
                    continue;
                };
                ensure(
                    retained.is_none(),
                    "NU6.3 fixture found more than one retained H425 Sapling note",
                )?;
                let current_tree = tree
                    .take()
                    .ok_or("Sapling tree disappeared while retaining the H425 note")?;
                let retained_witness =
                    IncrementalWitness::from_tree(current_tree).ok_or("Sapling witness unavailable")?;
                retained = Some((note, position));
                witness = Some(retained_witness);
            }
        }
        if entry.height == ACTIVATION + 5 {
            let at_h425 = witness.as_ref().ok_or("NU6.3 fixture cannot locate its H425 Sapling note")?;
            prior = Some((at_h425.root().into(), at_h425.path().ok_or("H425 Sapling witness path unavailable")?));
        }
    }

    let (note, position) = retained.ok_or("NU6.3 fixture cannot locate its H425 Sapling note")?;
    let (prior_anchor, prior_path) = prior.ok_or("NU6.3 fixture did not retain the accepted H425 anchor")?;
    let witness = witness.ok_or("NU6.3 fixture lost its H425 Sapling witness")?;
    let anchor = witness.root().into();
    let path = witness
        .path()
        .ok_or("H425 Sapling witness path unavailable after accepted ancestry")?;
    let value = Zatoshis::from_u64(note.value().inner()).map_err(display)?;
    Ok(OwnedSapling {
        key,
        note,
        anchor,
        path,
        prior_anchor,
        prior_path,
        value,
        position,
    })
}

async fn parser_control(
    engine: &mut Engine,
    name: &'static str,
    template: &CandidateTemplate,
    raw: Vec<u8>,
    target: &'static str,
) -> Result<PendingControl> {
    ensure(
        parse_block(&raw).is_err(),
        "parser control {name} unexpectedly deserialized",
    )?;
    rejected_control(engine, name, template, raw, target, None).await
}

fn ironwood_coinbase(
    network: &Network,
    template: &CandidateTemplate,
    domain: u8,
    miner_address: &TransparentAddress,
    ovk: [u8; 32],
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
) -> Result<(Arc<Transaction>, OwnedIronwood)> {
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools)
        .map_err(display)?;
    let miner_reward = miner_coordinate(network, height, subsidy)?;
    let ironwood_value = split_value(miner_reward, 2, 0)?;
    let transparent_value = subtract_value(miner_reward, ironwood_value)?;
    let key = orchard_key([domain; 32], "Ironwood coinbase")?;
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let address = fvk.address_at(0u32, orchard::keys::Scope::External);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(height.0),
        BuildConfig::Coinbase { miner_data: None },
    );
    builder
        .add_transparent_output(miner_address, transparent_value)
        .map_err(display)?;
    let funding = funding_stream_values(height, network, subsidy).map_err(display)?;
    for receiver in [
        FundingStreamReceiver::Ecc,
        FundingStreamReceiver::ZcashFoundation,
        FundingStreamReceiver::MajorGrants,
    ] {
        let Some(value) = funding.get(&receiver) else { continue };
        let address = funding_stream_address(height, network, receiver)
            .ok_or("configured direct funding stream has no recipient")?;
        builder
            .add_transparent_output(
                &TransparentAddress::try_from(*address).map_err(display)?,
                Zatoshis::try_from(*value).map_err(display)?,
            )
            .map_err(display)?;
    }
    for (address, value) in lockbox_outputs(network, height)? {
        builder.add_transparent_output(&address, value).map_err(display)?;
    }
    builder
        .add_ironwood_output::<Infallible>(
            Some(orchard::keys::OutgoingViewingKey::from(ovk)),
            address,
            ironwood_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3);
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(
        transaction.version() == 6
            && transaction.consensus_branch_id() == BranchId::Nu6_3
            && transaction.orchard_bundle().is_none()
            && transaction.ironwood_flags().is_some_and(|flags| {
                !flags.spends_enabled() && flags.outputs_enabled() && flags.cross_address_enabled()
            }),
        "NU6.3 activation coinbase is not a V6 output-only Ironwood transaction",
    )?;
    let owned = owned_ironwood_output(
        &built,
        key,
        ironwood_value,
        prior_commitments,
        orchard::keys::Scope::External,
    )?;
    Ok((transaction, owned))
}

fn spend_enabled_ironwood_coinbase(base: &Transaction, domain: u8) -> Result<Arc<Transaction>> {
    let height = BlockHeight::from_u32(ACTIVATION);
    let branch = BranchId::Nu6_3;
    let transparent = base.transparent_bundle().ok_or("coinbase lacks its transparent bundle")?;
    let prev = base.ironwood_bundle().ok_or("coinbase lacks its Ironwood bundle")?;
    let balance = i64::from(*prev.value_balance());
    ensure(balance < 0, "coinbase must fund the Ironwood output")?;
    let key = orchard_key([domain; 32], "spend-enabled Ironwood coinbase")?;
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let revision = orchard::bundle::BundleVersion::ironwood_v3();
    let mut builder = orchard::builder::Builder::new(
        orchard::builder::BundleType::UNPADDED, revision, revision.default_flags(), *prev.anchor(),
    ).map_err(display)?;
    builder.add_output(
        Some(orchard::keys::OutgoingViewingKey::from([0; 32])),
        fvk.address_at(0u32, orchard::keys::Scope::External),
        orchard::value::NoteValue::from_raw(balance.unsigned_abs()),
        *MemoBytes::empty().as_array(),
    ).map_err(display)?;
    let mut rng = StdRng::from_seed([domain; 32]);
    let (bundle, _) = builder.build(&mut rng).map_err(display)?
        .ok_or("spend-enabled builder omitted Ironwood")?;
    ensure(bundle.flags().spends_enabled(), "transactional Ironwood builder must enable spends")?;
    let unsigned = TransactionData::<UnsignedIronwoodCoinbase>::from_parts_v6(
        branch, base.raw_lock_time(), height,
        Some(bundle::Bundle {
            vin: vec![TxIn::coinbase(height, None).map_err(display)?],
            vout: transparent.vout.clone(),
            authorization: zcash_transparent::builder::Coinbase,
        }), None, None, Some(bundle),
    );
    let digests = PrecomputedSighashData::new_zip244(unsigned).map_err(|_| "expected V6 sighash context")?;
    let sighash = *digests.signature_hash(&SignableInput::Shielded).as_ref();
    let bundle = digests.tx().ironwood_bundle().cloned().ok_or("unsigned coinbase lacks Ironwood")?
        .create_proof(cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3), &mut rng)
        .and_then(|bundle| bundle.apply_signatures(&mut rng, sighash, &[])).map_err(display)?;
    let transaction = TransactionData::<Authorized>::from_parts_v6(
        branch, base.raw_lock_time(), height,
        Some(transparent.clone()), None, None, Some(bundle),
    ).freeze().map_err(display)?;
    parsed_transaction(&transaction)
}

#[allow(clippy::too_many_arguments)]
fn ironwood_spend_to_transparent(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedIronwood,
    change_value: Zatoshis,
    transparent_value: Zatoshis,
    transparent_address: &TransparentAddress,
    domain: u8,
    padding: BundlePadding,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
) -> Result<(Arc<Transaction>, OwnedIronwood, SpendableTransparent)> {
    ensure(
        u64::from(change_value)
            .checked_add(u64::from(transparent_value))
            == Some(u64::from(owned.value)),
        "Ironwood spend does not conserve the owned note value",
    )?;
    let fvk = orchard::keys::FullViewingKey::from(&owned.key);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: Some(owned.anchor),
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: padding,
        },
    );
    builder
        .add_ironwood_spend::<Infallible>(fvk.clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    builder
        .add_ironwood_output::<Infallible>(
            None,
            fvk.address_at(1u32, orchard::keys::Scope::Internal),
            change_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    builder
        .add_transparent_output(transparent_address, transparent_value)
        .map_err(display)?;
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3);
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
        transaction.version() == 6
            && transaction.consensus_branch_id() == BranchId::Nu6_3
            && transaction.orchard_bundle().is_none()
            && transaction
                .ironwood_flags()
                .is_some_and(|flags| flags.cross_address_enabled()),
        "Ironwood spend is not a V6 cross-address-enabled bundle",
    )?;
    let change = owned_ironwood_output(
        &built,
        owned.key.clone(),
        change_value,
        prior_commitments,
        orchard::keys::Scope::Internal,
    )?;
    let output = TxOut::new(transparent_value, transparent_address.script().into());
    Ok((
        transaction.clone(),
        change,
        SpendableTransparent {
            transaction,
            output,
            output_index: 0,
            value: transparent_value,
        },
    ))
}

#[allow(clippy::too_many_arguments)]
fn v5_orchard_post_nu63(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedOrchard,
    change_value: Zatoshis,
    transparent_value: Zatoshis,
    transparent_address: &TransparentAddress,
    domain: u8,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    inputs: &[SignedPrevout<'_>],
    fee: Zatoshis,
) -> Result<(Arc<Transaction>, OwnedOrchard, SpendableTransparent)> {
    ensure(
        u64::from(owned.value) + u64::from(transparent_input_total(inputs)?)
            == u64::from(change_value) + u64::from(transparent_value) + u64::from(fee),
        "V5 Orchard spend does not conserve its shielded and transparent inputs",
    )?;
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
    let signing = add_p2pkh_inputs(&mut builder, inputs)?;
    builder
        .add_orchard_spend::<Infallible>(fvk.clone(), owned.note.clone(), owned.path.clone())
        .map_err(display)?;
    builder
        .add_orchard_change_output::<Infallible>(
            fvk,
            None,
            orchard::keys::FullViewingKey::from(&owned.key)
                .address_at(1u32, orchard::keys::Scope::Internal),
            change_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    builder
        .add_transparent_output(transparent_address, transparent_value)
        .map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V5).map_err(display)?;
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3);
    let built = builder
        .build(
            &signing,
            &[],
            &[orchard::keys::SpendAuthorizingKey::from(&owned.key)],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    let change = owned_orchard_output(
        &built,
        owned.key.clone(),
        change_value,
        prior_commitments,
        orchard::keys::Scope::Internal,
    )?;
    let output = TxOut::new(transparent_value, transparent_address.script().into());
    Ok((
        transaction.clone(),
        change,
        SpendableTransparent {
            transaction,
            output,
            output_index: 0,
            value: transparent_value,
        },
    ))
}

pub(super) fn v6_orchard_to_ironwood(
    network: &Network,
    template: &CandidateTemplate,
    orchard_owned: &OwnedOrchard,
    ironwood_commitments: &[orchard::tree::MerkleHashOrchard],
    domain: u8,
) -> Result<(Arc<Transaction>, OwnedIronwood)> {
    v6_orchard_to_ironwood_with_context(
        network, template, orchard_owned, ironwood_commitments, domain, None,
    )
}

fn v6_orchard_to_ironwood_with_context(
    network: &Network,
    template: &CandidateTemplate,
    orchard_owned: &OwnedOrchard,
    ironwood_commitments: &[orchard::tree::MerkleHashOrchard],
    domain: u8,
    transparent_context: Option<(&[SignedPrevout<'_>], &TransparentAddress)>,
) -> Result<(Arc<Transaction>, OwnedIronwood)> {
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let orchard_change_value = split_value(orchard_owned.value, 3, 0)?;
    let ironwood_value = subtract_value(
        subtract_value(orchard_owned.value, orchard_change_value)?,
        fee,
    )?;
    let ironwood_key = orchard_key([domain; 32], "transferred Ironwood")?;
    let ironwood_fvk = orchard::keys::FullViewingKey::from(&ironwood_key);
    let orchard_fvk = orchard::keys::FullViewingKey::from(&orchard_owned.key);
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: Some(orchard_owned.anchor),
            ironwood_anchor: Some(orchard_anchor(ironwood_commitments)?),
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    let signing = if let Some((inputs, recipient)) = transparent_context {
        let signing = add_p2pkh_inputs(&mut builder, inputs)?;
        builder
            .add_transparent_output(recipient, transparent_input_total(inputs)?)
            .map_err(display)?;
        signing
    } else {
        TransparentSigningSet::new()
    };
    builder
        .add_orchard_spend::<Infallible>(
            orchard_fvk.clone(),
            orchard_owned.note.clone(),
            orchard_owned.path.clone(),
        )
        .map_err(display)?;
    builder
        .add_orchard_change_output::<Infallible>(
            orchard_fvk.clone(),
            None,
            orchard_fvk.address_at(2u32, orchard::keys::Scope::Internal),
            orchard_change_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    builder
        .add_ironwood_output::<Infallible>(
            None,
            ironwood_fvk.address_at(0u32, orchard::keys::Scope::External),
            ironwood_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3);
    let built = builder
        .build(
            &signing,
            &[],
            &[orchard::keys::SpendAuthorizingKey::from(&orchard_owned.key)],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    ensure(
        transaction.version() == 6
            && transaction.consensus_branch_id()
                == BranchId::for_height(network, BlockHeight::from_u32(template.candidate_height.0))
            && transaction
                .orchard_flags()
                .is_some_and(|flags| !flags.cross_address_enabled())
            && transaction
                .ironwood_flags()
                .is_some_and(|flags| flags.cross_address_enabled()),
        "V6 transfer did not preserve the active branch and distinct Orchard/Ironwood wire flags",
    )?;
    let ironwood = owned_ironwood_output(
        &built,
        ironwood_key,
        ironwood_value,
        ironwood_commitments,
        orchard::keys::Scope::External,
    )?;
    Ok((transaction, ironwood))
}

type SignedPrevout<'a> = (&'a SpendableTransparent, &'a TransparentKey);

fn transparent_input_total(inputs: &[SignedPrevout<'_>]) -> Result<Zatoshis> {
    inputs.iter().map(|(prevout, _)| prevout.value).sum::<Option<Zatoshis>>()
        .ok_or_else(|| "fixture transparent input total exceeds the monetary range".into())
}

fn add_p2pkh_inputs(
    builder: &mut Builder<&Network, ()>,
    inputs: &[SignedPrevout<'_>],
) -> Result<TransparentSigningSet> {
    let mut signing = TransparentSigningSet::new();
    for (prevout, key) in inputs {
        let secret = key.account
            .derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .map_err(display)?;
        let public = signing.add_key(secret);
        builder
            .add_transparent_p2pkh_input(
                public,
                OutPoint::new(prevout.transaction.hash().0, prevout.output_index),
                prevout.output.clone(),
            )
            .map_err(display)?;
    }
    Ok(signing)
}

fn v6_sapling_from_transparent(
    network: &Network,
    template: &CandidateTemplate,
    previous: &SpendableTransparent,
    key: &TransparentKey,
    domain: u8,
) -> Result<V6SaplingOutput> {
    let mut signing = TransparentSigningSet::new();
    let public = signing.add_key(
        key.account
            .derive_external_secret_key(NonHardenedChildIndex::ZERO)
            .map_err(display)?,
    );
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let sapling_value = Zatoshis::from_u64(50_000).map_err(display)?;
    let transparent_value = subtract_value(subtract_value(previous.value, sapling_value)?, fee)?;
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
        .ok_or("invalid deterministic Sapling spending key")?;
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(sapling_crypto::Anchor::empty_tree()),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_transparent_p2pkh_input(
            public,
            OutPoint::new(previous.transaction.hash().0, previous.output_index),
            previous.output.clone(),
        )
        .map_err(display)?;
    builder
        .add_transparent_output(&key.address, transparent_value)
        .map_err(display)?;
    builder
        .add_sapling_output::<Infallible>(
            None,
            sapling_key.default_address().1,
            sapling_value,
            MemoBytes::empty(),
        )
        .map_err(display)?;
    let built = builder
        .build(
            &signing,
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(display)?;
    let transaction = parsed_transaction(built.transaction())?;
    let output = TxOut::new(transparent_value, key.address.script().into());
    Ok(V6SaplingOutput {
        transaction: transaction.clone(),
        transparent: SpendableTransparent {
            transaction,
            output,
            output_index: 0,
            value: transparent_value,
        },
    })
}

fn v6_sapling_spend_to_transparent(
    network: &Network,
    template: &CandidateTemplate,
    owned: &OwnedSapling,
    anchor: sapling_crypto::Anchor,
    path: sapling_crypto::MerklePath,
    domain: u8,
) -> Result<Arc<Transaction>> {
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let transparent_value = subtract_value(owned.value, fee)?;
    let dfvk = owned.key.to_diversifiable_full_viewing_key();
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(anchor),
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_sapling_spend::<Infallible>(dfvk.fvk().clone(), owned.note.clone(), path)
        .map_err(display)?;
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([domain; 20]),
            transparent_value,
        )
        .map_err(display)?;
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
    ensure(
        transaction.version() == 6 && transaction.consensus_branch_id() == BranchId::Nu6_3,
        "H429 genuine Sapling spend did not serialize as V6/NU6.3",
    )?;
    Ok(transaction)
}

fn fixed_circuit_v5_orchard_spend(
    owned: &OwnedOrchard,
    domain: u8,
) -> Result<FixedCircuitWitness> {
    let fvk = orchard::keys::FullViewingKey::from(&owned.key);
    let version = orchard::bundle::BundleVersion::orchard_v2();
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
        .ok_or("fixed-circuit control has no Orchard bundle")?;
    let witness = v5_orchard_bundle(
        bundle,
        orchard::keys::SpendAuthorizingKey::from(&owned.key),
        BlockHeight::from_u32(ACTIVATION + 2),
        BranchId::Nu6_3,
        orchard::circuit::OrchardCircuitVersion::FixedPostNu6_2,
        domain,
    )?;
    assert_bundle_shape(&witness.source_transaction, BundlePool::Orchard, 1)?;
    ensure(
        witness.source_transaction.consensus_branch_id() == BranchId::Nu6_3
            && witness
                .source_transaction
                .orchard_flags()
                .is_some_and(|flags| !flags.cross_address_enabled()),
        "fixed-circuit control did not reparse as a post-NU6.3 V5 Orchard bundle",
    )?;
    Ok(witness)
}

fn v5_orchard_bundle(
    bundle: orchard::builder::UnauthorizedBundle<zcash_protocol::value::ZatBalance>,
    authorizing_key: orchard::keys::SpendAuthorizingKey,
    expiry: BlockHeight,
    branch: BranchId,
    circuit: orchard::circuit::OrchardCircuitVersion,
    domain: u8,
) -> Result<FixedCircuitWitness> {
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
    let bundle = digests
        .tx()
        .orchard_bundle()
        .cloned()
        .ok_or("fixed-circuit transaction omitted its Orchard bundle")?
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
        Some(bundle.clone()),
    )
    .freeze()
    .map_err(display)?;
    Ok(FixedCircuitWitness {
        source_transaction: parsed_transaction(&transaction)?,
        bundle,
        sighash,
    })
}

fn owned_ironwood_output(
    built: &zcash_primitives::transaction::builder::BuildResult,
    key: orchard::keys::SpendingKey,
    value: Zatoshis,
    prior_commitments: &[orchard::tree::MerkleHashOrchard],
    scope: orchard::keys::Scope,
) -> Result<OwnedIronwood> {
    let fvk = orchard::keys::FullViewingKey::from(&key);
    let ivk = orchard::keys::PreparedIncomingViewingKey::new(&fvk.to_ivk(scope));
    let position = built
        .ironwood_meta()
        .output_action_index(0)
        .ok_or("Ironwood builder omitted output metadata")?;
    let bundle = built.transaction().ironwood_bundle()
        .ok_or("Ironwood transaction has no bundle")?;
    let action = bundle.actions().get(position).ok_or("Ironwood transaction has no output action")?;
    let note = try_note_decryption(
        &orchard::note_encryption::IronwoodDomain::for_action(action),
        &ivk,
        action,
    )
    .map(|(note, _, _)| note)
    .ok_or("could not decrypt deterministic Ironwood output")?;
    let commitment = orchard::tree::MerkleHashOrchard::from_cmx(action.cmx());
    let mut commitments = prior_commitments.to_vec();
    commitments.extend(bundle.actions().iter().map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())));
    let (anchor, path) = orchard_witness(&commitments, prior_commitments.len() + position)?;
    Ok(OwnedIronwood {
        key,
        note,
        anchor,
        path,
        value,
        commitment,
    })
}

fn orchard_anchor(commitments: &[orchard::tree::MerkleHashOrchard]) -> Result<orchard::Anchor> {
    let mut tree = CommitmentTree::<orchard::tree::MerkleHashOrchard, 32>::empty();
    for commitment in commitments {
        tree.append(*commitment)
            .map_err(|()| "Orchard-family anchor tree overflow".to_owned())?;
    }
    Ok(tree.root().into())
}

fn assert_bundle_shape(transaction: &Transaction, pool: BundlePool, actions: usize) -> Result<()> {
    let bundle = match pool {
        BundlePool::Orchard => transaction.orchard_bundle(),
        BundlePool::Ironwood => transaction.ironwood_bundle(),
    }
    .ok_or("expected Orchard-family bundle is absent")?;
    ensure(
        bundle.actions().len() == actions
            && bundle.authorization().proof().as_ref().len()
                == orchard::Proof::expected_proof_size(actions),
        "Orchard-family bundle does not have the required independent action count and proof length",
    )
}

fn zero_ovk_recovery(transaction: &Transaction) -> Result<bool> {
    let bundle = transaction
        .ironwood_bundle()
        .ok_or("activation transaction omits its Ironwood bundle")?;
    let ovk = orchard::keys::OutgoingViewingKey::from([0; 32]);
    Ok(bundle.actions().iter().all(|action| {
        try_output_recovery_with_ovk(
            &orchard::note_encryption::IronwoodDomain::for_action(action),
            &ovk, action, action.cv_net(), &action.encrypted_note().out_ciphertext,
        ).is_some_and(|(note, _, _)| note.version() == orchard::NoteVersion::V3)
    }))
}

fn verify_nu63_bundle(transaction: &Transaction, pool: BundlePool) -> Result<()> {
    let sighash = transaction
        .sighash(
            NetworkUpgrade::Nu6_3,
            HashType::ALL,
            Arc::new(Vec::new()),
            None,
        )
        .map_err(display)?;
    let bundle = match pool {
        BundlePool::Orchard => transaction.orchard_bundle(),
        BundlePool::Ironwood => transaction.ironwood_bundle(),
    }
    .cloned()
    .ok_or("NU6.3 witness omits the expected Orchard-family bundle")?;
    ensure(
        Item::new(bundle, sighash).verify_single(&VERIFYING_KEY_NU6_3_ONWARD),
        "NU6.3 witness does not verify under the pinned PostNu6_3 key",
    )
}

fn verify_v6_sapling_bundle(transaction: &Transaction) -> Result<()> {
    let sighash = transaction
        .sighash(
            NetworkUpgrade::Nu6_3,
            HashType::ALL,
            Arc::new(Vec::new()),
            None,
        )
        .map_err(display)?;
    let bundle = transaction
        .sapling_bundle()
        .cloned()
        .ok_or("V6 Sapling witness omits its bundle")?;
    let mut verifier = sapling_crypto::BatchValidator::new();
    ensure(
        verifier.check_bundle(bundle, sighash.0),
        "V6 Sapling witness has invalid bundle authorization",
    )?;
    let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
    ensure(
        verifier.validate(&spend_key, &output_key, StdRng::from_seed([0xf5; 32])),
        "V6 Sapling witness does not verify under the pinned Sapling keys",
    )
}

fn verify_fixed_nu62_bundle(witness: &FixedCircuitWitness) -> Result<()> {
    let mut verifier = orchard::bundle::BatchValidator::new(&VERIFYING_KEY_NU6_2);
    verifier
        .add_bundle(&witness.bundle, witness.sighash)
        .map_err(display)?;
    ensure(
        verifier.validate(StdRng::from_seed([0xe5; 32])),
        "NU6.3 wrong-key control does not verify under its genuine fixed NU6.2 key",
    )
}

fn mutate_ironwood_field(
    raw: &[u8],
    transaction_index: usize,
    field: OrchardField,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block
        .transactions
        .get(transaction_index)
        .ok_or("Ironwood control transaction is absent")?;
    let bundle = transaction
        .ironwood_bundle()
        .ok_or("Ironwood control has no bundle")?;
    let bytes = match field {
        OrchardField::Proof => bundle.authorization().proof().as_ref().to_vec(),
        OrchardField::SpendAuth => <[u8; 64]>::from(bundle.actions().first().authorization()).to_vec(),
        OrchardField::BindingSignature => <[u8; 64]>::from(bundle.authorization().binding_signature()).to_vec(),
    };
    mutate_transaction_field(raw, transaction_index, &bytes, parent_history_root)
}

fn reuse_sapling_proof_at_known_anchor(
    raw: &[u8],
    transaction_index: usize,
    proof_source: &Transaction,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block
        .transactions
        .get(transaction_index)
        .ok_or("reanchored Sapling control transaction is absent")?;
    let target_spend = transaction
        .sapling_bundle()
        .and_then(|bundle| bundle.shielded_spends().first())
        .ok_or("reanchored Sapling control has no spend")?;
    let source_spend = proof_source
        .sapling_bundle()
        .and_then(|bundle| bundle.shielded_spends().first())
        .ok_or("Sapling proof source has no spend")?;
    let target_proof = target_spend.zkproof().to_vec();
    let source_proof = source_spend.zkproof().to_vec();
    ensure(
        transaction.hash() == proof_source.hash()
            && target_spend.anchor().to_bytes() != source_spend.anchor().to_bytes()
            && target_proof.len() == source_proof.len()
            && target_proof != source_proof,
        "Sapling proof-binding control does not retain two distinct same-TXID anchors",
    )?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "reanchored Sapling transaction")?;
    let proof_offset = transaction_offset
        + unique_offset(
            &transaction_bytes,
            &target_proof,
            "reanchored Sapling spend proof",
        )?;
    let mut altered = raw.to_vec();
    altered[proof_offset..proof_offset + source_proof.len()].copy_from_slice(&source_proof);
    let mut altered_block = parse_block(&altered)?;
    recommit_and_mine(&mut altered_block, parent_history_root)?;
    serialize_block(&altered_block)
}


fn mutate_bundle_flags(
    raw: &[u8],
    transaction_index: usize,
    pool: BundlePool,
    mask: u8,
) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block
        .transactions
        .get(transaction_index)
        .ok_or("bundle-flags control transaction is absent")?;
    let (flags, actions, bundle_version) = match pool {
        BundlePool::Orchard => {
            let bundle = transaction
                .orchard_bundle()
                .ok_or("Orchard flags control has no bundle")?;
            (bundle.flags(), bundle.actions(), orchard::bundle::BundleVersion::orchard_v3())
        }
        BundlePool::Ironwood => {
            let bundle = transaction
                .ironwood_bundle()
                .ok_or("Ironwood flags control has no bundle")?;
            (bundle.flags(), bundle.actions(), orchard::bundle::BundleVersion::ironwood_v3())
        }
    };
    let flag = flags
        .to_byte(bundle_version)
        .ok_or("selected bundle flags cannot be encoded")?;
    let mut encoded = compact_size(actions.len())?;
    for action in actions {
        write_action_without_auth(&mut encoded, action).map_err(display)?;
    }
    encoded.push(flag);
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let flags_offset = transaction_offset
        + unique_offset(&transaction_bytes, &encoded, "selected bundle actions and flags")?
        + encoded.len()
        - 1;
    let mut altered = raw.to_vec();
    altered[flags_offset] ^= mask;
    Ok(altered)
}

fn change_orchard_proof_length(
    raw: &[u8],
    transaction_index: usize,
    delta: i8,
) -> Result<Vec<u8>> {
    change_pool_proof_length(raw, transaction_index, BundlePool::Orchard, delta)
}

fn change_ironwood_proof_length(
    raw: &[u8],
    transaction_index: usize,
    delta: i8,
) -> Result<Vec<u8>> {
    change_pool_proof_length(raw, transaction_index, BundlePool::Ironwood, delta)
}

fn change_pool_proof_length(
    raw: &[u8],
    transaction_index: usize,
    pool: BundlePool,
    delta: i8,
) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block
        .transactions
        .get(transaction_index)
        .ok_or("proof-length control transaction is absent")?;
    let proof = match pool {
        BundlePool::Orchard => transaction.orchard_bundle(),
        BundlePool::Ironwood => transaction.ironwood_bundle(),
    }
    .map(|bundle| bundle.authorization().proof().as_ref())
    .ok_or("proof-length control has no selected bundle")?;
    let new_length = match delta {
        -1 => proof.len().checked_sub(1).ok_or("proof cannot be shortened")?,
        1 => proof.len().checked_add(1).ok_or("proof length overflow")?,
        _ => return Err("proof-length controls must differ by exactly one byte".into()),
    };
    let prefix = compact_size(proof.len())?;
    let replacement = compact_size(new_length)?;
    ensure(
        prefix.len() == replacement.len(),
        "proof-length control unexpectedly changes CompactSize width",
    )?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let mut encoded = prefix.clone();
    encoded.extend_from_slice(proof);
    let vector_offset = transaction_offset
        + unique_offset(&transaction_bytes, &encoded, "selected proof vector")?;
    let proof_offset = vector_offset + prefix.len();
    let mut altered = raw.to_vec();
    altered[vector_offset..proof_offset].copy_from_slice(&replacement);
    match delta {
        -1 => {
            altered.remove(proof_offset + proof.len() - 1);
        }
        1 => altered.insert(proof_offset + proof.len(), 0),
        _ => unreachable!(),
    }
    Ok(altered)
}

pub(super) fn replace_v6_branch_id(
    raw: &[u8],
    transaction_index: usize,
    branch: BranchId,
) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block
        .transactions
        .get(transaction_index)
        .ok_or("V6 branch control transaction is absent")?;
    ensure(transaction.version() == 6, "branch-id control requires V6 transaction")?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_offset(raw, &transaction_bytes, "canonical transaction")?;
    let branch_offset = transaction_offset + 8;
    let mut altered = raw.to_vec();
    let expected = u32::from(transaction.consensus_branch_id()).to_le_bytes();
    ensure(
        altered.get(branch_offset..branch_offset + 4) == Some(expected.as_slice()),
        "V6 transaction does not encode its branch ID at the canonical offset",
    )?;
    altered[branch_offset..branch_offset + 4].copy_from_slice(&u32::from(branch).to_le_bytes());
    Ok(altered)
}

pub(super) fn replace_v6_branch_id_and_recommit(
    raw: &[u8],
    transaction_index: usize,
    branch: BranchId,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Vec<u8>> {
    let altered = replace_v6_branch_id(raw, transaction_index, branch)?;
    let mut block = parse_block(&altered)?;
    recommit_and_mine(&mut block, parent_history_root)?;
    serialize_block(&block)
}

fn replace_v6_version_group(raw: &[u8], transaction_index: usize) -> Result<Vec<u8>> {
    let block = parse_block(raw)?;
    let transaction = block.transactions.get(transaction_index)
        .ok_or("V6 group control transaction is absent")?;
    let bytes = serialize_transaction(transaction)?;
    ensure(transaction.version() == 6 && bytes.get(4..8) == Some(&0xd884_b698u32.to_le_bytes()),
        "V6 witness lacks the canonical group ID")?;
    let offset = unique_offset(raw, &bytes, "canonical transaction")? + 4;
    let mut altered = raw.to_vec();
    altered[offset] ^= 1;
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

fn orchard_key(seed: [u8; 32], label: &str) -> Result<orchard::keys::SpendingKey> {
    Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes(seed))
        .ok_or_else(|| format!("invalid deterministic {label} spending key"))
}
