//! A genuine two-output Ironwood coinbase on the retained activation parent.

use super::*;

pub(super) async fn generate(
    engine: &mut Engine,
    corpus: &Path,
    index: &[PrefixEntry],
    output: &Path,
    overlay: &mut Vec<PrefixEntry>,
    activation: u32,
) -> Result<()> {
    let parent = parse_block(&checked_raw(corpus, &index[(activation - 1) as usize])?)?;
    let template = context_template(engine, parent.header.time, activation).await?;
    let network = engine.network();
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools).map_err(display)?;
    let miner_reward = miner_coordinate(network, height, subsidy)?;
    let value = split_value(miner_reward, 2, 0)?;
    ensure(value != Zatoshis::ZERO, "multi-action coinbase requires a nonzero reward")?;
    let key = transparent_key(network)?;
    let recipients = [0x81, 0x82].map(|seed| {
        orchard_key([seed; 32], "multi-action Ironwood coinbase")
            .map(|key| orchard::keys::FullViewingKey::from(&key).address_at(0u32, orchard::keys::Scope::External))
    });
    let [first, second] = recipients;
    let recipients = [first?, second?];
    let memos = [[0x31; 512], [0x72; 512]];
    let values = [Zatoshis::ZERO, value];
    let mut builder = Builder::new(network, BlockHeight::from_u32(height.0), BuildConfig::Coinbase { miner_data: None });
    builder.add_transparent_output(&key.address, subtract_value(miner_reward, value)?).map_err(display)?;
    let funding = funding_stream_values(height, network, subsidy).map_err(display)?;
    for receiver in [FundingStreamReceiver::Ecc, FundingStreamReceiver::ZcashFoundation, FundingStreamReceiver::MajorGrants] {
        let Some(amount) = funding.get(&receiver) else { continue };
        let address = funding_stream_address(height, network, receiver)
            .ok_or("configured direct funding stream has no recipient")?;
        builder.add_transparent_output(&TransparentAddress::try_from(*address).map_err(display)?, Zatoshis::try_from(*amount).map_err(display)?).map_err(display)?;
    }
    for (address, amount) in lockbox_outputs(network, height)? {
        builder.add_transparent_output(&address, amount).map_err(display)?;
    }
    for i in 0..2 {
        builder.add_ironwood_output::<Infallible>(
            Some(orchard::keys::OutgoingViewingKey::from([0; 32])),
            recipients[i], values[i], MemoBytes::from_bytes(&memos[i]).map_err(display)?,
        ).map_err(display)?;
    }
    let _ = cached_orchard_proving_key(orchard::circuit::OrchardCircuitVersion::PostNu6_3);
    let built = builder.build(
        &TransparentSigningSet::new(), &[], &[], StdRng::from_seed([0x83; 32]),
        zebra_consensus::sapling_prover(), zebra_consensus::sapling_prover(),
        &FeeRule::non_standard(Zatoshis::ZERO),
    ).map_err(display)?;
    let coinbase = parsed_transaction(built.transaction())?;
    let expected = if activation == ACTIVATION { BranchId::Nu6_3 } else { BranchId::Nu7 };
    ensure(coinbase.version() == 6 && coinbase.consensus_branch_id() == expected
        && coinbase.orchard_bundle().is_none()
        && coinbase.ironwood_flags().is_some_and(|flags| !flags.spends_enabled() && flags.outputs_enabled() && flags.cross_address_enabled()),
        "multi-action coinbase is not the expected V6 Ironwood coinbase")?;
    assert_bundle_shape(&coinbase, BundlePool::Ironwood, 2)?;
    // The full Zebra submission below also checks the branch-specific authorization.
    let bundle = coinbase.ironwood_bundle().ok_or("missing Ironwood bundle")?;
    let ovk = orchard::keys::OutgoingViewingKey::from([0; 32]);
    let mut seen = [false; 2];
    for (index, action) in bundle.actions().iter().enumerate() {
        let (note, recipient, memo) = try_output_recovery_with_ovk(
            &orchard::note_encryption::IronwoodDomain::for_action(action),
            &ovk, action, action.cv_net(), &action.encrypted_note().out_ciphertext,
        ).ok_or("production Ironwood recovery failed")?;
        let position = recipients.iter().position(|expected| *expected == recipient)
            .ok_or("recovered unexpected recipient")?;
        ensure(!seen[position] && note.version() == orchard::NoteVersion::V3
            && note.value().inner() == u64::from(values[position]) && memo == memos[position],
            "production recovery differs from the constructed recipient, value, version or memo")?;
        seen[position] = true;
        println!("Ironwood action {index}: recipient={} value={} version=3 memo={}",
            hex::encode(recipient.to_raw_address_bytes()), note.value().inner(), hex::encode(memo));
    }
    ensure(seen == [true, true], "production recovery omitted an intended output")?;
    let block = candidate(&template, vec![coinbase])?;
    append_accepted(engine, output, overlay, serialize_block(&block)?, activation).await?;
    println!("Zebra Engine accepted multi-action Ironwood context height {activation}, hash {}", engine::display_hash(block.hash()));
    Ok(())
}
