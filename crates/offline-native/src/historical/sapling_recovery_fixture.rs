//! Genuine sibling coinbases on the retained NU7 corpus, for Sapling recovery.
use super::*;

const PARENT: u32 = 424;
const INDEX_SHA256: &str = "f4acad296ec1812158b6421c61854ced08553f3568d0b8ccef3e7d9ecc8cac2b";

pub(super) async fn generate(profile_path: PathBuf, corpus: PathBuf, output: PathBuf) -> Result<()> {
    let profile = LoadedProfile::load(&profile_path).map_err(display)?;
    let index_path = corpus.join("prefix.index.jsonl");
    let manifest = read_json(&corpus.join("manifest.json"))?;
    ensure(profile.document.profile_id == NU7_PROFILE_ID
        && manifest["profileId"].as_str() == Some(NU7_PROFILE_ID)
        && manifest["profileSha256"].as_str() == Some(profile.sha256.as_str())
        && manifest["sourcePin"].as_str() == Some(ZEBRA_PIN)
        && manifest["indexSha256"].as_str() == Some(INDEX_SHA256)
        && sha256_file(&index_path)? == INDEX_SHA256,
        "Sapling fixture requires the pinned configured NU7 corpus")?;
    let index = engine::load_prefix(&index_path, PARENT)?;
    let canopy_parent = profile.document.consensus.activations.canopy
        .and_then(|height| height.checked_sub(1)).ok_or("missing Canopy parent")?;
    fs::create_dir(&output).map_err(display)?;
    let state_dir = output.join("state");
    let evidence_dir = output.join("evidence");
    let mut engine = Engine::initialize(&EngineArguments {
        profile: profile_path, prefix_index: index_path, corpus_root: corpus.clone(),
        lookahead_root: corpus.clone(), state_dir: state_dir.clone(),
        evidence_dir: evidence_dir.clone(), parent_height: canopy_parent,
    }).await.map_err(|error| format!("initializing fixture state: {error:?}"))?;
    for entry in &index[(canopy_parent as usize + 1)..] {
        commit(&mut engine, &checked_raw(&corpus, entry)?, entry.height, &entry.block_hash).await?;
    }
    let parent = parse_block(&checked_raw(&corpus, &index[PARENT as usize])?)?;
    let mut template = engine.candidate_template().await?;
    require_template_height(&template, PARENT + 1)?;
    template.time = parent.header.time + chrono::Duration::seconds(75);
    let parent_hash = hex::encode(template.parent_hash.bytes_in_display_order());
    let positive_tx = coinbase(engine.network(), &template, [0; 32])?;
    let negative_tx = coinbase(engine.network(), &template, [0x93; 32])?;
    let zero = sapling_crypto::keys::OutgoingViewingKey([0; 32]);
    let wrong = sapling_crypto::keys::OutgoingViewingKey([0x93; 32]);
    let recover = |tx: &Transaction, key: &sapling_crypto::keys::OutgoingViewingKey| {
        tx.sapling_outputs().map(|o| sapling_crypto::note_encryption::try_sapling_output_recovery(
            key, o, sapling_crypto::note_encryption::Zip212Enforcement::On))
            .collect::<Vec<_>>()
    };
    let recovered = recover(&positive_tx, &zero);
    ensure(recovered.len() == 3 && recovered.iter().all(Option::is_some), "positive outputs do not all recover")?;
    let values: Vec<_> = recovered.iter().map(|item| item.as_ref().unwrap().0.value().inner()).collect();
    ensure(values.contains(&0) && values.iter().filter(|&&value| value > 0).count() == 2,
        "positive outputs lack zero and distinct nonzero values")?;
    ensure(recover(&negative_tx, &zero).iter().all(Option::is_none)
        && recover(&negative_tx, &wrong).iter().all(Option::is_some), "wrong-OVK control did not isolate recovery")?;
    let negative = candidate(&template, vec![negative_tx])?;
    let negative_raw = serialize_block(&negative)?;
    let rejection = rejected_control(&mut engine, "sapling-wrong-ovk", &template, negative_raw.clone(), "sapling recovery", None).await?;
    let positive = candidate(&template, vec![positive_tx])?;
    let positive_raw = serialize_block(&positive)?;
    let positive_hash = commit(&mut engine, &positive_raw, PARENT + 1, "").await?;
    fs::write(output.join("h425-sapling-zero-ovk.raw"), &positive_raw).map_err(display)?;
    fs::write(output.join("h425-sapling-wrong-ovk.raw"), &negative_raw).map_err(display)?;
    let observations: Vec<_> = recovered.iter().enumerate().map(|(index, item)| {
        let (note, recipient, memo) = item.as_ref().unwrap();
        json!({"outputIndex": index, "value": note.value().inner(),
            "recipient": hex::encode(recipient.to_bytes()), "memo": hex::encode(memo)})
    }).collect();
    write_json(&output.join("fixture.json"), &json!({
        "profileId": NU7_PROFILE_ID, "profileSha256": profile.sha256,
        "parentHeight": PARENT, "parentHash": parent_hash, "height": PARENT + 1,
        "positive": {"file": "h425-sapling-zero-ovk.raw", "hash": positive_hash,
            "rawSha256": hex::encode(Sha256::digest(&positive_raw)), "recoveredOutputs": observations},
        "wrongOvk": {"file": "h425-sapling-wrong-ovk.raw",
            "rawSha256": hex::encode(Sha256::digest(&negative_raw)), "rejection": rejection.source_detail}
    }))?;
    drop(engine);
    fs::remove_dir_all(state_dir).map_err(display)?;
    fs::remove_dir_all(evidence_dir).map_err(display)?;
    Ok(())
}

fn coinbase(network: &Network, template: &CandidateTemplate, ovk: [u8; 32]) -> Result<Arc<Transaction>> {
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools).map_err(display)?;
    let reward = miner_coordinate(network, height, subsidy)?;
    let first = Zatoshis::from_u64(100_000).map_err(display)?;
    let second = Zatoshis::from_u64(200_000).map_err(display)?;
    let transparent = subtract_value(subtract_value(reward, first)?, second)?;
    let mut builder = Builder::new(network, BlockHeight::from_u32(height.0), BuildConfig::Coinbase { miner_data: None });
    builder.add_transparent_output(&transparent_key(network)?.address, transparent).map_err(display)?;
    let funding = funding_stream_values(height, network, subsidy).map_err(display)?;
    for receiver in [FundingStreamReceiver::Ecc, FundingStreamReceiver::ZcashFoundation, FundingStreamReceiver::MajorGrants] {
        if let Some(value) = funding.get(&receiver) {
            let address = funding_stream_address(height, network, receiver).ok_or("missing funding recipient")?;
            builder.add_transparent_output(&TransparentAddress::try_from(*address).map_err(display)?,
                Zatoshis::try_from(*value).map_err(display)?).map_err(display)?;
        }
    }
    for (address, value) in lockbox_outputs(network, height)? {
        builder.add_transparent_output(&address, value).map_err(display)?;
    }
    for (seed, value) in [(0x81, Zatoshis::ZERO), (0x82, first), (0x83, second)] {
        let key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[seed; 32]).ok_or("invalid Sapling key")?;
        builder.add_sapling_output::<Infallible>(Some(sapling_crypto::keys::OutgoingViewingKey(ovk)),
            key.default_address().1, value, MemoBytes::empty()).map_err(display)?;
    }
    let built = builder.build(&TransparentSigningSet::new(), &[], &[], StdRng::from_seed([0x84; 32]),
        zebra_consensus::sapling_prover(), zebra_consensus::sapling_prover(),
        &FeeRule::non_standard(Zatoshis::ZERO)).map_err(display)?;
    let tx = parsed_transaction(built.transaction())?;
    ensure(tx.version() == 6 && tx.consensus_branch_id() == BranchId::Nu6_3 && tx.is_coinbase(),
        "fixture coinbase is not V6/NU6.3")?;
    Ok(tx)
}
