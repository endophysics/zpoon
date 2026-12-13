//! Positive forks of retained corpora for shielded signing and recovery contexts.

use super::*;

#[path = "ironwood_context_fixture.rs"]
mod ironwood_context_fixture;

#[derive(Clone, Copy)]
pub(crate) enum ContextMode { Action, Sapling, Ironwood }

const PARENT: u32 = ACTIVATION + 1;
const FUNDING_HEIGHT: u32 = 296;
const NU63_INDEX_SHA256: &str =
    "a36723c2b93738aad13cc188eaafa899df49577c8b8008139506267adac4d0cf";

pub(crate) async fn generate(profile_path: PathBuf, corpus: PathBuf, output: PathBuf, mode: ContextMode) -> Result<()> {
    let profile = LoadedProfile::load(&profile_path).map_err(display)?;
    let (expected_profile, expected_index, activation) =
        if matches!(mode, ContextMode::Ironwood) && profile.document.profile_id == NU7_PROFILE_ID {
            (NU7_PROFILE_ID, "f4acad296ec1812158b6421c61854ced08553f3568d0b8ccef3e7d9ecc8cac2b", CUTOFF)
        } else {
            (NU63_PROFILE_ID, NU63_INDEX_SHA256, ACTIVATION)
        };
    let fork = match mode {
        ContextMode::Action => PARENT,
        ContextMode::Sapling => ACTIVATION + 8,
        ContextMode::Ironwood => activation - 1,
    };
    let extent = if matches!(mode, ContextMode::Action) { 2 } else { 1 };
    ensure(
        !profile.document.consensus.activations.unsupported_nu8_at(fork + extent),
        "shielded context fixture reaches unsupported nu8",
    )?;
    let index_path = corpus.join("prefix.index.jsonl");
    let manifest = read_json(&corpus.join("manifest.json"))?;
    ensure(
        profile.document.profile_id == expected_profile
            && manifest["profileId"].as_str() == Some(expected_profile)
            && manifest["profileSha256"].as_str() == Some(profile.sha256.as_str())
            && manifest["sourcePin"].as_str() == Some(ZEBRA_PIN)
            && manifest["indexSha256"].as_str() == Some(expected_index)
            && sha256_file(&index_path)? == expected_index,
        "shielded contexts require the pinned configured originals",
    )?;
    let index = engine::load_prefix(&index_path, fork)?;
    let canopy_parent = profile.document.consensus.activations.canopy
        .and_then(|height| height.checked_sub(1))
        .ok_or("the configured profile has no Canopy parent")?;

    fs::create_dir(&output).map_err(display)?;
    fs::create_dir(output.join("blocks")).map_err(display)?;
    let state_dir = output.join("state");
    let evidence_dir = output.join("evidence");
    let mut engine = Engine::initialize(&EngineArguments {
        profile: profile_path,
        prefix_index: index_path,
        corpus_root: corpus.clone(),
        lookahead_root: corpus.clone(),
        state_dir: state_dir.clone(),
        evidence_dir: evidence_dir.clone(),
        parent_height: canopy_parent,
    })
    .await
    .map_err(|error| format!("initializing Zebra shielded context state: {error:?}"))?;
    for entry in &index[(canopy_parent as usize + 1)..] {
        commit(&mut engine, &checked_raw(&corpus, entry)?, entry.height, &entry.block_hash).await?;
    }

    let mut overlay = Vec::new();
    match mode {
        ContextMode::Sapling => sapling_context(&mut engine, &corpus, &index, &output, &mut overlay).await?,
        ContextMode::Action => action_context(&mut engine, &corpus, &index, &output, &mut overlay).await?,
        ContextMode::Ironwood => ironwood_context_fixture::generate(&mut engine, &corpus, &index, &output, &mut overlay, activation).await?,
    }
    drop(engine);
    fs::remove_dir_all(state_dir).map_err(display)?;
    fs::remove_dir_all(evidence_dir).map_err(display)?;
    write_json(&output.join("context.json"), &json!({
        "schemaVersion": 1,
        "parentHeight": fork,
        "blocks": overlay.iter().map(|block| json!({
            "height": block.height, "file": block.path, "rawSha256": block.raw_sha256,
        })).collect::<Vec<_>>(),
    }))
}

async fn action_context(
    engine: &mut Engine, corpus: &Path, index: &[PrefixEntry], output: &Path, overlay: &mut Vec<PrefixEntry>,
) -> Result<()> {
    // Fork before the frozen H422 can spend the retained H413 Orchard note.
    let (orchard_commitments, _, retained_orchard) = recover_retained_orchard_notes(corpus, index)?;
    let funding = parse_block(&checked_raw(corpus, &index[FUNDING_HEIGHT as usize])?)?;
    let activation = parse_block(&checked_raw(corpus, &index[ACTIVATION as usize])?)?;
    let parent = parse_block(&checked_raw(corpus, &index[PARENT as usize])?)?;
    let ironwood_commitments = [&activation, &parent]
        .into_iter()
        .flat_map(|block| block.transactions.iter().flat_map(|tx| tx.ironwood_actions()))
        .map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx()))
        .collect::<Vec<_>>();
    let main_key = transparent_key(engine.network())?;
    let in_block_key = transparent_key_from_seed(engine.network(), [0x73; 32])?;
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;

    let template = context_template(engine, parent.header.time, PARENT + 1).await?;
    let funding = previous_output(&funding, 0, 0)?;
    let split = split_transparent(engine.network(), &template, &funding, &main_key, &in_block_key, 81_000, fee)?;
    let in_block = spendable_output(split.clone(), 0)?;
    let next_funding = spendable_output(split.clone(), 1)?;
    let parent_output = previous_output(&parent, 1, 0)?;
    let inputs = context_inputs(&in_block, &in_block_key, &parent_output, &main_key)?;
    let (v5, orchard_change, _) = v5_orchard_post_nu63(
        engine.network(),
        &template,
        &retained_orchard.owned,
        retained_orchard.owned.value,
        subtract_value(transparent_input_total(&inputs)?, fee)?,
        &main_key.address,
        0x71,
        &orchard_commitments,
        &inputs,
        fee,
    )?;
    assert_bundle_shape(&v5, BundlePool::Orchard, 2)?;
    ensure(
        v5.version() == 5 && v5.consensus_branch_id() == BranchId::Nu6_3
            && v5.orchard_bundle().is_some_and(|bundle| {
                !bundle.flags().cross_address_enabled() && i64::from(*bundle.value_balance()) == 0
            }),
        "contextual V5 requires a restricted, present-zero Orchard bundle",
    )?;
    let next_parent_output = spendable_output(v5.clone(), 0)?;
    append_context_block(engine, output, overlay, &template, &main_key, split, v5).await?;

    let template = context_template(engine, template.time, PARENT + 2).await?;
    let split = split_transparent(engine.network(), &template, &next_funding, &main_key, &in_block_key, 125_000, fee)?;
    let in_block = spendable_output(split.clone(), 0)?;
    let inputs = context_inputs(&in_block, &in_block_key, &next_parent_output, &main_key)?;
    let (v6, _) = v6_orchard_to_ironwood_with_context(
        engine.network(),
        &template,
        &orchard_change,
        &ironwood_commitments,
        0x72,
        Some((&inputs, &main_key.address)),
    )?;
    assert_bundle_shape(&v6, BundlePool::Orchard, 2)?;
    assert_bundle_shape(&v6, BundlePool::Ironwood, 1)?;
    ensure(
        v6.orchard_bundle().is_some_and(|bundle| i64::from(*bundle.value_balance()) > 0)
            && v6.ironwood_bundle().is_some_and(|bundle| i64::from(*bundle.value_balance()) < 0),
        "contextual V6 requires opposite Orchard and Ironwood balances",
    )?;
    append_context_block(engine, output, overlay, &template, &main_key, split, v6).await
}

/// Recover the actual H425 note, but spend it in V5 on a sibling of H429.
/// The first prevout is created in this block; the second belongs to H428.
async fn sapling_context(
    engine: &mut Engine, corpus: &Path, index: &[PrefixEntry], output: &Path, overlay: &mut Vec<PrefixEntry>,
) -> Result<()> {
    let note = recover_h425_sapling_note(corpus, index)?;
    let parent = parse_block(&checked_raw(corpus, &index[(ACTIVATION + 8) as usize])?)?;
    let funding = parse_block(&checked_raw(corpus, &index[FUNDING_HEIGHT as usize])?)?;
    let template = context_template(engine, parent.header.time, ACTIVATION + 9).await?;
    let main = transparent_key(engine.network())?;
    let recipient = transparent_key_from_seed(engine.network(), [0x76; 32])?;
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let split = split_transparent(engine.network(), &template, &previous_output(&funding, 0, 0)?,
        &main, &recipient, 94_000, fee)?;
    let local = spendable_output(split.clone(), 0)?;
    let earlier = previous_output(&parent, 1, 0)?;
    let inputs = context_inputs(&local, &recipient, &earlier, &main)?;
    let mut builder = Builder::new(engine.network(), BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(note.anchor), orchard_anchor: None, ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED, ironwood_padding: BundlePadding::UNPADDED,
        });
    let signing = add_p2pkh_inputs(&mut builder, &inputs)?;
    builder.add_sapling_spend::<Infallible>(note.key.to_diversifiable_full_viewing_key().fvk().clone(),
        note.note, note.path).map_err(display)?;
    let total = (transparent_input_total(&inputs)? + note.value).ok_or("Sapling funding overflow")?;
    builder.add_transparent_output(&main.address, subtract_value(total, fee)?).map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V5).map_err(display)?;
    let built = builder.build(&signing, &[note.key], &[], StdRng::from_seed([0x77; 32]),
        zebra_consensus::sapling_prover(), zebra_consensus::sapling_prover(), &FeeRule::non_standard(fee))
        .map_err(display)?;
    let tx = parsed_transaction(built.transaction())?;
    ensure(tx.version() == 5 && tx.consensus_branch_id() == BranchId::Nu6_3 &&
        tx.sapling_bundle().is_some_and(|b| b.shielded_spends().len() == 1 && b.shielded_outputs().len() == 2),
        "expected the H429 V5/NU6.3 Spend and two padded Outputs")?;
    append_context_block(engine, output, overlay, &template, &main, split, tx).await
}

async fn context_template(
    engine: &Engine,
    parent_time: chrono::DateTime<chrono::Utc>,
    height: u32,
) -> Result<CandidateTemplate> {
    let mut template = engine.candidate_template().await?;
    require_template_height(&template, height)?;
    // These configured forks precede the testnet minimum-difficulty rule.
    // Zebra's target depends only on the parent history here. Fix the timestamp
    // relative to the retained fork rather than using the generator's wall clock.
    template.time = parent_time + chrono::Duration::seconds(75);
    Ok(template)
}

fn previous_output(block: &Block, tx_index: usize, output_index: u32) -> Result<SpendableTransparent> {
    let tx = block.transactions.get(tx_index).ok_or("missing retained funding transaction")?;
    spendable_output(tx.clone(), output_index)
}

fn spendable_output(transaction: Arc<Transaction>, output_index: u32) -> Result<SpendableTransparent> {
    let output = transaction.transparent_bundle()
        .and_then(|bundle| bundle.vout.get(output_index as usize)).cloned()
        .ok_or("missing contextual transparent output")?;
    Ok(SpendableTransparent { transaction, value: output.value(), output, output_index })
}

fn context_inputs<'a>(
    in_block: &'a SpendableTransparent,
    in_block_key: &'a TransparentKey,
    parent: &'a SpendableTransparent,
    parent_key: &'a TransparentKey,
) -> Result<[SignedPrevout<'a>; 2]> {
    ensure(
        in_block.value != parent.value && in_block.output.script_pubkey() != parent.output.script_pubkey(),
        "shielded contexts require distinguishable previous amounts and scripts",
    )?;
    Ok([(in_block, in_block_key), (parent, parent_key)])
}

/// Produce an earlier ordinary output under a different P2PKH key while keeping the rest spendable.
fn split_transparent(
    network: &Network,
    template: &CandidateTemplate,
    previous: &SpendableTransparent,
    previous_key: &TransparentKey,
    recipient: &TransparentKey,
    in_block_value: u64,
    fee: Zatoshis,
) -> Result<Arc<Transaction>> {
    let mut builder = Builder::new(
        network,
        BlockHeight::from_u32(template.candidate_height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    let signing = add_p2pkh_inputs(&mut builder, &[(previous, previous_key)])?;
    let in_block_value = Zatoshis::from_u64(in_block_value).map_err(display)?;
    let change = subtract_value(subtract_value(previous.value, in_block_value)?, fee)?;
    builder.add_transparent_output(&recipient.address, in_block_value).map_err(display)?;
    builder.add_transparent_output(&previous_key.address, change).map_err(display)?;
    builder.propose_version::<Infallible>(TxVersion::V5).map_err(display)?;
    let built = builder.build(
        &signing,
        &[],
        &[],
        StdRng::from_seed([0x70; 32]),
        zebra_consensus::sapling_prover(),
        zebra_consensus::sapling_prover(),
        &FeeRule::non_standard(fee),
    ).map_err(display)?;
    parsed_transaction(built.transaction())
}

async fn append_context_block(
    engine: &mut Engine,
    output: &Path,
    index: &mut Vec<PrefixEntry>,
    template: &CandidateTemplate,
    key: &TransparentKey,
    earlier: Arc<Transaction>,
    shielded: Arc<Transaction>,
) -> Result<()> {
    let height = template.candidate_height.0;
    let coinbase = nu61_fixture::coinbase_with_miner_delta(
        transparent_coinbase(engine.network(), template, 0x74, &key.address)?.as_ref(),
        height,
        (2 * TRANSPARENT_SPEND_FEE) as i64,
    )?;
    let block = candidate(template, vec![coinbase, earlier, shielded])?;
    append_accepted(engine, output, index, serialize_block(&block)?, height).await?;
    println!("Zebra Engine accepted shielded context height {height}, hash {}", engine::display_hash(block.hash()));
    Ok(())
}
