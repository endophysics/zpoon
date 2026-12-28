//! Configured test fixtures only; neither a wallet nor a validator input API.
use super::*;

use ff::Field;
use sapling_crypto::{
    bundle::{Authorized as SaplingAuth, Bundle as SaplingBundle, GrothProofBytes, OutputDescription, SpendDescription},
    note_encryption::{sapling_note_encryption, try_sapling_note_decryption, PreparedIncomingViewingKey, SaplingDomain, Zip212Enforcement},
    prover::{OutputProver, SpendProver},
    value::{NoteValue, TrapdoorSum, ValueCommitTrapdoor, ValueCommitment},
    zip32::ExtendedSpendingKey,
    Anchor, Node,
};
use std::{ffi::OsString, process::Command};
use zcash_note_encryption::Domain;
use zcash_primitives::transaction::components::sprout::{Bundle as SproutBundle, JsDescription};
use zcash_protocol::value::ZatBalance;
use zebra_chain::{parameters::NetworkUpgrade, transaction::HashType};

const PARENT: u32 = 428;
const INDEX_SHA256: &str = "eae6b200fa65daa796c6a42e1547877b190cffb130de66de74213fb097a29135";
const CREATOR: [(u8, u64); 3] = [(0xa1, 50_000), (0xa2, 60_000), (0xa3, 70_000)];
const SECOND: [(u8, u64); 1] = [(0xa4, 80_000)];
 const USAGE: &str = "historical-nu5-fixture --v4-sapling-prefix PROFILE CORPUS NEW_PREFIX_DIR\n       historical-nu5-fixture --v4-sapling-extend PROFILE CORPUS NEW_OUTPUT_DIR PREFIX SPROUT_DIR SIGNER [SIGNER_ARGS...]\n       historical-nu5-fixture --v4-sapling-nu7 PROFILE CORPUS NEW_OUTPUT_DIR PREFIX";

type Tree = CommitmentTree<Node, 32>;
type Witness = IncrementalWitness<Node, 32>;

struct Owned {
    key: ExtendedSpendingKey,
    note: sapling_crypto::Note,
    witness: Witness,
    output: usize,
    height: u32,
}

impl Owned {
    fn origin(&self, block: &Block) -> Value {
        json!({
            "height": self.height, "blockHash": hex::encode(block.hash().bytes_in_display_order()),
            "transaction": 0, "format": 4, "output": self.output,
            "position": u64::from(self.witness.witnessed_position()),
            "cmu": hex::encode(self.note.cmu().to_bytes()),
            "nullifier": hex::encode(self.note.nf(self.key.to_diversifiable_full_viewing_key().fvk().vk.nk(),
                self.witness.witnessed_position().into()).0),
        })
    }
}

pub(super) async fn run(mode: OsString, args: Vec<OsString>) -> Result<()> {
    let ([profile, corpus, output], rest) = args.split_at_checked(3).and_then(|(first, rest)| {
        Some((<&[OsString; 3]>::try_from(first).ok()?, rest))
    }).ok_or(USAGE)?;
     let extend = mode == "--v4-sapling-extend";
     let transition = mode == "--v4-sapling-nu7";
     ensure(if extend { rest.len() >= 3 } else if transition { rest.len() == 1 } else { rest.is_empty() }, USAGE)?;
    let profile = PathBuf::from(profile);
    let corpus = Path::new(corpus);
    let output = Path::new(output);
    let loaded = LoadedProfile::load(&profile).map_err(display)?;
    let index_path = corpus.join("prefix.index.jsonl");
    ensure(loaded.document.profile_id == NU7_PROFILE_ID || loaded.document.profile_id == NU63_PROFILE_ID,
        "V4 fixtures require the configured historical profile")?;
    ensure(sha256_file(&index_path)? == INDEX_SHA256, "foreign retained V4 prefix index")?;
    let index = engine::load_prefix(&index_path, PARENT)?;
    let canopy_parent = loaded.document.consensus.activations.canopy
        .and_then(|height| height.checked_sub(1)).ok_or("missing Canopy parent")?;
    fs::create_dir(output).map_err(display)?;
    fs::create_dir(output.join("blocks")).map_err(display)?;
    let state_dir = output.join("state");
    let evidence_dir = output.join("evidence");
    let mut engine = Engine::initialize(&EngineArguments {
        profile, prefix_index: index_path, corpus_root: corpus.into(), lookahead_root: corpus.into(),
        state_dir: state_dir.clone(), evidence_dir: evidence_dir.clone(), parent_height: canopy_parent,
    }).await.map_err(|error| format!("initializing V4 fixture Zebra state: {error:?}"))?;
    let mut tree = Tree::empty();
    let mut sprout_tree = zebra_chain::sprout::tree::NoteCommitmentTree::default();
    let mut parent_time = None;
    for entry in &index {
        let raw = checked_raw(corpus, entry)?;
        let block = parse_block(&raw)?;
        for cmu in block.sapling_note_commitments() {
            tree.append(Node::from_cmu(&cmu)).map_err(|()| "Sapling fixture tree overflow")?;
        }
        for cm in block.sprout_note_commitments() {
            sprout_tree.append(cm).map_err(display)?;
        }
        if entry.height > canopy_parent {
            commit(&mut engine, &raw, entry.height, &entry.block_hash).await?;
        }
        parent_time = Some(block.header.time);
    }
    let mut overlay = Vec::new();
    let mut states = vec![engine.snapshot().await?.metadata().clone()];
    let mut origins = Vec::new();
    let mut owned = Vec::new();
    let mut controls = Vec::new();
    let mut links = Vec::new();
    let key = transparent_key(engine.network())?;
     for (height, recipients) in [(429, CREATOR.as_slice()), (430, SECOND.as_slice())] {
         if transition && height == 430 {
             break;
         }
         let template = next_template(&engine, &mut parent_time).await?;
         require_template_height(&template, height)?;
         let raw = if extend || transition {
            fs::read(Path::new(&rest[0]).join(format!("blocks/{height:010}.raw"))).map_err(display)?
        } else {
            let tx = coinbase(engine.network(), &template, &key.address, recipients)?;
            serialize_block(&candidate_with_workers(&template, vec![tx], 2)?)?
        };
        let block = parse_block(&raw)?;
        ensure(block.transactions.len() == 1 && block.transactions[0].version() == 4,
            "expected one V4 creator coinbase")?;
        let notes = recover_coinbase(&block, &mut tree, recipients, height)?;
        origins.extend(notes.iter().map(|note| note.origin(&block)));
        owned.extend(notes);
        parent_time = Some(block.header.time);
        append_accepted(&mut engine, output, &mut overlay, raw, height).await?;
        states.push(engine.snapshot().await?.metadata().clone());
    }
     if transition {
         let activation = loaded.document.consensus.activations.nu7.ok_or("no NU7 transition")?;
         for height in 430..=activation {
             let template = next_template(&engine, &mut parent_time).await?;
             require_template_height(&template, height)?;
             let tx = transparent_coinbase(engine.network(), &template, height as u8, &key.address)?;
             let raw = serialize_block(&candidate_with_workers(&template, vec![tx], 2)?)?;
             append_accepted(&mut engine, output, &mut overlay, raw, height).await?;
         }
         states.push(engine.snapshot().await?.metadata().clone());
     }
     if extend {
         let template = next_template(&engine, &mut parent_time).await?;
        require_template_height(&template, 431)?;
        let sprout = load_joinsplits(Path::new(&rest[1]), sprout_tree.root().into())?;
        let (mixed, negative, sighash) = mixed(engine.network(), &template, [&owned[1], &owned[3]], sprout, &rest[2..])?;
        let coinbase = transparent_coinbase(engine.network(), &template, 0xb1, &key.address)?;
        let rejected = serialize_block(&candidate_with_workers(&template, vec![coinbase.clone(), negative], 2)?)?;
        let refusal = rejected_control(&mut engine, "v4-sapling-zero-balance-binding", &template,
            rejected.clone(), "sapling binding signature", Some(6)).await?;
        fs::write(output.join("binding-invalid.raw"), &rejected).map_err(display)?;
        controls.push(json!({"id":"zero-balance-binding", "height":431, "path":"binding-invalid.raw",
            "rawSha256":hex::encode(Sha256::digest(&rejected)), "referenceOutcome":"rejected",
            "referenceReason":refusal.source_detail}));
        for i in [1, 3] {
            links.push(link(&origins[i], &owned[i], 431, 1, 4));
        }
        let raw = serialize_block(&candidate_with_workers(&template, vec![coinbase, mixed], 2)?)?;
        append_accepted(&mut engine, output, &mut overlay, raw, 431).await?;
        states.push(engine.snapshot().await?.metadata().clone());
        let template = next_template(&engine, &mut parent_time).await?;
        require_template_height(&template, 432)?;
        let v5 = modern_spend(engine.network(), &template, &owned[0], TxVersion::V5, 0xc1)?;
        let v6 = modern_spend(engine.network(), &template, &owned[2], TxVersion::V6, 0xc2)?;
        links.extend([link(&origins[0], &owned[0], 432, 1, 5), link(&origins[2], &owned[2], 432, 2, 6)]);
        let coinbase = transparent_coinbase(engine.network(), &template, 0xc3, &key.address)?;
        let coinbase = nu61_fixture::coinbase_with_miner_delta(&coinbase, 432, 2 * TRANSPARENT_SPEND_FEE as i64)?;
        let raw = serialize_block(&candidate_with_workers(&template, vec![coinbase, v5, v6], 2)?)?;
        append_accepted(&mut engine, output, &mut overlay, raw, 432).await?;
        states.push(engine.snapshot().await?.metadata().clone());
        fs::write(output.join("mixed-sighash.hex"), format!("{}\n", hex::encode(sighash))).map_err(display)?;
    }
    write_json(&output.join("fixture.json"), &json!({"schemaVersion":1, "scope":"configured-zebra-original-fixture",
        "profileId":loaded.document.profile_id, "profileSha256":loaded.sha256, "zebraRevision":ZEBRA_PIN,
        "parent":index.last(), "blocks":overlay, "observedStates":states, "origins":origins,
        "controlledLinks":links, "controls":controls}))?;
    drop(engine);
    fs::remove_dir_all(state_dir).map_err(display)?;
    fs::remove_dir_all(evidence_dir).map_err(display)
}

fn link(origin: &Value, owned: &Owned, height: u32, tx: u32, format: u32) -> Value {
    json!({"origin":origin, "consumer":{"height":height, "transaction":tx, "format":format,
        "anchorHeight":owned.height, "anchor":hex::encode(owned.witness.root().to_bytes())}})
}

fn fixture_key(seed: u8) -> Result<ExtendedSpendingKey> {
    ExtendedSpendingKey::master(&[seed; 32]).ok_or_else(|| "invalid fixed fixture key".into())
}

fn coinbase(network: &Network, template: &CandidateTemplate, address: &TransparentAddress,
    recipients: &[(u8, u64)]) -> Result<Arc<Transaction>> {
    let height = template.candidate_height;
    let subsidy = block_subsidy_with_parent_pools(height, network, template.parent_pools).map_err(display)?;
    let total = Zatoshis::from_u64(recipients.iter().map(|(_, v)| *v).sum()).map_err(display)?;
    let transparent = subtract_value(miner_coordinate(network, height, subsidy)?, total)?;
    let mut builder = Builder::new(network, BlockHeight::from_u32(height.0), BuildConfig::Coinbase { miner_data: None });
    builder.propose_version::<Infallible>(TxVersion::V4).map_err(display)?;
    builder.add_transparent_output(address, transparent).map_err(display)?;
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
    for (seed, value) in recipients {
        builder.add_sapling_output::<Infallible>(Some(sapling_crypto::keys::OutgoingViewingKey([0; 32])),
            fixture_key(*seed)?.default_address().1, Zatoshis::from_u64(*value).map_err(display)?, MemoBytes::empty()).map_err(display)?;
    }
    let prover = zebra_consensus::sapling_prover();
    let built = builder.build(&TransparentSigningSet::new(), &[], &[], StdRng::from_seed([height.0 as u8; 32]),
        prover, prover, &FeeRule::non_standard(Zatoshis::ZERO)).map_err(display)?;
    parsed_transaction(built.transaction())
}

fn recover_coinbase(block: &Block, tree: &mut Tree, recipients: &[(u8, u64)], height: u32) -> Result<Vec<Owned>> {
    let tx = &block.transactions[0];
    ensure(tx.is_coinbase() && tx.sapling_outputs().count() == recipients.len(), "unexpected V4 creator shape")?;
    let viewers = recipients.iter().map(|(seed, value)| {
        let key = fixture_key(*seed)?;
        let ivk = PreparedIncomingViewingKey::new(&key.to_diversifiable_full_viewing_key().fvk().vk.ivk());
        Ok((key, ivk, *value))
    }).collect::<Result<Vec<_>>>()?;
    let mut notes: Vec<Option<Owned>> = (0..recipients.len()).map(|_| None).collect();
    for (output, wire) in tx.sapling_outputs().enumerate() {
        let leaf = Node::from_cmu(wire.cmu());
        tree.append(leaf).map_err(|()| "V4 creator tree capacity")?;
        for owned in notes.iter_mut().flatten() {
            owned.witness.append(leaf).map_err(|()| "V4 creator witness capacity")?;
        }
        for (i, (key, ivk, value)) in viewers.iter().enumerate() {
            if let Some((note, _, _)) = try_sapling_note_decryption(ivk, wire, Zip212Enforcement::On) {
                ensure(notes[i].is_none() && note.value().inner() == *value, "ambiguous or wrong V4 creator opening")?;
                notes[i] = Some(Owned { key: key.clone(), note, output, height,
                    witness: Witness::from_tree(tree.clone()).ok_or("cannot create V4 witness")? });
            }
        }
    }
    notes.into_iter().map(|note| note.ok_or_else(|| "cannot recover expected V4 creator output".into())).collect()
}

fn load_joinsplits(directory: &Path, parent_anchor: [u8; 32]) -> Result<SproutBundle> {
    let wire = fs::read(directory.join("joinsplits.bin")).map_err(display)?;
     let [3, rest @ ..] = wire.as_slice() else { return Err("expected mixed fixture with three JoinSplits".into()); };
     ensure(rest.len() == 3 * 1698, "wrong mixed V4 JoinSplit vector size")?;
     let mut joinsplits = Vec::with_capacity(3);
     for (i, description) in rest.chunks_exact(1698).enumerate() {
         ensure(description[..16] == [0; 16] && (i > 1 || description[16..48] == parent_anchor),
             "mixed JoinSplit has a nonzero vpub or foreign base anchor")?;
         joinsplits.push(JsDescription::read(description, true).map_err(display)?);
     }
    let key = fs::read(directory.join("joinsplit-pubkey.bin")).map_err(display)?;
    let joinsplit_pubkey = key.try_into().map_err(|_| "wrong JoinSplit fixture key size")?;
    Ok(SproutBundle { joinsplits, joinsplit_pubkey, joinsplit_sig: [0; 64] })
}

fn mixed(network: &Network, template: &CandidateTemplate, owned: [&Owned; 2], mut sprout: SproutBundle,
    signer: &[OsString]) -> Result<(Arc<Transaction>, Arc<Transaction>, [u8; 32])> {
    let upgrade = NetworkUpgrade::current(network, template.candidate_height);
    ensure(upgrade == NetworkUpgrade::Nu6_3 && owned[0].witness.root() != owned[1].witness.root(),
        "mixed fixture needs NU6.3 and distinct retained anchors")?;
    let prover = zebra_consensus::sapling_prover();
    let mut rng = StdRng::from_seed([0xb0; 32]);
    let mut bsk = TrapdoorSum::zero();
    // The ordinary SDK builder takes one shared anchor. Build each Spend via the
    // same pinned SDK circuit/prover, retaining its actual path and anchor instead.
    let mut spends = Vec::with_capacity(2);
    let mut outputs = Vec::with_capacity(2);
    for (i, note) in owned.iter().enumerate() {
        let path = note.witness.path().ok_or("missing mixed Sapling path")?;
         let anchor = note.witness.root().into();
        let view = note.key.to_diversifiable_full_viewing_key();
        let alpha = jubjub::Scalar::random(&mut rng);
        let rcv = ValueCommitTrapdoor::random(&mut rng);
        bsk += &rcv;
        let cv = ValueCommitment::derive(note.note.value(), rcv.clone());
        let rk = view.fvk().vk.ak().randomize(&alpha);
        let sk = note.key.expsk().ask().randomize(&alpha);
        let nf = note.note.nf(view.fvk().vk.nk(), path.position().into());
        let circuit = <zcash_proofs::prover::LocalTxProver as SpendProver>::prepare_circuit(
            note.key.expsk().proof_generation_key(), *note.note.recipient().diversifier(), *note.note.rseed(),
            note.note.value(), alpha, rcv, anchor, path).ok_or("cannot prepare mixed Sapling Spend")?;
        let proof = <zcash_proofs::prover::LocalTxProver as SpendProver>::encode_proof(
            SpendProver::create_proof(prover, circuit, &mut rng));
        spends.push((cv, anchor, nf, rk, proof, sk));

        let recipient = fixture_key(0xb2 + i as u8)?.default_address().1;
         let change = recipient.create_note(NoteValue::from_raw(note.note.value().inner()),
             sapling_crypto::Rseed::AfterZip212(rand::RngExt::random(&mut rng)));
        let cmu = change.cmu();
        let rcv = ValueCommitTrapdoor::random(&mut rng);
        bsk -= &rcv;
        let cv = ValueCommitment::derive(change.value(), rcv.clone());
        let encryptor = sapling_note_encryption(None, change.clone(), *MemoBytes::empty().as_array(), &mut rng);
        let circuit = <zcash_proofs::prover::LocalTxProver as OutputProver>::prepare_circuit(
            encryptor.esk(), recipient, change.rcm(), change.value(), rcv);
        let proof: GrothProofBytes = <zcash_proofs::prover::LocalTxProver as OutputProver>::encode_proof(
            OutputProver::create_proof(prover, circuit, &mut rng));
        outputs.push(OutputDescription::from_parts(cv.clone(), cmu, SaplingDomain::epk_bytes(encryptor.epk()),
            encryptor.encrypt_note_plaintext().0, encryptor.encrypt_outgoing_plaintext(&cv, &cmu, &mut rng), proof));
    }
    let bsk = bsk.into_bsk();
    let mut transaction = |msg: [u8; 32], binding_msg: [u8; 32], sprout: SproutBundle| {
        let rows = spends.iter().map(|(cv, anchor, nf, rk, proof, sk)| {
            SpendDescription::from_parts(cv.clone(), *anchor, *nf, *rk, *proof, sk.sign(&mut rng, &msg))
        }).collect();
        let bundle = SaplingBundle::from_parts(rows, outputs.clone(), ZatBalance::zero(),
            SaplingAuth { binding_sig: bsk.sign(&mut rng, &binding_msg) });
        let data = TransactionData::<Authorized>::from_parts(TxVersion::V4, BranchId::Nu6_3,
            0, BlockHeight::from_u32(440), None, Some(sprout), bundle, None);
        parsed_transaction(&data.freeze().map_err(display)?)
    };
    // ZIP 243 excludes authorization signatures. This in-memory serialization is
    // used only for sighash; it is never submitted to an evaluator or written out.
    let draft = transaction([0; 32], [0; 32], sprout.clone())?;
    let sighash = draft.sighash(upgrade, HashType::ALL, Arc::new(Vec::new()), None).map_err(display)?.0;
    let output = Command::new(&signer[0]).args(&signer[1..]).arg(hex::encode(sighash)).output().map_err(display)?;
    ensure(output.status.success(), "fixture JoinSplit signer failed")?;
    let signature = String::from_utf8(output.stdout).map_err(display)?;
    let signature = hex::decode(signature.trim()).map_err(display)?;
    sprout.joinsplit_sig = signature.try_into().map_err(|_| "wrong detached JoinSplit signature length")?;
    let positive = transaction(sighash, sighash, sprout.clone())?;
    // Reuse the exact positive Spend auth signatures. Only the binding signature
    // changes; both blocks subsequently receive newly computed headers.
    let negative = transaction(sighash, [0; 32], sprout)?;
    let mut positive_bytes = serialize_transaction(&positive)?;
    let negative_bytes = serialize_transaction(&negative)?;
    let end = positive_bytes.len();
    positive_bytes[end-64..].copy_from_slice(&negative_bytes[negative_bytes.len()-64..]);
    let negative = Arc::new(Transaction::zcash_deserialize(positive_bytes.as_slice()).map_err(display)?);
    Ok((positive, negative, sighash))
}

fn modern_spend(network: &Network, template: &CandidateTemplate, note: &Owned, version: TxVersion, seed: u8)
    -> Result<Arc<Transaction>> {
    let fee = Zatoshis::from_u64(TRANSPARENT_SPEND_FEE).map_err(display)?;
    let value = Zatoshis::from_u64(note.note.value().inner()).map_err(display)?;
    let mut builder = Builder::new(network, BlockHeight::from_u32(template.candidate_height.0), BuildConfig::Standard {
        sapling_anchor: Some(Anchor::from(note.witness.root())), orchard_anchor: None, ironwood_anchor: None,
        orchard_padding: BundlePadding::UNPADDED, ironwood_padding: BundlePadding::UNPADDED,
    });
    builder.propose_version::<Infallible>(version).map_err(display)?;
    builder.add_sapling_spend::<Infallible>(note.key.to_diversifiable_full_viewing_key().fvk().clone(), note.note.clone(),
        note.witness.path().ok_or("missing modern consumer witness")?).map_err(display)?;
    builder.add_transparent_output(&TransparentAddress::PublicKeyHash([seed; 20]), subtract_value(value, fee)?).map_err(display)?;
    let prover = zebra_consensus::sapling_prover();
    let built = builder.build(&TransparentSigningSet::new(), std::slice::from_ref(&note.key), &[], StdRng::from_seed([seed; 32]),
        prover, prover, &FeeRule::non_standard(fee)).map_err(display)?;
    let tx = parsed_transaction(built.transaction())?;
    ensure(tx.version() == if version == TxVersion::V5 { 5 } else { 6 }, "wrong modern consumer format")?;
    Ok(tx)
}
