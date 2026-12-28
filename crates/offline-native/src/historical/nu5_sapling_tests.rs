use super::*;
use sapling_crypto::{bundle::{Authorized, OutputDescription, SpendDescription}, note::ExtractedNoteCommitment, value::{NoteValue, ValueCommitment, ValueCommitTrapdoor}, Nullifier};
use zcash_primitives::transaction::{self as sdk, TransactionData};
use zcash_protocol::consensus::{BlockHeight, BranchId};

fn modern_format(v6: bool) -> Format {
    if v6 { Format::V6 } else { Format::V5 }
}

fn fixture(format: Format, offset: u64) -> (Vec<u8>, Transaction, SaplingBundle) {
    let cv = |n: u64| ValueCommitment::derive(NoteValue::from_raw(n), ValueCommitTrapdoor::from_bytes(jubjub::Scalar::from(n + 11).to_repr()).unwrap());
    let rk = jubjub::ExtendedPoint::generator().to_bytes();
    let spends = (1 + offset..=2 + offset).map(|n| {
        let mut nf = [n as u8; 32]; nf[31] = 0xc0 | n as u8;
        let anchor = jubjub::Base::from(77 + if matches!(format, Format::V4(_)) { n } else { 0 });
        SpendDescription::from_parts(cv(n), anchor, Nullifier(nf), rk.try_into().unwrap(), [n as u8; 192], [n as u8; 64].into())
    }).collect();
    let outputs = (3 + offset..=4 + offset).map(|n| OutputDescription::from_parts(
        cv(n), ExtractedNoteCommitment::from_bytes(&jubjub::Base::from(n).to_repr()).unwrap(),
        zcash_note_encryption::EphemeralKeyBytes(rk), [n as u8; 580], [n as u8; 80], [n as u8; 192],
    )).collect();
    let balance = if matches!(format, Format::V4(_)) { 0i64 } else { -7 };
    let bundle = Bundle::from_parts(spends, outputs, ZatBalance::try_from(balance).unwrap(), Authorized { binding_sig: [9; 64].into() }).unwrap();
    let expiry = BlockHeight::from_u32(500);
    let data = match format {
        Format::V4(branch) =>
            TransactionData::<sdk::Authorized>::from_parts(TxVersion::V4, BranchId::try_from(branch).unwrap(), 0, expiry, None, None, Some(bundle), None),
        Format::V5 =>
            TransactionData::<sdk::Authorized>::from_parts(TxVersion::V5, BranchId::Nu5, 0, expiry, None, None, Some(bundle), None),
        Format::V6 =>
            TransactionData::<sdk::Authorized>::from_parts_v6(BranchId::Nu6_3, 0, expiry, None, Some(bundle), None, None),
    };
    let mut raw = Vec::new(); data.freeze().unwrap().write(&mut raw).unwrap();
    let tx = Transaction::zcash_deserialize(raw.as_slice()).unwrap();
    let bundle = tx.sapling_bundle().unwrap().clone();
    (raw, tx, bundle)
}

#[test]
fn sapling_adapter_source_inventory_rejects_mutations() {
    for v6 in [false, true] {
    let format = modern_format(v6);
    let (raw, tx, bundle) = fixture(format, 0);
    check_source(&raw, &tx, &bundle).unwrap();
    let n = bundle.shielded_spends().len();
    let m = bundle.shielded_outputs().len();
    let end = raw.len() - if v6 { 2 } else { 1 }; // absent Orchard and Ironwood
    let width = 1 + n * 96 + 1 + m * 756 + 8 + 32 + n * 256 + m * 192 + 64;
    let start = end - width;
    let spend_proofs = start + 1 + n * 96 + 1 + m * 756 + 8 + 32;
    let signatures = spend_proofs + n * 192;
    let output_proofs = signatures + n * 64;
    for pos in [start + 1, start + 33, start + 65, spend_proofs, signatures, output_proofs, end - 1] {
        let mut bad = raw.clone(); bad[pos] ^= 1;
        assert!(check_source(&bad, &tx, &bundle).is_err(), "byte {pos}");
    }
    for (pos, size) in [(start + 1, 96), (spend_proofs, 192), (signatures, 64), (output_proofs, 192)] {
        let mut bad = raw.clone();
        let (a, b) = bad[pos..].split_at_mut(size); a.swap_with_slice(&mut b[..size]);
        assert!(check_source(&bad, &tx, &bundle).is_err(), "swap at {pos}");
    }
    // Replace only the later occurrence; all counts and the first occurrence remain intact.
    for (pos, size) in [(spend_proofs, 192), (signatures, 64)] {
        let mut bad = raw.clone();
        let first = bad[pos..pos + size].to_vec();
        bad[pos + size..pos + 2 * size].copy_from_slice(&first);
        assert!(check_source(&bad, &tx, &bundle).is_err(), "later repetition at {pos}");
    }
    let (other_raw, other_tx, other_bundle) = fixture(format, 10);
    check_source(&other_raw, &other_tx, &other_bundle).unwrap();
    assert!(check_source(&raw, &tx, &other_bundle).is_err());
    assert!(check_source(&other_raw, &other_tx, &bundle).is_err());
    assert_ne!(observation(format, &bundle, [17; 32]).unwrap(),
               observation(format, &other_bundle, [17; 32]).unwrap());
    let obs = observation(format, &bundle, [17; 32]).unwrap();
    assert_eq!(obs["spends"].as_array().unwrap().len(), 2);
    assert_eq!(obs["outputs"].as_array().unwrap().len(), 2);
    assert_eq!(obs["balance"], -7);
    assert_eq!(obs["sighash"], hex::encode([17; 32]));
    let nf = bundle.shielded_spends()[0].nullifier().0;
    let mut low = nf; low[31] &= 0x3f;
    let mut high = [0u8; 32]; high[0] = u8::from((nf[31] & 0x40) != 0) | (u8::from((nf[31] & 0x80) != 0) << 1);
    assert_eq!(obs["spends"][0]["inputs"][5], hex::encode(low));
    assert_eq!(obs["spends"][0]["inputs"][6], hex::encode(high));
    // Both positions deliberately have the same rk and anchor, while their cv,
    // nullifier, proof and signature differ. Assert ordered public inputs too.
    assert_eq!(obs["spends"][0]["rk"], obs["spends"][1]["rk"]);
    for (index, spend) in bundle.shielded_spends().iter().enumerate() {
        let rk = jubjub::AffinePoint::from_bytes(<[u8; 32]>::from(*spend.rk())).unwrap();
        let cv = spend.cv().as_inner().to_affine();
        let limbs = bellman::gadgets::multipack::compute_multipacking(
            &bellman::gadgets::multipack::bytes_to_bits_le(&spend.nullifier().0));
        let expected = [rk.get_u(), rk.get_v(), cv.get_u(), cv.get_v(), *spend.anchor(), limbs[0], limbs[1]]
            .iter().map(|x| hex::encode(x.to_repr())).collect::<Vec<_>>();
        assert_eq!(obs["spends"][index]["inputs"], json!(expected));
        assert_eq!(obs["spends"][index]["proof"], hex::encode(spend.zkproof()));
        assert_eq!(obs["spends"][index]["signature"], hex::encode(<[u8; 64]>::from(*spend.spend_auth_sig())));
    }
    let mut verifier = sapling_crypto::BatchValidator::new();
    assert!(!verifier.check_bundle(bundle, [17; 32])); // invalid fake proof: queue failure, not batch failure
    }
}

#[test]
fn sapling_adapter_v4_source_scope_and_zip243_proofs() {
    let branch = u32::from(BranchId::Nu6_1);
    let format = Format::V4(branch);
    let upgrade = NetworkUpgrade::Nu6_1;
    let (raw, tx, bundle) = fixture(format, 0);
    let previous = Arc::new(Vec::new());
    let digest = |tx: &Transaction, upgrade| {
        tx.sighash(upgrade, HashType::ALL, previous.clone(), None).unwrap().0
    };
    let original = digest(&tx, upgrade);
    // Explicit no-transparent V4 layout, independent of check_v4_source.
    let balance = 8 + 1 + 1 + 4 + 4;
    let spend = balance + 8 + 1;
    let output = spend + 2 * 384 + 1;
    let binding = output + 2 * 948 + 1; // absent JoinSplits
    let obs = observation(format, &bundle, original).unwrap();
    let spends = obs["spends"].as_array().unwrap();
    let outputs = obs["outputs"].as_array().unwrap();
    assert_eq!((spends.len(), outputs.len()), (2, 2));
    assert_eq!(obs["balance"], 0);
    assert_eq!(obs["bindingSignature"], hex::encode(&raw[binding..]));
    let cv = |start: usize| {
        let bytes: [u8; 32] = raw[start..start + 32].try_into().unwrap();
        jubjub::ExtendedPoint::from_bytes(&bytes).unwrap()
    };
    let expected_key = cv(spend) + cv(spend + 384) - cv(output) - cv(output + 948);
    assert_eq!(obs["bindingKey"], hex::encode(expected_key.to_bytes()));
    for (i, row) in spends.iter().enumerate() {
        let start = spend + i * 384;
        let anchor = hex::encode(&raw[start + 32..start + 64]);
        assert_eq!(row["inputs"].as_array().unwrap().len(), 7);
        assert_eq!(row["anchor"], anchor);
        assert_eq!(row["inputs"][4], anchor);
        assert_eq!(row["proof"], hex::encode(&raw[start + 128..start + 320]));
        assert_eq!(row["signature"], hex::encode(&raw[start + 320..start + 384]));
    }
    assert_ne!(spends[0]["anchor"], spends[1]["anchor"]);
    for (i, row) in outputs.iter().enumerate() {
        let start = output + i * 948 + 756;
        assert_eq!(row["inputs"].as_array().unwrap().len(), 5);
        assert_eq!(row["proof"], hex::encode(&raw[start..start + 192]));
    }

    assert!(matches!(verify(&raw, &tx, &bundle, upgrade, previous.clone()).unwrap(), BatchOutcome::QueueRejected),
        "supplied-instance fixture has intentionally invalid proof encodings");
    assert!(verify(&raw, &tx, &bundle, NetworkUpgrade::Nu7, previous.clone()).is_err());
    assert_ne!(original, digest(&tx, NetworkUpgrade::Nu5));
    let mut bad = raw.clone();
    bad.copy_within(spend + 32..spend + 64, spend + 384 + 32);
    assert!(check_v4_source(&bad, &tx, &bundle).is_err());
    for (start, width, stride) in [(spend + 128, 192, 384), (spend + 320, 64, 384), (output + 756, 192, 948)] {
        let mut bad = raw.clone();
        let (first, later) = bad.split_at_mut(start + stride);
        first[start..start + width].swap_with_slice(&mut later[..width]);
        assert!(check_v4_source(&bad, &tx, &bundle).is_err());
    }
    for (position, signed) in [(spend + 128, true), (output + 756, true), (spend + 320, false), (binding, false)] {
        let mut changed = raw.clone();
        changed[position] ^= 1;
        let changed = Transaction::zcash_deserialize(changed.as_slice()).unwrap();
        assert_eq!(digest(&changed, upgrade) != original, signed, "source byte {position}");
    }

    assert!(check_v4_signature_encoding_domain(NetworkUpgrade::Canopy, &bundle).is_ok());
    // Test the decoder boundary, not signature validity or signing. This
    // compares the actual old-compatible and strict point decoders.
    for (start, v) in [(spend + 320, jubjub::Base::from(1)), (binding, -jubjub::Base::from(1))] {
        let mut changed = raw.clone();
        let mut r = v.to_repr();
        r[31] |= 0x80;
        assert!(bool::from(jubjub::AffinePoint::from_bytes_pre_zip216_compatibility(r).is_some()));
        assert!(bool::from(jubjub::AffinePoint::from_bytes(r).is_none()));
        changed[start..start + 32].copy_from_slice(&r);
        let changed = Transaction::zcash_deserialize(changed.as_slice()).unwrap();
        let changed_bundle = changed.sapling_bundle().unwrap();
        assert!(check_v4_signature_encoding_domain(NetworkUpgrade::Canopy, changed_bundle).is_err());
        assert!(check_v4_signature_encoding_domain(NetworkUpgrade::Nu5, changed_bundle).is_ok());
    }
}

// Replay only the deterministic fixture builder's pre-proof draws, never a
// verifier or wallet. H425 and H426 add one 50,000-zatoshi Output; both H429
// siblings spend that note and request no Outputs. sapling-crypto pads before
// shuffling, then prepares Spends and Outputs in wire order (builder.rs:850-898).
fn fixture_openings(seed: u8, spending: bool) -> Value {
    use rand::{rngs::StdRng, seq::SliceRandom, SeedableRng};
    use sapling_crypto::{builder::OutputInfo, note_encryption::Zip212Enforcement, util::generate_random_rseed};

    let mut rng = StdRng::from_seed([seed; 32]);
    let mut values = if spending { vec![] } else { vec![50_000u64] };
    while values.len() < 2 {
        values.push(OutputInfo::dummy(&mut rng).value().inner());
    }
    values.shuffle(&mut rng);
    let opening = |value: u64, rng: &mut StdRng| {
        let rcv = ValueCommitTrapdoor::random(rng);
        let scalar = hex::encode(rcv.inner().to_repr());
        let cv = ValueCommitment::derive(NoteValue::from_raw(value), rcv);
        json!([value, scalar, hex::encode(cv.to_bytes())])
    };
    let spends = if spending { vec![opening(50_000, &mut rng)] } else { vec![] };
    let outputs = values.into_iter().map(|value| {
        let _ = generate_random_rseed(Zip212Enforcement::On, &mut rng);
        opening(value, &mut rng)
    }).collect::<Vec<_>>();
    json!({"spends": spends, "outputs": outputs})
}

// The NU5 and NU6.2 activation coinbases each add exactly one Sapling
// Output. Coinbase bundles are not padded; shuffling a single output draws
// nothing. The transaction builder prepares Sapling before Orchard or proofs.
fn coinbase_fixture_openings(seed: u8, value: u64) -> Value {
    use rand::{rngs::StdRng, SeedableRng};
    use sapling_crypto::{note_encryption::Zip212Enforcement, util::generate_random_rseed};

    let mut rng = StdRng::from_seed([seed; 32]);
    let _ = generate_random_rseed(Zip212Enforcement::On, &mut rng);
    let rcv = ValueCommitTrapdoor::random(&mut rng);
    let scalar = hex::encode(rcv.inner().to_repr());
    let cv = ValueCommitment::derive(NoteValue::from_raw(value), rcv);
    json!({"spends": [], "outputs": [[value, scalar, hex::encode(cv.to_bytes())]]})
}

#[test]
fn sapling_adapter_binding_signs_and_same_count_substitution() {
    for v6 in [false, true] {
    let format = modern_format(v6);
    let (raw, tx, bundle) = fixture(format, 0);
    let spends = bundle.shielded_spends();
    let outputs = bundle.shielded_outputs();
    let observed = observation(format, &bundle, [3; 32]).unwrap();
    // Independently calculated from the retained (value, trapdoor) pairs
    // (1,12), (2,13), (3,14), (4,15), not from this SDK execution.
    assert_eq!(observed["spends"].as_array().unwrap().len(), 2);
    assert_eq!(observed["outputs"].as_array().unwrap().len(), 2);
    for (row, expected) in observed["spends"].as_array().unwrap().iter().chain(
        observed["outputs"].as_array().unwrap()).zip([
        "21d97b4defc9a95f14e44edcaef7d9498509c4417f5da420874de1694600cfaa",
        "f38b3dbb2f1b349d7b66a78af4595828f80d2725c6f4622e4dbb55c760d9276a",
        "dfc8263d8615cca5921563db56163dcba4330a93e8928024d7c44f93cd4750d0",
        "2e140700defacd3d0f991f6bda140c47afa0e1117e4045934bdca969894e2a57",
    ]) {
        assert_eq!(row["cv"], expected);
    }
    assert_eq!(observed["bindingKey"], "780929b56e297995a624a2e74cfd113ce38fef1856f3f2b54c043f67c26c824e");
    let spend_sum = *spends[0].cv().as_inner() + spends[1].cv().as_inner();
    let output_sum = *outputs[0].cv().as_inner() + outputs[1].cv().as_inner();
    let base = sapling_crypto::constants::VALUE_COMMITMENT_VALUE_GENERATOR;
    let expected = spend_sum - output_sum + base * jubjub::Scalar::from(7);
    assert_eq!(observed["bindingKey"], hex::encode(expected.to_bytes()));
    assert_ne!(observed["bindingKey"], hex::encode((spend_sum + output_sum + base * jubjub::Scalar::from(7)).to_bytes()));
    assert_ne!(observed["bindingKey"], hex::encode((spend_sum - output_sum - base * jubjub::Scalar::from(7)).to_bytes()));
    assert_ne!(observed["bindingKey"], hex::encode((spend_sum - output_sum + base * jubjub::Scalar::from(8)).to_bytes()));
    let changed_message = observation(format, &bundle, [4; 32]).unwrap();
    assert_ne!(observed["sighash"], changed_message["sighash"]);
    assert_eq!(observed["bindingKey"], changed_message["bindingKey"]);

    // Same total counts cannot hide repeated or reordered occurrences.
    let alternate = |ss: Vec<_>, oo: Vec<_>| Bundle::from_parts(
        ss, oo, *bundle.value_balance(), *bundle.authorization(),
    ).unwrap();
    let duplicated = alternate(vec![spends[0].clone(), spends[0].clone()], outputs.to_vec());
    let swapped = alternate(vec![spends[1].clone(), spends[0].clone()], outputs.to_vec());
    let output_swapped = alternate(spends.to_vec(), vec![outputs[1].clone(), outputs[0].clone()]);
    for substituted in [&duplicated, &swapped, &output_swapped] {
        assert!(check_source(&raw, &tx, substituted).is_err());
    }
    }
    println!("sapling-fixture-openings: {}", json!({
        "h108": coinbase_fixture_openings(0x32, 166_666_667),
        "h412": coinbase_fixture_openings(0xd0, 104_166_667),
        "h425": fixture_openings(0xea, false),
        "h426": fixture_openings(0xf4, false),
        "v5": fixture_openings(0x77, true),
        "v6": fixture_openings(0xf5, true),
    }));
}

// This witnesses the verified loader input, not private SDK key-object bytes.
// The pinned loader hashes these full files and obtains its private VKs from
// their uncompressed Groth16 prefixes. The correspondence relies on that
// pinned constructor and Zebra's LocalTxProver::bundled call path.
#[test]
#[ignore = "requires ZPOON_SAPLING_PARAMS_DIR with the verified parameter files"]
fn sapling_adapter_verified_parameter_key_identity() {
    let dir = std::env::var_os("ZPOON_SAPLING_PARAMS_DIR").expect("ZPOON_SAPLING_PARAMS_DIR");
    let dir = std::path::Path::new(&dir);
    let cases = [
        ("sapling-spend.params", 47_958_396, 8usize,
         "8270785a1a0d0bc77196f000ee6d221c9c9894f55307bd9357c3f0105d31ca63991ab91324160d8f53e2bbd3c2633a6eb8bdf5205d822e7f3f73edac51b2b70c", SPEND_KEY),
        ("sapling-output.params", 3_592_860, 6usize,
         "657e3d38dbb5cb5e7dd2970e8b03d69b4787dd907285b5a7f0790dcc8072f60bf593b32cc2d1c030e00ff5ae64bf84c5c3beb84ddc841d48264b4a171744d028", OUTPUT_KEY),
    ];
    for (name, length, ic_len, parameter_hash, key_hash) in cases {
        let bytes = std::fs::read(dir.join(name)).expect("reading parameter file");
        assert_eq!(bytes.len(), length);
        assert_eq!(blake2b_simd::blake2b(&bytes).as_bytes(), hex::decode(parameter_hash).unwrap());
        // Groth16 VK encoding: three uncompressed G1, three uncompressed G2,
        // a big-endian IC count, and that many uncompressed G1 elements.
        const IC_COUNT_OFFSET: usize = 3 * 96 + 3 * 192;
        assert_eq!(u32::from_be_bytes(bytes[IC_COUNT_OFFSET..IC_COUNT_OFFSET + 4].try_into().unwrap()) as usize, ic_len);
        let end = IC_COUNT_OFFSET + 4 + ic_len * 96;
        let prefix = &bytes[..end];
        let expected = hex::decode(key_hash).unwrap();
        assert_eq!(Sha256::digest(prefix).as_slice(), expected);
        // A different same-role key assembled from valid existing IC points must
        // not match, even though its role and encoded cardinality are unchanged.
        let mut changed = prefix.to_vec();
        let first = IC_COUNT_OFFSET + 4;
        let second = first + 96;
        let replacement = changed[second..second + 96].to_vec();
        assert_ne!(&changed[first..second], replacement);
        changed[first..second].copy_from_slice(&replacement);
        assert_ne!(Sha256::digest(&changed).as_slice(), expected);
    }
    // Exercise the same lazy bundled loader and public key accessors as validate.
    let _keys = zebra_consensus::sapling_prover().verifying_keys();
    println!("sapling-verified-parameter-key-identity: spend ic=8 output ic=6; same-role substitution rejected; private-key correspondence conditional");
}

// Explicit opt-in local capture: no private transaction bytes are checked in.
// Run with ZPOON_SAPLING_TEST_BLOCK pointing to the configured height-429 block.
#[test]
#[ignore = "requires an external genuine V6 Sapling Spend capture"]
fn sapling_adapter_genuine_spend_and_message_mutation() {
    let path = std::env::var_os("ZPOON_SAPLING_TEST_BLOCK").expect("set ZPOON_SAPLING_TEST_BLOCK");
    let raw = std::fs::read(path).unwrap();
    let block = Block::zcash_deserialize(raw.as_slice()).unwrap();
    let spans = original_transaction_spans(&block, &raw).unwrap().unwrap();
    let (index, tx) = block.transactions.iter().enumerate().find(|(_, tx)| {
        tx.tx_version() == TxVersion::V6 && tx.inputs().is_empty()
            && tx.sapling_bundle().is_some_and(|b| !b.shielded_spends().is_empty())
    }).expect("capture must contain a V6 no-transparent-input Sapling Spend");
    let bundle = tx.sapling_bundle().unwrap();
    check_source(&raw[spans[index].clone()], tx, bundle).unwrap();
    let sighash = tx.sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(Vec::new()), None).unwrap().0;
    let verify = |candidate: &SaplingBundle, message| {
        let mut batch = sapling_crypto::BatchValidator::new();
        assert!(batch.check_bundle(candidate.clone(), message));
        let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
        batch.validate(&spend_key, &output_key, rand::rng())
    };
    assert!(verify(bundle, sighash));
    let observed = observation(Format::V6, bundle, sighash).unwrap();
    assert_eq!(observed["spends"].as_array().unwrap().len(), bundle.shielded_spends().len());
    let mut wrong_message = sighash;
    wrong_message[0] ^= 1;
    assert!(!verify(bundle, wrong_message));
    let old = &bundle.shielded_spends()[0];
    let mut signature = <[u8; 64]>::from(*old.spend_auth_sig());
    signature[0] ^= 1;
    let mutated = SpendDescription::from_parts(
        old.cv().clone(), *old.anchor(), *old.nullifier(), *old.rk(), *old.zkproof(), signature.into(),
    );
    let mut spends = bundle.shielded_spends().to_vec();
    spends[0] = mutated;
    let candidate = Bundle::from_parts(spends, bundle.shielded_outputs().to_vec(),
        *bundle.value_balance(), *bundle.authorization()).unwrap();
    assert!(check_source(&raw[spans[index].clone()], tx, &candidate).is_err());
    assert!(!verify(&candidate, sighash));
}

#[test]
#[ignore = "requires an external genuine V4 Sapling block and its actual branch"]
fn sapling_adapter_v4_genuine_consumption() {
    let path = std::env::var_os("ZPOON_SAPLING_TEST_BLOCK").expect("set ZPOON_SAPLING_TEST_BLOCK");
    let branch = std::env::var("ZPOON_SAPLING_TEST_BRANCH").expect("set ZPOON_SAPLING_TEST_BRANCH in hex");
    let branch = u32::from_str_radix(&branch, 16).unwrap();
    let upgrade = NetworkUpgrade::try_from(branch).unwrap();
    let raw = std::fs::read(path).unwrap();
    let block = Block::zcash_deserialize(raw.as_slice()).unwrap();
    let spans = original_transaction_spans(&block, &raw).unwrap().unwrap();
    let (index, tx) = block.transactions.iter().enumerate().find(|(_, tx)| {
        tx.tx_version() == TxVersion::V4 && tx.sapling_bundle().is_some()
    }).expect("capture must contain V4 Sapling");
    let (span, bundle) = (&spans[index], tx.sapling_bundle().unwrap());
    let run = |at| verify(&raw[span.clone()], tx, bundle, at, Arc::new(Vec::new())).unwrap();
    let wrong = if upgrade != NetworkUpgrade::Nu5 { NetworkUpgrade::Nu5 } else { NetworkUpgrade::Nu6 };
    assert!(matches!(run(wrong), BatchOutcome::BatchRejected),
        "same original input under the wrong branch must progress past queue and fail batch");
    let BatchOutcome::Validated { field, observation } = run(upgrade) else {
        panic!("source-bound genuine V4 verification must succeed after rejected batch");
    };
    assert_eq!(field, "saplingV4Authorization");
    assert_eq!(observation["branchId"], branch);
    println!("sapling-v4-native: {}", json!({
        "blockSha256": hex::encode(Sha256::digest(&raw)),
        "txIndex": index, "txStart": span.start, "txEnd": span.end,
        "wrongBranchId": u32::from(wrong.branch_id().unwrap()), "wrongBranchOutcome": "batch",
        "saplingV4Authorization": observation,
    }));
}

#[test]
#[ignore = "requires an external genuine NU5 shielded coinbase capture"]
fn sapling_adapter_output_only_coinbase() {
    let path = std::env::var_os("ZPOON_SAPLING_TEST_BLOCK").expect("set ZPOON_SAPLING_TEST_BLOCK");
    let raw = std::fs::read(path).unwrap();
    let block = Block::zcash_deserialize(raw.as_slice()).unwrap();
    let spans = original_transaction_spans(&block, &raw).unwrap().unwrap();
    let tx = &block.transactions[0];
    assert!(tx.is_coinbase());
    let bundle = tx.sapling_bundle().expect("Sapling coinbase");
    assert!(bundle.shielded_spends().is_empty() && !bundle.shielded_outputs().is_empty());
    check_source(&raw[spans[0].clone()], tx, bundle).unwrap();
    let sighash = tx.sighash(NetworkUpgrade::Nu5, HashType::ALL, Arc::new(Vec::new()), None).unwrap();
    let mut batch = sapling_crypto::BatchValidator::new();
    assert!(batch.check_bundle(bundle.clone(), sighash.0));
    let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
    assert!(batch.validate(&spend_key, &output_key, rand::rng()));
    assert!(observation(Format::V5, bundle, sighash.0).unwrap()["anchor"].is_null());
}

// Exercises the actual primitive entrypoint, not a second BatchValidator wrapper.
// The receipt and all emitted evidence must describe the unmodified source use.
#[test]
#[ignore = "requires an external genuine V6 Sapling Spend capture"]
fn sapling_adapter_native_receipt_binds_verified_message() {
    let path = std::path::PathBuf::from(std::env::var_os("ZPOON_SAPLING_TEST_BLOCK").expect("set ZPOON_SAPLING_TEST_BLOCK"));
    let raw = std::fs::read(&path).unwrap();
    let block = Block::zcash_deserialize(raw.as_slice()).unwrap();
    let spans = original_transaction_spans(&block, &raw).unwrap().unwrap();
    let (index, tx) = block.transactions.iter().enumerate().find(|(_, tx)| {
        tx.tx_version() == TxVersion::V6 && tx.inputs().is_empty()
            && tx.sapling_bundle().is_some_and(|b| !b.shielded_spends().is_empty())
    }).expect("capture must contain V6 Sapling Spend without transparent inputs");
    let expected_sighash = tx.sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(Vec::new()), None).unwrap().0;
    let expected = observation(Format::V6, tx.sapling_bundle().unwrap(), expected_sighash).unwrap();
    let candidate = Candidate {
        block: Arc::new(block), raw, transaction_spans: spans,
        raw_sha256: String::new(), block_hash: String::new(), parent_hash: String::new(),
    };
    let job = BoundJob {
        original: json!({}), kind: 6, height: 429, tx_index: index as u32, joinsplit_index: 0,
        previous_outputs: Vec::new(), sprout_frontier: String::new(), sapling_frontier: String::new(),
        orchard_frontier: String::new(), ironwood_frontier: String::new(),
        sprout_anchor_trees: Vec::new(), history: None,
    };
    let profile = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../profiles/configured-regtest-nu63.json");
    let prefix = path.parent().unwrap().parent().unwrap().join("prefix.index.jsonl");
    let session = Session::initialize(&profile, Some(&prefix)).unwrap();
    let receipt = session.sapling(&candidate, &job, NetworkUpgrade::Nu6_3).unwrap();
    assert_eq!(receipt["ok"], true, "source-bound native verification must succeed");
    assert_eq!(receipt["saplingAuthorization"], expected);
}
