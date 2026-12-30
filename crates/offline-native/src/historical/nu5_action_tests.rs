use super::*;
use orchard::{
    builder::{Builder, BundleType},
    bundle::{BundleVersion, Flags},
    keys::{FullViewingKey, Scope, SpendingKey},
    value::{NoteValue, ValueCommitTrapdoor, ValueCommitment},
    Anchor,
};

#[test]
fn action_field_boundary_and_identity_coordinates() {
    let last = (-pallas::Base::one()).to_repr();
    let mut modulus = last;
    modulus[0] += 1;
    assert_eq!(action_field(last).unwrap(), -pallas::Base::one());
    assert!(action_field(modulus).is_err());
    let point = action_point([0; 32]).unwrap();
    assert_eq!(action_coordinates(point), (pallas::Base::zero(), pallas::Base::zero()));
    assert!(action_point([0xff; 32]).is_err());
}

#[test]
fn binding_equation_matches_public_commitment_api_for_signed_balances() {
    let zero_trapdoor = ValueCommitTrapdoor::from_bytes([0; 32]).unwrap();
    let rcv = ValueCommitTrapdoor::from_bytes(pallas::Scalar::from(71).to_repr()).unwrap();
    let a = ValueCommitment::derive(NoteValue::from_raw(17) - NoteValue::ZERO, rcv);
    let b = ValueCommitment::derive(NoteValue::ZERO - NoteValue::from_raw(7), zero_trapdoor.clone());
    let sum = action_point(a.to_bytes()).unwrap() + action_point(b.to_bytes()).unwrap();
    for balance in [i64::MIN, -9, 0, 10, i64::MAX] {
        let magnitude = NoteValue::from_raw(balance.unsigned_abs());
        let net = if balance < 0 { NoteValue::ZERO - magnitude } else { magnitude - NoteValue::ZERO };
        let expected = ((a.clone() + &b) - ValueCommitment::derive(net, zero_trapdoor.clone())).to_bytes();
        assert_eq!(action_binding_key(sum, balance), expected);
    }
}

fn component_job(kind: u64) -> BoundJob {
    BoundJob {
        original: json!({"kind": kind, "txIndex": 0, "previousOutputs": []}),
        kind, height: 500, tx_index: 0, joinsplit_index: 0, previous_outputs: Vec::new(),
        sprout_frontier: String::new(), sapling_frontier: String::new(),
        orchard_frontier: String::new(), ironwood_frontier: String::new(),
        sprout_anchor_trees: Vec::new(), history: None,
    }
}

// Framing and correspondence only. These deliberately fake proofs/signatures never
// reach Item. The existing mixed-Ironwood rejection fixture covers genuine native false.
#[test]
fn original_action_component_rejects_reordered_source_signatures() {
    use rand::{rngs::StdRng, SeedableRng};
    use zcash_primitives::transaction::{self as sdk, TransactionData};
    use zcash_protocol::consensus::{BlockHeight, BranchId};

    fn structural_bundle(version: BundleVersion, domain: u8, short: bool) -> AuthorizedActionBundle {
        let flags = version.default_flags();
        let key = SpendingKey::from_bytes([domain; 32]).unwrap();
        let fvk = FullViewingKey::from(&key);
        let mut builder = Builder::new(BundleType::UNPADDED, version, flags, Anchor::empty_tree()).unwrap();
        for (index, amount) in [(0u32, 7), (1, 11)] {
            builder.add_change_output(
                fvk.clone(), None, fvk.address_at(index, Scope::Internal), NoteValue::from_raw(amount), [0; 512],
            ).unwrap();
        }
        let (pczt, _) = builder.build_for_pczt(StdRng::from_seed([domain; 32])).unwrap();
        let proof_length = if short { 253 } else { orchard::Proof::expected_proof_size(pczt.actions().len()) };
        let mut signature_byte = domain;
        pczt.extract_effects::<ZatBalance>().unwrap().unwrap().map_authorization(
            &mut signature_byte,
            |index, _, ()| {
                *index += 1;
                [*index; 64].into()
            },
            |_, _| Authorized::from_parts(orchard::Proof::new(vec![domain; proof_length]), [domain; 64].into()),
        )
    }

    fn encode(data: TransactionData<sdk::Authorized>) -> Vec<u8> {
        let mut bytes = Vec::new();
        data.freeze().unwrap().write(&mut bytes).unwrap();
        bytes
    }

    let v5 = encode(TransactionData::from_parts(
        sdk::TxVersion::V5, BranchId::Nu5, 0, BlockHeight::from_u32(500), None, None, None,
        Some(structural_bundle(BundleVersion::orchard_insecure_v1(), 42, true)),
    ));
    let v6 = encode(TransactionData::from_parts_v6(
        BranchId::Nu6_3, 0, BlockHeight::from_u32(500), None, None,
        Some(structural_bundle(BundleVersion::orchard_v3(), 43, false)),
        Some(structural_bundle(BundleVersion::ironwood_v3(), 44, false)),
    ));
    let genesis = Block::zcash_deserialize(zebra_test::vectors::BLOCK_MAINNET_GENESIS_BYTES.as_slice()).unwrap();
    let old = Arc::new(Transaction::zcash_deserialize(v5.as_slice()).unwrap());
    let mixed = Arc::new(Transaction::zcash_deserialize(v6.as_slice()).unwrap());
    let block = Block { header: genesis.header, transactions: vec![old.clone(), mixed.clone(), old.clone()] };
    let original = block.zcash_serialize_to_vec().unwrap();
    let spans = original_transaction_spans(&block, &original).unwrap().unwrap();
    assert_eq!(spans.len(), 3);
    for (ordinal, expected) in [&v5, &v6, &v5].into_iter().enumerate() {
        assert_eq!(&original[spans[ordinal].clone()], expected);
    }
    assert!(spans[0].end <= spans[2].start);
    let raw = &original[spans[1].clone()];
    let orchard = mixed.orchard_bundle().unwrap();
    let ironwood = mixed.ironwood_bundle().unwrap();
    let orchard_source = original_action_component(raw, Some(Some(ironwood)), orchard).unwrap();
    let ironwood_source = original_action_component(raw, None, ironwood).unwrap();
    assert_eq!(check_action_source(orchard_source, orchard).unwrap()[0], 43);
    assert_eq!(check_action_source(ironwood_source, ironwood).unwrap()[0], 44);
    assert!(check_action_source(ironwood_source, orchard).is_err());

    // Keep an identical count, proof and bundle width; only permute its signature slots.
    // This is a provider/source-disagreement control, not a malformed-wire control:
    // production must reject this pairing before handing the typed bundle to Zebra.
    let bundle = old.orchard_bundle().unwrap();
    let source = original_action_component(&original[spans[2].clone()], None, bundle).unwrap();
    let job = component_job(11);
    let sighash = old.sighash(NetworkUpgrade::Nu5, HashType::ALL, Arc::new(Vec::new()), None).unwrap();
    let plan = PreparedActionVerification::new(&job, ActionPool::Orchard, 5, bundle, source, sighash).unwrap();
    assert_eq!(plan.source_proof.len(), 253);
    let mut defect = source.to_vec();
    let signatures = defect.len() - 3 * ACTION_SIGNATURE_BYTES;
    let (first, rest) = defect[signatures..].split_at_mut(ACTION_SIGNATURE_BYTES);
    first.swap_with_slice(&mut rest[..ACTION_SIGNATURE_BYTES]);
    let error = PreparedActionVerification::new(&job, ActionPool::Orchard, 5, bundle, &defect, sighash)
        .err().expect("reordered source signatures must not reach Zebra");
    assert!(error.contains("Action 0: spend signature"), "{error}");
    let mut noncanonical = original;
    noncanonical.push(0);
    assert!(original_transaction_spans(&block, &noncanonical).unwrap().is_none());
}

// A deterministic component fixture, not a consensus block or a private-witness receipt.
// Keep the actual PCZT Action objects alive from construction through proof and original
// transaction readback. The pinned PCZT prover reads those objects' note seeds, receivers,
// values, FVK, rho, path, alpha and rcv to instantiate its actual Action circuits.
#[test]
#[ignore = "generates a genuine post-NU6.3 Halo2 proof"]
fn known_ironwood_action_witnesses_survive_original_transaction_readback() {
    use rand::{rngs::StdRng, SeedableRng};
    use zcash_primitives::transaction::{
        self as sdk,
        sighash::{PrecomputedSighashData, SignableInput},
        TransactionData,
    };
    use zcash_protocol::consensus::{BlockHeight, BranchId};

    struct Effects;
    impl sdk::Authorization for Effects {
        type TransparentAuth = zcash_transparent::bundle::EffectsOnly;
        type SaplingAuth = sapling_crypto::bundle::Authorized;
        type OrchardAuth = orchard::bundle::EffectsOnly;
    }

    let mut rng = StdRng::from_seed([0x63; 32]);
    let key = SpendingKey::from_bytes([0x57; 32]).unwrap();
    let fvk = FullViewingKey::from(&key);
    let version = BundleVersion::ironwood_v3();
    let flags = Flags::from_byte(0x06, version).unwrap();
    let mut builder = Builder::new(BundleType::UNPADDED, version, flags, Anchor::empty_tree()).unwrap();
    for (index, amount) in [(0u32, 7), (1, 11)] {
        builder.add_output(None, fvk.address_at(index, Scope::External), NoteValue::from_raw(amount), [0; 512]).unwrap();
    }
    let (mut pczt, _) = builder.build_for_pczt(&mut rng).unwrap();
    let effects = TransactionData::<Effects>::from_parts_v6(
        BranchId::Nu6_3, 0, BlockHeight::from_u32(500), None, None, None,
        pczt.extract_effects::<ZatBalance>().unwrap(),
    );
    let digest = *PrecomputedSighashData::new(effects).signature_hash(&SignableInput::Shielded).as_ref();
    pczt.finalize_io(digest, &mut rng).unwrap();
    let pk = orchard::circuit::ProvingKey::build(OrchardCircuitVersion::PostNu6_3);
    pczt.create_proof(&pk, &mut rng).unwrap();
    let bundle = pczt.extract::<ZatBalance>().unwrap().unwrap()
        .apply_binding_signature(digest, &mut rng).unwrap();
    let original = TransactionData::<sdk::Authorized>::from_parts_v6(
        BranchId::Nu6_3, 0, BlockHeight::from_u32(500), None, None, None, Some(bundle),
    ).freeze().unwrap();
    let mut raw = Vec::new();
    original.write(&mut raw).unwrap();
    let tx = Transaction::zcash_deserialize(raw.as_slice()).unwrap();
    let sighash = tx.sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(Vec::new()), None).unwrap();
    assert_eq!(sighash.0, digest);
    let parsed = tx.ironwood_bundle().unwrap();
    assert_eq!(parsed.actions().len(), 2);
    assert_eq!(parsed.authorization().proof().as_ref(), pczt.zkproof().as_ref().unwrap().as_ref());
    let mut randomness = pallas::Scalar::zero();
    let mut net = 0i64;
    for (i, witness) in pczt.actions().iter().enumerate() {
        witness.verify_cv_net().unwrap();
        witness.spend().verify_nullifier(None).unwrap();
        witness.spend().verify_rk(None).unwrap();
        witness.output().verify_note_commitment(witness.spend()).unwrap();
        assert_eq!(witness.spend().value().unwrap().inner(), 0);
        assert_eq!(witness.spend().witness().as_ref().unwrap().auth_path().len(), 32);
        randomness += pallas::Scalar::from_repr(witness.rcv().as_ref().unwrap().to_bytes()).unwrap();
        net -= i64::try_from(witness.output().value().unwrap().inner()).unwrap();
        let action = parsed.actions().iter().nth(i).unwrap();
        assert_eq!(witness.cv_net().to_bytes(), action.cv_net().to_bytes());
        assert_eq!(witness.spend().nullifier(), action.nullifier());
        assert_eq!(witness.spend().rk(), action.rk());
        assert_eq!(witness.output().cmx(), action.cmx());
        assert_eq!(
            <[u8; 64]>::from(witness.spend().spend_auth_sig().as_ref().unwrap()),
            <[u8; 64]>::from(action.authorization()),
        );
    }
    assert_eq!(net, -18);
    assert_eq!(i64::from(*parsed.value_balance()), net);
    let binding_base = pallas::Point::hash_to_curve("z.cash:Orchard-cv")(b"r");
    assert_eq!(<[u8; 32]>::from(parsed.binding_validating_key()), (binding_base * randomness).to_bytes());

    // Component scope: no candidate block or prepared history. Dispatch the very same
    // checked plan consumer as production, over the deserialized original transaction.
    let job = component_job(IRONWOOD_VERIFY_JOB_KIND);
    let source = original_action_component(&raw, None, parsed).unwrap();
    let receipt = PreparedActionVerification::new(&job, ActionPool::Ironwood, tx.version(), parsed, source, sighash)
        .unwrap().verify(&DisabledOperations::default()).unwrap();
    assert_eq!(receipt["ok"], true);
    assert_eq!(receipt["actionAuthorization"]["sighash"], hex::encode(digest));
    assert_eq!(receipt["actionAuthorization"]["flags"], 6);
    assert_eq!(receipt["actionAuthorization"]["balance"], -18);
    for (i, action) in receipt["actionAuthorization"]["actions"].as_array().unwrap().iter().enumerate() {
        assert_eq!(action["nullifier"], hex::encode(pczt.actions()[i].spend().nullifier().to_bytes()));
        assert_eq!(action["instance"][7], hex::encode([0; 32]));
        assert_eq!(action["instance"][8], hex::encode(pallas::Base::one().to_repr()));
        assert_eq!(action["instance"][9], hex::encode([0; 32]));
    }

    // Simulate a regression that reaches the verifier inside a residual job,
    // bypassing the full-job preflight. The genuine proof call must be counted
    // even though the guard discards its verdict and returns an error.
    let residual = component_job(IRONWOOD_SIGNATURES_JOB_KIND);
    let guarded = DisabledOperations { covered_proof_calls: Some(Cell::new(0)), ..Default::default() };
    let plan = PreparedActionVerification::new(
        &residual, ActionPool::Ironwood, tx.version(), parsed, source, SigHash(digest),
    ).unwrap();
    assert_eq!(plan.verify(&guarded).unwrap_err(), "covered_action_proof_invoked");
    assert_eq!(guarded.covered_proof_calls.unwrap().get(), 1);
}
