//! Opt-in fixture, not a wallet or production witness API.
//! Run with `cargo run --locked --release --example orchard_action_witness -- NEW_OUTPUT_DIR`.
//! The output includes private fixture witness material; never check it in.

use std::{fs, path::Path, sync::Arc};

use incrementalmerkletree::{Hashable, Level};
use orchard::{
    builder::{Builder, BundleType},
    bundle::{BundleVersion, EffectsOnly},
    circuit::{OrchardCircuitVersion, ProvingKey},
    keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{RandomSeed, Rho},
    pczt::{self, Unbound},
    primitives::redpallas::VerificationKey,
    tree::{MerkleHashOrchard, MerklePath},
    value::NoteValue,
    Address, Bundle, Note, NoteVersion,
};
use pasta_curves::{
    arithmetic::{CurveAffine, CurveExt},
    group::{
        ff::{FromUniformBytes, PrimeField},
        Curve, Group, GroupEncoding,
    },
    pallas,
};
use rand::{rngs::StdRng, SeedableRng};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use zcash_primitives::transaction::{
    sighash::{PrecomputedSighashData, SignableInput},
    Authorization, Authorized, TransactionData, TxVersion,
};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::ZatBalance,
};
use zebra_chain::{
    parameters::NetworkUpgrade,
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, SigHash, Transaction},
};
use zebra_consensus::halo2::{Item, VERIFYING_KEY_NU6_3_ONWARD};

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

struct Effects;
impl Authorization for Effects {
    type TransparentAuth = zcash_transparent::bundle::EffectsOnly;
    type SaplingAuth = <Authorized as Authorization>::SaplingAuth;
    type OrchardAuth = EffectsOnly;
}

#[derive(Clone, Copy)]
enum Fixture {
    OrchardV5,
    IronwoodV6,
}

impl Fixture {
    fn transaction<A: Authorization>(
        self,
        bundle: Bundle<A::OrchardAuth, ZatBalance>,
    ) -> TransactionData<A> {
        let branch = BranchId::Nu6_3;
        let expiry = BlockHeight::from_u32(479);
        match self {
            Self::OrchardV5 => TransactionData::from_parts(
                TxVersion::V5, branch, 0, expiry, None, None, None, Some(bundle),
            ),
            Self::IronwoodV6 => TransactionData::from_parts_v6(
                branch, 0, expiry, None, None, None, Some(bundle),
            ),
        }
    }

    fn bundle(self, tx: &Transaction) -> Result<&Bundle<orchard::bundle::Authorized, ZatBalance>> {
        match self {
            Self::OrchardV5 => tx.orchard_bundle(),
            Self::IronwoodV6 => tx.ironwood_bundle(),
        }
        .ok_or_else(|| "parsed source omitted selected bundle".into())
    }

    fn generate(self, output: &Path, pk: &ProvingKey) -> Result<()> {
        let (name, pool, tx_version, bundle_version, seed) = match self {
            Self::OrchardV5 => ("orchard-v5", "orchard", 5, BundleVersion::orchard_v3(), 0x58),
            Self::IronwoodV6 => ("ironwood-v6", "ironwood", 6, BundleVersion::ironwood_v3(), 0x59),
        };
        let mut rng = StdRng::from_seed([seed; 32]);
        let sk = SpendingKey::from_bytes([seed + 1; 32]).into_option().ok_or("fixture key")?;
        let fvk = FullViewingKey::from(&sk);
        let sender = fvk.address_at(0u32, Scope::External);
        let receiver = fvk.address_at(1u32, Scope::External);
        let value = NoteValue::from_raw(71_000);
        let rho = Rho::from_bytes(&pallas::Base::from(19).to_repr()).unwrap();
        let rseed = RandomSeed::from_bytes([seed + 2; 32], &rho).into_option().ok_or("fixture rseed")?;
        let note = Note::from_parts(sender, value, rho, rseed, bundle_version.note_version())
            .into_option().ok_or("fixture note")?;
        let path = MerklePath::from_parts(0, std::array::from_fn(|level| {
            MerkleHashOrchard::empty_root(Level::from(level as u8))
        }));
        let anchor = path.root(note.commitment().into());
        let flags = bundle_version.default_flags();
        let mut builder = Builder::new(BundleType::DEFAULT, bundle_version, flags, anchor)?;
        builder.add_spend(fvk.clone(), note, path)?;
        builder.add_change_output(fvk, None, receiver, value, [0; 512])?;
        let (mut pczt, meta) = builder.build_for_pczt(&mut rng)?;
        let effects = pczt.extract_effects::<ZatBalance>()?.ok_or("missing fixture effects")?;
        let digests = PrecomputedSighashData::new(self.transaction::<Effects>(effects));
        let sighash = *digests.signature_hash(&SignableInput::Shielded).as_ref();
        pczt.finalize_io(sighash, &mut rng)?;
        let ask = SpendAuthorizingKey::from(&sk);
        for action in pczt.actions_mut() {
            // finalize_io already signs generated dummy spends. Restricted change can also
            // have a wallet-controlled zero-valued spend, which uses the real fixture key.
            if action.spend().spend_auth_sig().is_none() {
                action.sign(sighash, &ask, &mut rng)?;
            }
        }
        let witness = pczt
            .actions()
            .iter()
            .map(|action| action_witness(action, anchor, !flags.cross_address_enabled()))
            .collect::<Result<Vec<_>>>()?;
        let bsk = pczt.bsk().as_ref().ok_or("missing finalized bsk")?;
        let binding_scalar = bsk.to_bytes();
        let mut randomness = pallas::Scalar::zero();
        let mut net = 0i128;
        for action in pczt.actions() {
            let rcv = action.rcv().as_ref().ok_or("missing value commitment trapdoor")?;
            randomness += pallas::Scalar::from_repr(rcv.to_bytes()).unwrap();
            net += i128::from(action.spend().value().ok_or("missing spend value")?.inner())
                - i128::from(action.output().value().ok_or("missing output value")?.inner());
        }
        if randomness.to_repr() != binding_scalar || net != 0 {
            return Err("witness randomness or value sum disagrees with finalized IO".into());
        }
        let binding_key = VerificationKey::from(bsk);
        // Same immutable prover inputs just captured above, not a reconstructed model witness.
        pczt.create_proof(pk, &mut rng)?;
        let unbound: Bundle<Unbound, ZatBalance> = pczt.extract()?.ok_or("missing prover bundle")?;
        let bundle = unbound.apply_binding_signature(sighash, &mut rng).ok_or("fixture spend signatures")?;
        let binding_signature = <[u8; 64]>::from(bundle.authorization().binding_signature());
        let generated_proof = pczt.zkproof().as_ref().ok_or("missing generated proof")?;
        let mut raw = Vec::new();
        self.transaction::<Authorized>(bundle).freeze()?.write(&mut raw)?;

        let parsed = Transaction::zcash_deserialize(raw.as_slice())?;
        let mut roundtrip = Vec::new();
        parsed.zcash_serialize(&mut roundtrip)?;
        if roundtrip != raw {
            return Err("Zebra did not round-trip the original transaction".into());
        }
        let parsed_digest = parsed.sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(Vec::new()), None)?;
        let parsed_bundle = self.bundle(&parsed)?;
        if parsed_digest.0 != sighash
            || parsed.version() != tx_version
            || parsed_bundle.bundle_version() != bundle_version
            || <[u8; 64]>::from(parsed_bundle.authorization().binding_signature()) != binding_signature
            || parsed_bundle.authorization().proof().as_ref() != generated_proof.as_ref()
            || parsed_bundle.binding_validating_key() != binding_key
            || parsed_bundle.anchor() != pczt.anchor()
            || parsed_bundle.flag_byte() != pczt.flag_byte()
            || parsed_bundle.actions().len() != witness.len()
            || i64::from(*parsed_bundle.value_balance()) != 0
        {
            return Err("parsed source does not match the generated PCZT operation".into());
        }
        let actions = parsed_bundle.actions().iter().zip(pczt.actions()).zip(witness)
            .enumerate().map(|(ordinal, ((a, p), witness))| -> Result<_> {
                let a_sig = <[u8; 64]>::from(a.authorization());
                let p_sig = <[u8; 64]>::from(p.spend().spend_auth_sig().as_ref().ok_or("unsigned action")?);
                let enc = a.encrypted_note();
                let p_enc = p.output().encrypted_note();
                if a.cv_net().to_bytes() != p.cv_net().to_bytes()
                    || a.nullifier() != p.spend().nullifier()
                    || a.rk() != p.spend().rk()
                    || a.cmx() != p.output().cmx()
                    || a_sig != p_sig
                    || enc.epk_bytes != p_enc.epk_bytes
                    || enc.enc_ciphertext.0 != p_enc.enc_ciphertext.0
                    || enc.out_ciphertext != p_enc.out_ciphertext
                {
                    return Err(format!("parsed Action {ordinal} differs from its proving PCZT row").into());
                }
                Ok(json!({
                    "ordinal": ordinal, "cv": hex::encode(a.cv_net().to_bytes()),
                    "nullifier": hex::encode(a.nullifier().to_bytes()), "rk": hex::encode(<[u8; 32]>::from(a.rk())),
                    "cmx": hex::encode(a.cmx().to_bytes()), "spendAuthSig": hex::encode(a_sig),
                    "epk": hex::encode(enc.epk_bytes), "encCiphertext": hex::encode(enc.enc_ciphertext),
                    "outCiphertext": hex::encode(enc.out_ciphertext), "witness": witness,
                }))
            }).collect::<Result<Vec<_>>>()?;
        if !Item::new(parsed_bundle.clone(), parsed_digest).verify_single(&VERIFYING_KEY_NU6_3_ONWARD) {
            return Err("Zebra rejected the original transaction's proof or signatures".into());
        }
        let controls = self.controls(&raw, parsed_bundle, parsed_digest, pk)?;
        let report = json!({
            "format": "orchard-action-known-generation-v1",
            "operation": "build_for_pczt/finalize_io/sign/create_proof/extract/apply_binding_signature",
            "verificationScope": "Zebra raw transaction parsing, shielded sighash and NU6.3 Halo2 Item (aggregate proof, all spend signatures and binding signature); not block acceptance or historical provider qualification",
            "orchard": {
                "version": "0.16.0",
                "crateChecksum": "4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f",
            },
            "cargoLockSha256": hex::encode(Sha256::digest(include_bytes!("../Cargo.lock"))),
            "generatorSha256": hex::encode(Sha256::digest(include_bytes!("orchard_action_witness.rs"))),
            "circuit": "PostNu6_3", "instanceArity": 10,
            "pool": pool, "transactionVersion": tx_version, "branchId": u32::from(BranchId::Nu6_3),
            "transactionFile": format!("{name}.bin"), "transactionSha256": hex::encode(Sha256::digest(&raw)),
            "previousOutputs": [], "shieldedDigest": hex::encode(sighash),
            "anchor": hex::encode(parsed_bundle.anchor().to_bytes()), "flags": parsed_bundle.flag_byte(), "valueBalance": 0,
            "proof": hex::encode(generated_proof.as_ref()),
            "bindingSignature": hex::encode(binding_signature),
            "bindingValidatingKey": hex::encode(<[u8; 32]>::from(binding_key)),
            "bindingScalar": hex::encode(binding_scalar),
            "realSpendOrdinal": meta.spend_action_index(0).ok_or("missing real spend index")?,
            "changeOutputOrdinal": meta.output_action_index(0).ok_or("missing change output index")?,
            "orderedActions": actions,
            "nativeControls": controls,
        });
        fs::write(output.join(format!("{name}.bin")), raw)?;
        let path = output.join(format!("{name}.witness.json"));
        let mut file = fs::OpenOptions::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            file.mode(0o600);
        }
        serde_json::to_writer_pretty(file.write(true).create_new(true).open(path)?, &report)?;
        Ok(())
    }

    fn controls(
        self,
        original: &[u8],
        bundle: &Bundle<orchard::bundle::Authorized, ZatBalance>,
        digest: SigHash,
        pk: &ProvingKey,
    ) -> Result<Vec<Value>> {
        let spend = <[u8; 64]>::from(bundle.actions().first().authorization());
        let binding = <[u8; 64]>::from(bundle.authorization().binding_signature());
        let anchor = bundle.anchor().to_bytes();
        let original_hash = hex::encode(Sha256::digest(original));
        let mut cases = vec![json!({
            "case": "original", "rawSha256": original_hash,
            "digest": hex::encode(digest.0), "itemAccepted": true,
        })];
        for (case, field, within) in [
            ("wrong-spend-signature", spend.as_slice(), 32),
            ("wrong-binding-signature", binding.as_slice(), 32),
            ("wrong-anchor", anchor.as_slice(), 0),
        ] {
            let mut locations = original.windows(field.len()).enumerate()
                .filter_map(|(offset, window)| (window == field).then_some(offset));
            let offset = locations.next().ok_or("mutation field missing")? + within;
            if locations.next().is_some() {
                return Err("mutation field has ambiguous location".into());
            }
            let mut raw = original.to_vec();
            raw[offset] ^= 1;
            let tx = Transaction::zcash_deserialize(raw.as_slice())?;
            let candidate = self.bundle(&tx)?;
            let message = tx.sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(Vec::new()), None)?;
            let (stage, rejected) = match case {
                "wrong-spend-signature" => (
                    "spend-authorization",
                    message == digest && candidate.actions().first().rk()
                        .verify(&message.0, candidate.actions().first().authorization()).is_err(),
                ),
                "wrong-binding-signature" => (
                    "binding-authorization",
                    message == digest && candidate.binding_validating_key()
                        .verify(&message.0, candidate.authorization().binding_signature()).is_err(),
                ),
                _ => ("aggregate-proof", candidate.verify_proof(&pk.verifying_key()).is_err()),
            };
            if !rejected || Item::new(candidate.clone(), message).verify_single(&VERIFYING_KEY_NU6_3_ONWARD) {
                return Err(format!("{case} did not fail its direct check and Zebra Item").into());
            }
            cases.push(json!({
                "case": case, "rawSha256": hex::encode(Sha256::digest(&raw)),
                "digest": hex::encode(message.0), "offset": offset, "xor": 1,
                "itemAccepted": false, "directRejected": stage,
            }));
        }
        let mut wrong_message = digest;
        wrong_message.0[0] ^= 1;
        if bundle.binding_validating_key()
            .verify(&wrong_message.0, bundle.authorization().binding_signature()).is_ok()
            || Item::new(bundle.clone(), wrong_message).verify_single(&VERIFYING_KEY_NU6_3_ONWARD)
        {
            return Err("original bundle accepted a wrong message".into());
        }
        cases.push(json!({
            "case": "wrong-message", "rawSha256": original_hash,
            "digest": hex::encode(wrong_message.0), "itemAccepted": false,
            "directRejected": "binding-authorization",
        }));
        Ok(cases)
    }
}

fn action_witness(action: &pczt::Action, anchor: orchard::Anchor, restricted: bool) -> Result<Value> {
    action.verify_cv_net()?;
    action.spend().verify_rk(None)?;
    let spend = action.spend();
    let output = action.output();
    let path = spend.witness().as_ref().ok_or("missing path")?;
    let fvk = spend.fvk().as_ref().ok_or("missing fvk")?;
    let sender = spend.recipient().ok_or("missing sender")?;
    let receiver = output.recipient().ok_or("missing receiver")?;
    let old_rho = spend.rho().ok_or("missing spend rho")?;
    let new_rho = Rho::from_bytes(&spend.nullifier().to_bytes()).unwrap();
    let old_note = Note::from_parts(sender, spend.value().ok_or("missing spend value")?, old_rho,
        spend.rseed().ok_or("missing spend seed")?, *spend.note_version()).into_option().ok_or("invalid spend note")?;
    let new_note = Note::from_parts(receiver, output.value().ok_or("missing output value")?, new_rho,
        output.rseed().ok_or("missing output seed")?, *output.note_version()).into_option().ok_or("invalid output note")?;
    spend.verify_nullifier(None)?;
    output.verify_note_commitment(spend)?;
    if old_note.value().inner() != 0 && path.root(old_note.commitment().into()) != anchor {
        return Err("retained nonzero spend path does not open the anchor".into());
    }
    if restricted && address_points(sender) != address_points(receiver) {
        return Err("retained receivers differ in restricted Action".into());
    }
    let scope = fvk.scope_for_address(&sender).ok_or("spend FVK does not own sender")?;
    let key = fvk.to_bytes();
    let (ak, nk, external_rivk) = (&key[..32], &key[32..64], &key[64..]);
    let rivk = match scope {
        Scope::External => hex::encode(external_rivk),
        Scope::Internal => hex::encode(pallas::Scalar::from_uniform_bytes(&expand(external_rivk, 0x83, &[ak, nk])).to_repr()),
    };
    Ok(json!({
        "position": path.position(), "path": path.auth_path().map(|h| hex::encode(h.to_bytes())),
        "scope": format!("{scope:?}"), "ak": hex::encode(ak), "nk": hex::encode(nk), "rivk": rivk,
        "fvk": hex::encode(key),
        "alpha": hex::encode(spend.alpha().ok_or("missing alpha")?.to_repr()),
        "rcv": hex::encode(action.rcv().as_ref().ok_or("missing rcv")?.to_bytes()),
        "oldNote": note_witness(old_note, *spend.note_version())?,
        "newNote": note_witness(new_note, *output.note_version())?,
    }))
}

fn expand(key: &[u8], domain: u8, fields: &[&[u8]]) -> [u8; 64] {
    let mut hash = blake2b_simd::Params::new().hash_length(64).personal(b"Zcash_ExpandSeed").to_state();
    hash.update(key).update(&[domain]);
    for field in fields {
        hash.update(field);
    }
    *hash.finalize().as_array()
}

fn address_points(address: Address) -> ([u8; 32], [u8; 32]) {
    let raw = address.to_raw_address_bytes();
    let hash = pallas::Point::hash_to_curve("z.cash:Orchard-gd");
    let mut gd = hash(&raw[..11]);
    if bool::from(gd.is_identity()) {
        gd = hash(&[]);
    }
    (gd.to_bytes(), raw[11..].try_into().unwrap())
}

fn note_witness(note: Note, version: NoteVersion) -> Result<Value> {
    let recipient = note.recipient();
    let (gd, pkd) = address_points(recipient);
    let rho = note.rho().to_bytes();
    let seed = note.rseed().as_bytes();
    let value = note.value().inner();
    // These are derived representations of the exact captured PCZT note, not fields read
    // from Halo2. The pinned SDK independently derives them inside create_proof.
    let psi = pallas::Base::from_uniform_bytes(&expand(seed, 0x09, &[&rho])).to_repr();
    let rcm = pallas::Scalar::from_uniform_bytes(&match version {
        NoteVersion::V2 => expand(seed, 0x05, &[&rho]),
        NoteVersion::V3 => expand(seed, 0x0b, &[&gd, &pkd, &value.to_le_bytes(), &rho, &psi]),
    });
    let commitment = note_commitment(gd, pkd, value, rho, psi, rcm)?;
    let x = commitment.to_affine().coordinates().map(|coords| coords.x().to_repr()).unwrap_or([0; 32]);
    if x != orchard::note::ExtractedNoteCommitment::from(note.commitment()).to_bytes() {
        return Err("fixture full-point reconstruction disagrees with SDK cmx".into());
    }
    Ok(json!({
        "version": format!("{version:?}"), "recipient": hex::encode(recipient.to_raw_address_bytes()),
        "value": value, "rho": hex::encode(rho), "rseed": hex::encode(seed),
        "derived": {"gd": hex::encode(gd), "pkd": hex::encode(pkd), "psi": hex::encode(psi),
                    "rcm": hex::encode(rcm.to_repr()), "cm": hex::encode(commitment.to_bytes())},
    }))
}

// Full Sinsemilla commitment point; Orchard's stable public NoteCommitment API
// only exposes its extracted x-coordinate. Inputs are in circuit bit order.
fn note_commitment(gd: [u8; 32], pkd: [u8; 32], value: u64, rho: [u8; 32], psi: [u8; 32], rcm: pallas::Scalar) -> Result<pallas::Point> {
    fn bits(bytes: &[u8], len: usize) -> impl Iterator<Item = u32> + '_ {
        (0..len).map(move |i| u32::from((bytes[i / 8] >> (i % 8)) & 1))
    }
    fn incomplete_add(left: pallas::Point, right: pallas::Point) -> Result<pallas::Point> {
        if left == right || left == -right || bool::from(left.is_identity() | right.is_identity()) {
            return Err("unexpected incomplete Sinsemilla addition".into());
        }
        Ok(left + right)
    }
    let value = value.to_le_bytes();
    let mut message = bits(&gd, 256).chain(bits(&pkd, 256)).chain(bits(&value, 64))
        .chain(bits(&rho, 255)).chain(bits(&psi, 255));
    let hash_s = pallas::Point::hash_to_curve("z.cash:SinsemillaS");
    let mut acc = pallas::Point::hash_to_curve("z.cash:SinsemillaQ")(b"z.cash:Orchard-NoteCommit-M");
    while let Some(first) = message.next() {
        let chunk = (1..10).fold(first, |word, i| word | (message.next().unwrap_or(0) << i));
        acc = incomplete_add(incomplete_add(acc, hash_s(&chunk.to_le_bytes()))?, acc)?;
    }
    let r = pallas::Point::hash_to_curve("z.cash:Orchard-NoteCommit-r")(&[]);
    Ok(acc + r * rcm)
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let dir = args.next().ok_or("usage: orchard_action_witness NEW_OUTPUT_DIR")?;
    if args.next().is_some() {
        return Err("usage: orchard_action_witness NEW_OUTPUT_DIR".into());
    }
    let dir = Path::new(&dir);
    let mut output = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        output.mode(0o700);
    }
    output.create(dir)?;
    let pk = ProvingKey::build(OrchardCircuitVersion::PostNu6_3);
    Fixture::OrchardV5.generate(dir, &pk)?;
    Fixture::IronwoodV6.generate(dir, &pk)
}
