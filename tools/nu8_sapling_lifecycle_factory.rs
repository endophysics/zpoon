//! Test-only prover for Sapling transactions created by nu8_sapling_lifecycle_issue.py.
//! Every key is a public deterministic ZIP32 fixture key, never wallet material.
use std::{collections::BTreeMap, env, fs, io::{self, BufRead, Write}};
use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness, Hashable, MerklePath, Position};
use rand::{rngs::StdRng, Rng, SeedableRng};
use sapling_crypto::{
    builder::{Builder, BundleType},
    circuit::Spend,
    note::ExtractedNoteCommitment,
    note_encryption::{try_sapling_compact_note_decryption, CompactOutputDescription, PreparedIncomingViewingKey, Zip212Enforcement},
    prover::SpendProver,
    value::{NoteValue, ValueCommitTrapdoor},
    zip32::ExtendedSpendingKey,
    Anchor, Diversifier, Node, Note, ProofGenerationKey, Rseed,
};
use serde_json::{json, Value};
use zcash_note_encryption::EphemeralKeyBytes;
use zcash_proofs::prover::LocalTxProver;

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

// The SDK builder sets its circuit input to the root reconstructed from
// each path, even for zero value. This test-only adapter uses the intended
// common public anchor for the explicitly waived zero input. The circuit,
// parameters, proof checks and nonzero path behavior are unchanged.
struct CommonAnchor<'a> {
    prover: &'a LocalTxProver,
    anchor: bls12_381::Scalar,
}

impl SpendProver for CommonAnchor<'_> {
    type Proof = <LocalTxProver as SpendProver>::Proof;

    fn prepare_circuit(
        key: ProofGenerationKey, d: Diversifier, rseed: Rseed, value: NoteValue,
        alpha: jubjub::Fr, rcv: ValueCommitTrapdoor, anchor: bls12_381::Scalar,
        path: sapling_crypto::MerklePath,
    ) -> Option<Spend> {
        LocalTxProver::prepare_circuit(key, d, rseed, value, alpha, rcv, anchor, path)
    }

    fn create_proof<R: Rng>(&self, mut circuit: Spend, rng: &mut R) -> Self::Proof {
        if circuit.value_commitment_opening.as_ref().is_some_and(|o| o.value == NoteValue::ZERO) {
            circuit.anchor = Some(self.anchor);
        }
        SpendProver::create_proof(self.prover, circuit, rng)
    }

    fn encode_proof(proof: Self::Proof) -> [u8; 192] {
        <LocalTxProver as SpendProver>::encode_proof(proof)
    }
}

fn decode<const N: usize>(v: &Value) -> Result<[u8; N]> {
    hex::decode(v.as_str().ok_or("expected fixed hex field")?)?.try_into().map_err(|_| "wrong hex field width".into())
}

fn number(v: &Value) -> Result<u64> { v.as_u64().ok_or_else(|| "expected unsigned integer".into()) }

fn rows(v: &Value) -> Result<&[Value]> { v.as_array().map(Vec::as_slice).ok_or_else(|| "expected rows".into()) }

fn key(seed: u64) -> Result<ExtendedSpendingKey> {
    let byte = u8::try_from(seed)?;
    ExtendedSpendingKey::master(&[byte; 32]).ok_or_else(|| "invalid public fixture key".into())
}

fn opening(note: &Note) -> Value {
    let (version, randomness) = match note.rseed() {
        Rseed::AfterZip212(seed) => (2, hex::encode(seed)),
        Rseed::BeforeZip212(rcm) => (1, hex::encode(rcm.to_bytes())),
    };
    json!({"value":note.value().inner(), "recipient":hex::encode(note.recipient().to_bytes()),
           "plaintextVersion":version, "randomness":randomness, "cmu":hex::encode(note.cmu().to_bytes())})
}

fn recover(k: &ExtendedSpendingKey, row: &Value) -> Result<Note> {
    let viewing = k.to_diversifiable_full_viewing_key();
    let ivk = PreparedIncomingViewingKey::new(&viewing.fvk().vk.ivk());
    let cmu = Option::from(ExtractedNoteCommitment::from_bytes(&decode(&row["cmu"])?)).ok_or("invalid cmu")?;
    let output = CompactOutputDescription { cmu, ephemeral_key: EphemeralKeyBytes(decode(&row["epk"])?),
                                            enc_ciphertext: decode(&row["compactCiphertext"])? };
    let mode = match row["zip212"].as_str() {
        Some("on") => Zip212Enforcement::On,
        Some("off") => Zip212Enforcement::Off,
        Some("grace") => Zip212Enforcement::GracePeriod,
        _ => return Err("unknown original ZIP212 mode".into()),
    };
    try_sapling_compact_note_decryption(&ivk, &output, mode).map(|(note, _)| note)
        .ok_or_else(|| "fixture key did not decrypt the selected original occurrence".into())
}

fn node(v: &Value) -> Result<Node> {
    Option::from(Node::from_bytes(decode(v)?)).ok_or_else(|| "noncanonical Sapling leaf".into())
}

fn selected_paths(leaves: &[Value], spends: &[Value]) -> Result<(Anchor, BTreeMap<u64, MerklePath<Node, 32>>)> {
    let mut witnesses: BTreeMap<u64, IncrementalWitness<Node, 32>> = BTreeMap::new();
    let mut tree = CommitmentTree::<Node, 32>::empty();
    for (i, v) in leaves.iter().enumerate() {
        let leaf = node(v)?;
        for w in witnesses.values_mut() { w.append(leaf).map_err(|_| "fixture witness capacity")?; }
        tree.append(leaf).map_err(|_| "fixture tree capacity")?;
        if spends.iter().any(|s| s["position"].as_u64() == Some(i as u64)) {
            witnesses.insert(i as u64, IncrementalWitness::from_tree(tree.clone()).ok_or("fixture witness")?);
        }
    }
    let paths = witnesses.into_iter().map(|(i,w)| w.path().map(|p| (i,p)).ok_or("fixture path"))
        .collect::<std::result::Result<_,_>>()?;
    Ok((tree.root().into(), paths))
}

fn main() -> Result<()> {
    let args = env::args().collect::<Vec<_>>();
    let (input, mode) = match args.as_slice() {
        [_, input] => (input, ""),
        [_, input, mode] if mode == "--recover-only" || mode == "--open-test-commitments" => (input, mode.as_str()),
        _ => return Err("expected fixture input path and optional fixture readback mode".into()),
    };
    let input: Value = serde_json::from_slice(&fs::read(input)?)?;
    let spends = rows(&input["spends"])?;
    let leaves = rows(&input["leaves"])?;
    let (anchor, mut paths) = selected_paths(leaves, spends)?;
    let mut builder = Builder::new(Zip212Enforcement::On, BundleType::DEFAULT, anchor);
    let mut keys = BTreeMap::new();
    let mut old = Vec::new();
    for src in spends {
        let seed = number(&src["seed"])?;
        let k = key(seed)?;
        let (note, path, position) = if src["zero"] == true {
            let note = k.default_address().1.create_note(NoteValue::ZERO, Rseed::AfterZip212([0xd1; 32]));
            // Deliberately use a path to the standalone zero note, not the public anchor.
            let path = MerklePath::from_parts((0..32).map(|i| Node::empty_root(i.into())).collect(), Position::from(0)).map_err(|_| "zero fixture path")?;
            if anchor == Anchor::from(path.root(Node::from_cmu(&note.cmu()))) { return Err("zero waiver did not separate anchors".into()); }
            (note, path, 0)
        } else {
            let position = number(&src["position"])?;
            let note = recover(&k, src)?;
            if note.value().inner() != number(&src["value"])? || leaves.get(usize::try_from(position)?) != Some(&src["cmu"]) {
                return Err("selected original note disagrees with value or ordered leaf".into());
            }
            (note, paths.remove(&position).ok_or("missing or repeated selected position")?, position)
        };
        let known = json!({"opening":opening(&note), "position":position,
                           "siblings":path.path_elems().iter().map(|n| hex::encode(n.to_bytes())).collect::<Vec<_>>()});
        let fvk = k.to_diversifiable_full_viewing_key().fvk().clone();
        let nf = note.nf(fvk.vk.nk(), position).0;
        builder.add_spend(fvk, note, path)?;
        keys.insert(seed, k);
        old.push((known, nf));
    }
    if mode == "--recover-only" {
        serde_json::to_writer(io::stdout().lock(), &old.into_iter().map(|(row, _)| row).collect::<Vec<_>>())?;
        println!();
        return Ok(());
    }
    let outputs = rows(&input["outputs"])?;
    for src in outputs {
        builder.add_output(None, key(number(&src["seed"])?)?.default_address().1,
                           NoteValue::from_raw(number(&src["value"])?), [0; 512])?;
    }
    let keys: Vec<_> = keys.into_values().collect();
    let asks: Vec<_> = keys.iter().map(|k| k.expsk().ask().clone()).collect();
    let mut rng = StdRng::from_seed(decode(&input["proverSeed"])?);
    let (bundle, meta) = builder.build::<CommonAnchor, LocalTxProver, _, i64>(&keys, &mut rng)?.ok_or("missing fixture bundle")?;
    let ns = u8::try_from(bundle.shielded_spends().len())?;
    let no = u8::try_from(bundle.shielded_outputs().len())?;
    if ns >= 253 || no >= 253 { return Err("fixture exceeds single-byte count".into()); }
    let mut effect = vec![ns];
    for s in bundle.shielded_spends() {
        effect.extend_from_slice(&s.cv().to_bytes());
        effect.extend_from_slice(&s.nullifier().0);
        effect.extend_from_slice(&<[u8; 32]>::from(*s.rk()));
    }
    effect.push(no);
    for o in bundle.shielded_outputs() {
        effect.extend_from_slice(&o.cv().to_bytes());
        effect.extend_from_slice(&o.cmu().to_bytes());
        effect.extend_from_slice(&o.ephemeral_key().0);
        effect.extend_from_slice(o.enc_ciphertext());
        effect.extend_from_slice(o.out_ciphertext());
    }
    let mut new = Vec::new();
    for (i, src) in outputs.iter().enumerate() {
        let index = meta.output_index(i).ok_or("missing output index")?;
        let o = &bundle.shielded_outputs()[index];
        let k = key(number(&src["seed"])?)?;
        let v = json!({"cmu":hex::encode(o.cmu().to_bytes()),"epk":hex::encode(o.ephemeral_key().0),
                       "compactCiphertext":hex::encode(&o.enc_ciphertext()[..52]),"zip212":"on"});
        let note = recover(&k, &v)?;
        if note.value().inner() != number(&src["value"])? { return Err("output value mismatch".into()); }
        new.push(json!({"index":index,"opening":opening(&note)}));
    }
    let known = old.into_iter().enumerate().map(|(i, (mut w,nf))| {
        let index = meta.spend_index(i).ok_or("missing spend index")?;
        if bundle.shielded_spends()[index].nullifier().0 != nf { return Err("spend nullifier mismatch".into()); }
        w["index"] = json!(index);
        Ok(w)
    }).collect::<Result<Vec<_>>>()?;
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    if mode == "--open-test-commitments" {
        // This deterministic replay stops before proving. The resulting effect
        // bytes must match the original transaction byte-for-byte before any
        // controlled fixture opening is used in the independent equations.
        let s = bundle.shielded_spends().iter().map(|row| {
            let c = row.zkproof();
            let opening = c.value_commitment_opening.as_ref().ok_or("missing test Spend CV opening")?;
            let ar = c.ar.ok_or("missing test Spend authority opening")?;
            Ok(json!({"value":opening.value.inner(),"rcv":hex::encode(opening.randomness.to_bytes()),
                      "alpha":hex::encode(ar.to_bytes())}))
        }).collect::<Result<Vec<_>>>()?;
        let o = bundle.shielded_outputs().iter().map(|row| {
            let c = row.zkproof();
            let opening = c.value_commitment_opening.as_ref().ok_or("missing test Output CV opening")?;
            let esk = c.esk.ok_or("missing test Output ephemeral opening")?;
            Ok(json!({"value":opening.value.inner(),"rcv":hex::encode(opening.randomness.to_bytes()),
                      "esk":hex::encode(esk.to_bytes())}))
        }).collect::<Result<Vec<_>>>()?;
        serde_json::to_writer(&mut stdout, &json!({"effect": hex::encode(effect),"spends":s,"outputs":o}))?;
        writeln!(stdout)?;
        return Ok(());
    }
    let prover = LocalTxProver::bundled();
    let public = Option::from(bls12_381::Scalar::from_bytes(&anchor.to_bytes())).ok_or("canonical fixture anchor")?;
    let bundle = bundle.create_proofs(&CommonAnchor { prover: &prover, anchor: public }, &prover, &mut rng, ());
    for line in io::stdin().lock().lines() {
        let v: Value = serde_json::from_str(&line?)?;
        let messages = rows(&v["messages"])?;
        if !messages.is_empty() && messages.len() != usize::from(ns) + 1 { return Err("wrong site message count".into()); }
        let mut auth = if ns == 0 { Vec::new() } else { anchor.to_bytes().to_vec() };
        for s in bundle.shielded_spends() { auth.extend_from_slice(s.zkproof()); }
        let signature = |i: usize| -> Result<[u8; 64]> {
            if messages.is_empty() { return Ok([0; 64]); }
            let mut seed = [0xa5; 32];
            seed[0] = u8::try_from(i)?;
            let signed = bundle.clone().apply_signatures(&mut StdRng::from_seed(seed), decode(&messages[i])?, &asks)?;
            Ok(if i == usize::from(ns) { signed.authorization().binding_sig.into() }
               else { (*signed.shielded_spends()[i].spend_auth_sig()).into() })
        };
        for i in 0..usize::from(ns) { auth.extend_from_slice(&[1, 0]); auth.extend_from_slice(&signature(i)?); }
        for o in bundle.shielded_outputs() { auth.extend_from_slice(o.zkproof()); }
        auth.extend_from_slice(&[1, 0]); auth.extend_from_slice(&signature(usize::from(ns))?);
        let response = json!({"effect":hex::encode(&effect),"auth":hex::encode(auth),"balance":*bundle.value_balance(),
                              "spends":known,"outputs":new});
        serde_json::to_writer(&mut stdout, &response)?;
        writeln!(stdout)?;
        stdout.flush()?;
    }
    Ok(())
}
