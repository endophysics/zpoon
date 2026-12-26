//! Test-only observer. Never accepts wallet keys or logs production openings.
use std::io::{self, Read};

use ff::PrimeField;
use group::{Curve, GroupEncoding};
use halo2_poseidon::{ConstantLength, Hash, P128Pow5T3, Spec};
use nonempty::NonEmpty;
use orchard::{
    bundle::{Authorized, BundleVersion, Flags},
    circuit::{OrchardCircuitVersion, VerifyingKey},
    keys::{FullViewingKey, PreparedIncomingViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier, TransmittedNoteCiphertext},
    note_encryption::{IronwoodDomain, NoteBytesData, OrchardDomain},
    primitives::redpallas::{Signature, SpendAuth},
    value::ValueCommitment,
    Action, Anchor, Bundle, Proof,
};
use pasta_curves::{arithmetic::{CurveAffine, CurveExt}, pallas};
use serde_json::{json, Value};
use zcash_note_encryption::try_note_decryption;

type F = pallas::Base;
type OrchardHash = Hash<F, P128Pow5T3, ConstantLength<2>, 3, 2>;
type WireAction = Action<Signature<SpendAuth>>;

fn text(value: &Value) -> &str { value.as_str().expect("hex string") }
fn raw<const N: usize>(value: &Value) -> [u8; N] {
    hex::decode(text(value)).expect("hex").try_into().expect("field width")
}
fn field(value: &Value) -> Option<F> {
    let bytes = hex::decode(text(value)).ok()?.try_into().ok()?;
    F::from_repr(bytes).into()
}
fn hash(a: F, b: F) -> F { OrchardHash::init().hash([a, b]) }
fn repr(x: F) -> String { hex::encode(x.to_repr()) }

fn parameters() -> Value {
    let (rc, mds, inv) = <P128Pow5T3 as Spec<F, 3, 2>>::constants();
    json!({"roundConstants": rc.iter().map(|r| r.map(repr)).collect::<Vec<_>>(),
           "mds": mds.map(|r| r.map(repr)), "mdsInverse": inv.map(|r| r.map(repr)),
           "K": hex::encode(pallas::Point::hash_to_curve("z.cash:Orchard")(b"K").to_bytes())})
}

fn arithmetic(request: &Value) -> Value {
    let h = || Some(hash(field(&request["nk"])?, field(&request["rho"])?));
    let value = match text(&request["op"]) {
        "hash" => h().map(repr),
        "derive" => (|| {
            let cm = hex::decode(text(&request["cm"])).ok()?.try_into().ok()?;
            let cm: pallas::Point = Option::from(pallas::Point::from_bytes(&cm))?;
            let t = (h()? + field(&request["psi"])?).to_repr();
            // Exact canonical lift (q < r) using the pinned SDK scalar parser.
            let scalar = pallas::Scalar::from_repr(t).unwrap();
            let k = pallas::Point::hash_to_curve("z.cash:Orchard")(b"K");
            let sum = (k * scalar + cm).to_affine();
            Some(repr(sum.coordinates().map(|xy| *xy.x()).unwrap_or(F::from(0))))
        })(),
        op => panic!("unknown arithmetic operation {op}"),
    };
    json!({"case": request["case"], "value": value})
}

fn action(a: &Value) -> WireAction {
    Action::from_parts(
        Nullifier::from_bytes(&raw(&a["nullifier"])).unwrap(),
        raw::<32>(&a["rk"]).try_into().expect("rk"),
        ExtractedNoteCommitment::from_bytes(&raw(&a["cmx"])).unwrap(),
        TransmittedNoteCiphertext { epk_bytes: raw(&a["ephemeral_key"]),
            enc_ciphertext: NoteBytesData(raw(&a["encrypted_ciphertext"])),
            out_ciphertext: raw(&a["out_ciphertext"]) },
        ValueCommitment::from_bytes(&raw(&a["cv"])).unwrap(),
        raw::<64>(&a["spend_auth_sig"]).into(),
    ).expect("original Action parts")
}

fn verify(s: &Value, vk: &VerifyingKey) -> Value {
    let ironwood = text(&s["pool"]) == "ironwood";
    let version = if ironwood { BundleVersion::ironwood_v3() } else { BundleVersion::orchard_v3() };
    let b = &s["component"];
    let actions = b["actions"].as_array().expect("actions").iter().map(action).collect();
    let proof = Proof::new(hex::decode(text(&b["proof"])).expect("proof bytes"));
    let flags = Flags::from_byte(raw::<1>(&b["flags"])[0], version).expect("flags");
    let bundle = Bundle::try_from_parts(
        NonEmpty::from_vec(actions).expect("nonempty actions"), flags,
        i64::from_le_bytes(raw(&b["value_balance"])), Anchor::from_bytes(raw(&b["anchor"])).unwrap(),
        Authorized::from_parts(proof, raw::<64>(&b["binding_sig"]).into()), version,
    ).expect("canonical bundle");
    let msg = raw::<32>(&s["message"]);
    let proof_ok = bundle.verify_proof(vk).is_ok();
    let spends: Vec<_> = bundle.actions().iter().map(|a| a.rk().verify(&msg, a.authorization()).is_ok()).collect();
    let binding = bundle.binding_validating_key().verify(&msg, bundle.authorization().binding_signature()).is_ok();
    let nullifiers: Vec<_> = bundle.actions().iter().map(|a| hex::encode(a.nullifier().to_bytes())).collect();
    assert!(proof_ok && binding && spends.iter().all(|ok| *ok), "original proof/authorization observation");
    json!({"height": s["height"], "tx": s["tx"], "pool": s["pool"], "message": s["message"],
           "proof": proof_ok, "spends": spends, "binding": binding, "nullifiers": nullifiers})
}

fn opening(s: &Value) -> Value {
    // These are the two public deterministic fixture key bytes (see lifecycle_notes.rs).
    // No password, viewing key, spending key or seed is received over the input channel.
    let creator = action(&s["creator"]);
    let spender = action(&s["spender"]);
    let ironwood = text(&s["pool"]) == "ironwood";
    let (key, scope) = if ironwood { (0xe8, Scope::External) } else { (0xd0, Scope::Internal) };
    let fvk = FullViewingKey::from(&SpendingKey::from_bytes([key; 32]).unwrap());
    let ivk = PreparedIncomingViewingKey::new(&fvk.to_ivk(scope));
    let opened = if ironwood {
        try_note_decryption(&IronwoodDomain::for_action(&creator), &ivk, &creator)
    } else {
        try_note_decryption(&OrchardDomain::for_action(&creator), &ivk, &creator)
    };
    let (note, recipient, _) = opened.expect("deterministic creator opening");
    assert_eq!(recipient, fvk.address_at(if ironwood { 0u32 } else { 1u32 }, scope));
    assert_eq!(note.rho().to_bytes(), creator.nullifier().to_bytes());
    assert_eq!(ExtractedNoteCommitment::from(note.commitment()), *creator.cmx());
    let nf = note.nullifier(&fvk);
    assert_eq!(nf, *spender.nullifier());
    json!({"case": s["case"], "nk": repr(fvk.nk().inner()), "rho": hex::encode(note.rho().to_bytes()),
           "psi": repr(note.rseed().psi(&note.rho())), "cm": hex::encode(note.commitment().inner().to_bytes()),
           "value": hex::encode(nf.to_bytes()), "noteAmount": note.value().inner()})
}

fn main() {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().expect("parameters | arithmetic | opening | verify");
    assert!(args.next().is_none());
    if cmd == "parameters" {
        println!("{}", parameters());
        return;
    }
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).expect("fixture JSON");
    let input: Vec<Value> = serde_json::from_str(&input).expect("fixture list");
    let results: Vec<_> = match cmd.as_str() {
        "arithmetic" => input.iter().map(arithmetic).collect(),
        "opening" => input.iter().map(opening).collect(),
        "verify" => {
            let vk = VerifyingKey::build(OrchardCircuitVersion::PostNu6_3);
            input.iter().map(|s| verify(s, &vk)).collect()
        }
        _ => panic!("unknown mode {cmd}"),
    };
    println!("{}", json!(results));
}
