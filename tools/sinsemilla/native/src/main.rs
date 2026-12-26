//! Test-only observer. No request contains an expected result.
use std::{io::{self, Read}, panic};

use incrementalmerkletree::{Hashable, Level};
use orchard::{
    keys::{FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, NoteVersion, RandomSeed, Rho},
    tree::MerkleHashOrchard,
    value::NoteValue,
    Note,
};
use pasta_curves::{
    arithmetic::{CurveAffine, CurveExt},
    group::{ff::PrimeField, Group, GroupEncoding},
    pallas,
};
use serde_json::{json, Value};
use sinsemilla::{CommitDomain, HashDomain};

const TREE: &str = "z.cash:Orchard-MerkleCRH";
const NOTE: &str = "z.cash:Orchard-NoteCommit";
const IVK: &str = "z.cash:Orchard-CommitIvk";

fn text<'a>(row: &'a Value, key: &str) -> &'a str {
    row[key].as_str().expect("string field")
}

fn bytes<const N: usize>(text: &str) -> [u8; N] {
    let mut repr = [0; N];
    hex::decode_to_slice(text, &mut repr).expect("fixed-width hex field");
    repr
}

fn le(bytes: &[u8], width: usize) -> impl Iterator<Item = bool> + '_ {
    (0..width).map(|i| (bytes[i / 8] >> (i % 8)) & 1 == 1)
}

fn raw(row: &Value) -> Vec<bool> {
    text(row, "bits").bytes().map(|b| match b {
        b'0' => false,
        b'1' => true,
        _ => panic!("invalid bit"),
    }).collect()
}

// Diagnostic reconstruction only; the Rust APIs receive exact unpadded bits.
fn chunks(bits: &[bool]) -> Vec<u32> {
    bits.chunks(sinsemilla::K).map(|bits| {
        let mut padded = [false; sinsemilla::K];
        padded[..bits.len()].copy_from_slice(bits);
        sinsemilla::lebs2ip_k(padded)
    }).collect()
}

fn field(base: Option<pallas::Base>) -> Value {
    json!(base.map(|v| hex::encode(v.to_repr())))
}

fn point(point: Option<pallas::Point>) -> Value {
    match point {
        None => json!({"status": "undefined"}),
        Some(p) => json!({
            "status": if bool::from(p.is_identity()) { "identity" } else { "point" },
            "repr": hex::encode(p.to_bytes()),
        }),
    }
}

fn hash(domain: &str, bits: &[bool]) -> Value {
    let d = HashDomain::new(domain);
    json!({"chunks": chunks(bits),
        "point": point(d.hash_to_point(bits.iter().copied()).into()),
        "x": field(d.hash(bits.iter().copied()).into())})
}

fn commit(domain: &str, bits: &[bool], repr: [u8; 32]) -> Value {
    let r = pallas::Scalar::from_repr(repr).unwrap();
    let d = CommitDomain::new(domain);
    json!({"chunks": chunks(bits),
        "point": point(d.commit(bits.iter().copied(), &r).into()),
        "x": field(d.short_commit(bits.iter().copied(), &r).into())})
}

fn generators() -> Value {
    let derive_s = pallas::Point::hash_to_curve(sinsemilla::S_PERSONALIZATION);
    let table: Vec<_> = sinsemilla::SINSEMILLA_S.iter().enumerate().map(|(i, &(x, y))| {
        let p: pallas::Point = pallas::Affine::from_xy(x, y).unwrap().into();
        assert_eq!(derive_s(&(i as u32).to_le_bytes()), p, "S[{i}]");
        hex::encode(p.to_bytes())
    }).collect();
    let q = |domain| HashDomain::new(domain).hash_to_point(std::iter::empty()).unwrap();
    let note = CommitDomain::new(NOTE);
    let ivk = CommitDomain::new(IVK);
    assert_eq!(note.Q(), q("z.cash:Orchard-NoteCommit-M"));
    assert_eq!(ivk.Q(), q("z.cash:Orchard-CommitIvk-M"));
    let repr = |p: pallas::Point| hex::encode(p.to_bytes());
    json!({
        "s": table,
        "q": [repr(q(TREE)), repr(note.Q()), repr(ivk.Q())],
        "r": [repr(note.R()), repr(ivk.R())],
    })
}

fn observe(row: &Value) -> Option<Value> {
    let op = text(row, "op");
    let result = match op {
        "generators" => generators(),
        "hash" => hash(text(row, "domain"), &raw(row)),
        "commit" => commit(text(row, "domain"), &raw(row), bytes(text(row, "r"))),
        "over-hash" | "over-commit" => {
            // Catch only the upstream runtime rejection on the explicit probe;
            // this status is not a mathematical CtOption::none.
            let bits = raw(row);
            let d = text(row, "domain");
            let randomness = (op == "over-commit").then(|| pallas::Scalar::from_repr(bytes(text(row, "r"))).unwrap());
            let result = match randomness {
                Some(r) => {
                    let domain = CommitDomain::new(d);
                    panic::catch_unwind(|| domain.commit(bits.iter().copied(), &r))
                }
                None => {
                    let domain = HashDomain::new(d);
                    panic::catch_unwind(|| domain.hash_to_point(bits.iter().copied()))
                }
            };
            assert!(result.is_err(), "oversized message was accepted");
            json!({"status": "panic"})
        }
        "tree" => {
            let n = row["level"].as_u64().unwrap() as u8;
            assert!(n < 32);
            let left = bytes::<32>(text(row, "left"));
            let right = bytes::<32>(text(row, "right"));
            let bits: Vec<bool> = le(&u16::from(n).to_le_bytes(), 10)
                .chain(le(&left, 255)).chain(le(&right, 255)).collect();
            let combined = MerkleHashOrchard::combine(Level::from(n),
                &MerkleHashOrchard::from_bytes(&left).unwrap(), &MerkleHashOrchard::from_bytes(&right).unwrap());
            let mut out = hash(TREE, &bits);
            out["combined"] = json!(hex::encode(combined.to_bytes()));
            out
        }
        "empty-walk" => {
            let mut node = MerkleHashOrchard::empty_leaf();
            let mut roots = vec![hex::encode(node.to_bytes())];
            for i in 0..32_u8 {
                node = MerkleHashOrchard::combine(Level::from(i), &node, &node);
                assert_eq!(node, MerkleHashOrchard::empty_root(Level::from(i + 1)));
                roots.push(hex::encode(node.to_bytes()));
            }
            json!({"roots": roots})
        }
        "ivk" => {
            let ak = bytes::<32>(text(row, "ak"));
            let nk = bytes::<32>(text(row, "nk"));
            let r = bytes(text(row, "r"));
            let mut fvk = [0; 96];
            fvk[..32].copy_from_slice(&ak);
            fvk[32..64].copy_from_slice(&nk);
            fvk[64..].copy_from_slice(&r);
            let fvk = FullViewingKey::from_bytes(&fvk).unwrap();
            let incoming = fvk.to_ivk(Scope::External).to_bytes();
            let bits: Vec<bool> = le(&ak, 255).chain(le(&nk, 255)).collect();
            let mut out = commit(IVK, &bits, r);
            out["consumer"] = json!(hex::encode(&incoming[32..]));
            out
        }
        "note" => {
            let gd = bytes::<32>(text(row, "gd"));
            let pk = bytes::<32>(text(row, "pk"));
            let rho_bytes = bytes::<32>(text(row, "rho"));
            let psi = bytes::<32>(text(row, "psi"));
            let v: u64 = text(row, "value").parse().unwrap();
            let d = bytes::<11>(text(row, "d"));
            let mut addr = [0; 43];
            addr[..11].copy_from_slice(&d);
            addr[11..].copy_from_slice(&pk);
            let addr = orchard::Address::from_raw_address_bytes(&addr).unwrap();
            let rho = Rho::from_bytes(&rho_bytes).unwrap();
            let rseed = RandomSeed::from_bytes(bytes(text(row, "rseed")), &rho).unwrap();
            let note = Note::from_parts(addr, NoteValue::from_raw(v), rho, rseed, NoteVersion::V2).unwrap();
            let bits: Vec<bool> = le(&gd, 256).chain(le(&pk, 256)).chain(le(&v.to_le_bytes(), 64))
                .chain(le(&rho_bytes, 255)).chain(le(&psi, 255)).collect();
            let mut out = commit(NOTE, &bits, bytes(text(row, "r")));
            out["consumer"] = json!(hex::encode(ExtractedNoteCommitment::from(note.commitment()).to_bytes()));
            let diversify = pallas::Point::hash_to_curve("z.cash:Orchard-gd");
            let g = diversify(&d);
            let g = if bool::from(g.is_identity()) { diversify(&[]) } else { g };
            out["gd"] = json!(hex::encode(g.to_bytes()));
            out
        }
        // Explicit Lean-only model/adapter observations; the pinned native API
        // does not expose a caller-supplied S/Q or impose this domain allowlist.
        "toy" | "unsupported" => return None,
        _ => panic!("unknown observation operation {op}"),
    };
    Some(json!({"id": row["id"], "result": result}))
}

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let requests: Value = serde_json::from_str(&input).unwrap();
    let rows: Vec<_> = requests.as_array().unwrap().iter().filter_map(observe).collect();
    println!("{}", json!(rows));
}
