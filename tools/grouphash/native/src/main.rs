use ff::PrimeField;
use group::GroupEncoding;
use num_bigint::BigUint;
use orchard::constants::{fixed_bases as bases, sinsemilla as q};
use pasta_curves::{arithmetic::CurveAffine, pallas};
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};

#[cfg(feature = "sdk-tap")]
use pasta_curves::grouphash_observe as tap;
#[cfg(not(feature = "sdk-tap"))]
use {
    orchard::{primitives::redpallas, value::{NoteValue, ValueCommitment, ValueCommitTrapdoor}},
    pasta_curves::arithmetic::CurveExt,
    sinsemilla::{CommitDomain, HashDomain},
};

type F = pallas::Base;

fn decimal(f: F) -> String {
    BigUint::from_bytes_le(f.to_repr().as_ref()).to_str_radix(10)
}

fn generator(name: &str) -> (F, F) {
    if let Some(i) = name.strip_prefix("s-") {
        return sinsemilla::SINSEMILLA_S[i.parse::<usize>().unwrap()];
    }
    let (x, y) = match name {
        "value" => bases::value_commit_v::GENERATOR,
        "randomness" => bases::value_commit_r::GENERATOR,
        "spend-auth" => bases::spend_auth_g::GENERATOR,
        "nullifier" => bases::nullifier_k::GENERATOR,
        "note-r" => bases::note_commit_r::GENERATOR,
        "ivk-r" => bases::commit_ivk_r::GENERATOR,
        "merkle-q" => q::Q_MERKLE_CRH,
        "note-q" => q::Q_NOTE_COMMITMENT_M_GENERATOR,
        "ivk-q" => q::Q_COMMIT_IVK_M_GENERATOR,
        _ => panic!("unknown fixed generator: {name}"),
    };
    (F::from_repr(x).unwrap(), F::from_repr(y).unwrap())
}

fn encode(p: pallas::Point) -> String {
    hex::encode(p.to_bytes())
}

#[cfg(feature = "sdk-tap")]
fn field(s: &Value) -> F {
    let n = BigUint::parse_bytes(s.as_str().unwrap().as_bytes(), 10).unwrap().to_bytes_le();
    let mut repr = [0; 32];
    repr[..n.len()].copy_from_slice(&n);
    F::from_repr(repr).unwrap()
}

#[cfg(feature = "sdk-tap")]
fn input_point(p: &Value) -> Option<(F, F)> {
    (!p.is_null()).then(|| (field(&p[0]), field(&p[1])))
}

#[cfg(feature = "sdk-tap")]
fn coordinates((x, y): (F, F)) -> [String; 2] {
    [decimal(x), decimal(y)]
}

#[cfg(not(feature = "sdk-tap"))]
fn public_fixed(name: &str, mut literal: Value) -> Value {
    let mut one = [0; 32];
    one[0] = 1;
    let zero = [0; 32];
    let no_message = std::iter::empty::<bool>;

    if matches!(name, "value" | "randomness") {
        let (value, trapdoor) = if name == "value" { (1, zero) } else { (0, one) };
        let cv = ValueCommitment::derive(
            NoteValue::from_raw(value) - NoteValue::ZERO,
            ValueCommitTrapdoor::from_bytes(trapdoor).unwrap(),
        );
        literal["orchardValueEncoding"] = json!(hex::encode(cv.to_bytes()));
    }
    let role: Option<[u8; 32]> = match name {
        "randomness" => {
            let key = redpallas::SigningKey::<redpallas::Binding>::try_from(one).unwrap();
            Some(redpallas::VerificationKey::from(&key).into())
        }
        "spend-auth" => {
            let key = redpallas::SigningKey::<redpallas::SpendAuth>::try_from(one).unwrap();
            Some(redpallas::VerificationKey::from(&key).into())
        }
        _ => None,
    };
    if let Some(role) = role {
        literal["orchardRoleEncoding"] = json!(hex::encode(role));
    }
    let commitment_domain = match name {
        "note-r" | "note-q" => Some(bases::NOTE_COMMITMENT_PERSONALIZATION),
        "ivk-r" | "ivk-q" => Some(bases::COMMIT_IVK_PERSONALIZATION),
        _ => None,
    };
    if let Some(label) = commitment_domain {
        let d = CommitDomain::new(label);
        let q = d.commit(no_message(), &pallas::Scalar::zero()).unwrap();
        let base = if name.ends_with("-r") {
            d.commit(no_message(), &pallas::Scalar::one()).unwrap() - q
        } else {
            q
        };
        literal["sinsemillaEncoding"] = json!(encode(base));
    } else if name == "merkle-q" {
        let d = HashDomain::new(q::MERKLE_CRH_PERSONALIZATION);
        literal["sinsemillaEncoding"] = json!(encode(d.hash_to_point(no_message()).unwrap()));
    }
    literal
}

fn handle(req: Value) -> Value {
    match req["op"].as_str().unwrap() {
        "fixed" => {
            let name = req["name"].as_str().unwrap();
            let (x, y) = generator(name);
            let p = pallas::Affine::from_xy(x, y).unwrap();
            let literal = json!({"encoding": hex::encode(p.to_bytes()), "coordinates": [decimal(x), decimal(y)]});
            #[cfg(feature = "sdk-tap")]
            return literal;
            #[cfg(not(feature = "sdk-tap"))]
            return public_fixed(name, literal);
        }
        "hash" => {
            let domain = hex::decode(req["domain"].as_str().unwrap()).unwrap();
            let message = hex::decode(req["message"].as_str().unwrap()).unwrap();
            if domain.len() > 227 {
                return json!({"error": "domain"});
            }
            #[cfg(not(feature = "sdk-tap"))]
            {
                let domain = std::str::from_utf8(&domain).expect("public Pasta domain is UTF-8");
                json!({"encoding": encode(pallas::Point::hash_to_curve(domain)(&message))})
            }
            #[cfg(feature = "sdk-tap")]
            {
                let t = tap::trace(&domain, &message);
                json!({
                    "dst": hex::encode(t.dst), "b0": hex::encode(t.expanded[0]),
                    "b1": hex::encode(t.expanded[1]), "b2": hex::encode(t.expanded[2]),
                    "u0": decimal(t.fields[0]), "u1": decimal(t.fields[1]),
                    "q0": coordinates(t.mapped[0]), "q1": coordinates(t.mapped[1]),
                    "encoding": encode(t.point),
                })
            }
        }
        #[cfg(feature = "sdk-tap")]
        "map" => json!({"q": coordinates(tap::map(&field(&req["u"])))}),
        #[cfg(feature = "sdk-tap")]
        "combine" => {
            let (before, after) = tap::combine(input_point(&req["q0"]), input_point(&req["q1"]));
            json!({"encoding": encode(before), "reorderedEncoding": encode(after)})
        }
        other => panic!("unexpected request operation: {other}"),
    }
}

fn main() -> io::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let req: Value = serde_json::from_str(&line?).expect("valid JSONL request");
        serde_json::to_writer(&mut out, &handle(req))?;
        writeln!(out)?;
        out.flush()?;
    }
    Ok(())
}
