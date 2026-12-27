use ff::PrimeField;
use group::{cofactor::CofactorGroup, Group, GroupEncoding};
use sapling_crypto::{constants as c, group_hash::group_hash, value::{CommitmentSum, ValueCommitment}};
use serde_json::{json, Value};
use std::io::{self, BufRead};

fn point(p: jubjub::ExtendedPoint) -> Value {
    let a = jubjub::AffinePoint::from(p);
    json!({"encoding": hex::encode(a.to_bytes()), "u": hex::encode(a.get_u().to_repr()),
        "v": hex::encode(a.get_v().to_repr())})
}

fn subgroup(p: jubjub::SubgroupPoint) -> Value {
    point(p.into())
}

fn fixed(name: &str) -> jubjub::SubgroupPoint {
    match name {
        "value" => c::VALUE_COMMITMENT_VALUE_GENERATOR,
        "randomness" => c::VALUE_COMMITMENT_RANDOMNESS_GENERATOR,
        "spend" => c::SPENDING_KEY_GENERATOR,
        "proving" => c::PROOF_GENERATION_KEY_GENERATOR,
        "position" => c::NULLIFIER_POSITION_GENERATOR,
        "note" => c::NOTE_COMMITMENT_RANDOMNESS_GENERATOR,
        _ => c::PEDERSEN_HASH_GENERATORS[name.strip_prefix("segment-").unwrap().parse::<usize>().unwrap() - 1],
    }
}

fn bytes(q: &Value, k: &str) -> Vec<u8> {
    hex::decode(q[k].as_str().unwrap()).unwrap()
}

fn inspect_digest(digest: &[u8; 32]) -> (Value, Value, Value) {
    match Option::<jubjub::ExtendedPoint>::from(jubjub::ExtendedPoint::from_bytes(digest)) {
        None => (Value::Null, Value::Null, Value::Null),
        Some(p) => {
            let q = p.clear_cofactor();
            (point(p), subgroup(q), if bool::from(q.is_identity()) { Value::Null } else { subgroup(q) })
        }
    }
}

fn attempt(domain: &[u8], tag: &[u8]) -> Value {
    // The returned result is from the unmodified public GroupHash. These other
    // fields are separate SDK BLAKE/codec probes, not private internal trace output.
    let called = group_hash(tag, domain).map(subgroup);
    let input = [c::GH_FIRST_BLOCK.as_slice(), tag].concat();
    let digest = blake2s_simd::Params::new().hash_length(32).personal(domain).hash(&input);
    let (decoded, cleared, component) = inspect_digest(digest.as_array());
    assert_eq!(json!(called), component);
    json!({"tag": hex::encode(tag), "input": hex::encode(input), "digest": hex::encode(digest.as_bytes()),
        "decoded": decoded, "cleared": cleared, "result": called})
}

fn auth<T: redjubjub::SigType>(key: [u8; 32], msg: &[u8], sig: [u8; 64]) -> bool {
    redjubjub::VerificationKey::<T>::try_from(key)
        .and_then(|vk| vk.verify(msg, &sig.into())).is_ok()
}

fn binding(q: &Value) -> Value {
    let cv = |v: &Value| {
        let raw: [u8; 32] = hex::decode(v.as_str().unwrap()).unwrap().try_into().unwrap();
        ValueCommitment::from_bytes_not_small_order(&raw).unwrap()
    };
    let spends: Vec<_> = q["spends"].as_array().unwrap().iter().map(cv).collect();
    let outputs: Vec<_> = q["outputs"].as_array().unwrap().iter().map(cv).collect();
    let balance = q["balance"].as_i64().unwrap();
    let msg = bytes(q, "message");
    let rk = bytes(q, "rk").try_into().unwrap();
    let spend = bytes(q, "spendSig").try_into().unwrap();
    let binding = bytes(q, "bindingSig").try_into().unwrap();
    let ss: CommitmentSum = spends.iter().sum();
    let key = |n, b| <[u8; 32]>::from((ss - outputs[..n].iter().sum::<CommitmentSum>()).into_bvk(b));
    let actual = key(outputs.len(), balance);
    let omitted = key(outputs.len() - 1, balance);
    let sign = key(outputs.len(), -balance);
    let sum = spends.iter().fold(jubjub::ExtendedPoint::identity(), |s, p| s + p.as_inner());
    let difference = outputs.iter().fold(sum, |s, p| s - p.as_inner());
    let magnitude = jubjub::Scalar::from(balance.unsigned_abs());
    let signed = if balance < 0 { -magnitude } else { magnitude };
    let wrong_value = (difference - c::VALUE_COMMITMENT_RANDOMNESS_GENERATOR * signed).to_bytes();
    json!({"original": q, "key": hex::encode(actual), "omittedKey": hex::encode(omitted),
        "signKey": hex::encode(sign), "spend": auth::<redjubjub::SpendAuth>(rk, &msg, spend),
        "binding": auth::<redjubjub::Binding>(actual, &msg, binding),
        "wrongSpendRole": auth::<redjubjub::Binding>(rk, &msg, spend),
        "wrongBindingRole": auth::<redjubjub::SpendAuth>(actual, &msg, binding),
        "omittedOutput": auth::<redjubjub::Binding>(omitted, &msg, binding),
        "wrongSign": auth::<redjubjub::Binding>(sign, &msg, binding),
        "wrongValueKey": hex::encode(wrong_value),
        "wrongValueBase": auth::<redjubjub::Binding>(wrong_value, &msg, binding)})
}

fn observe(q: &Value) -> Value {
    match q["op"].as_str().unwrap() {
        "digest" => {
            let d = bytes(q, "digest");
            let (decoded, cleared, result) = inspect_digest(&d.try_into().unwrap());
            json!({"original": q, "decoded": decoded, "cleared": cleared, "result": result})
        }
        "binding" => binding(q),
        "hash" | "find" => {
            let domain = bytes(q, "domain");
            let msg = bytes(q, "message");
            if domain.len() != 8 {
                // The SDK assertion is not a mathematical GroupHash refusal.
                return json!({"original": q, "admission": "observer-width"});
            }
            let mut attempts = Vec::new();
            let mut counter = None;
            if q["op"] == "hash" {
                attempts.push(attempt(&domain, &msg));
            } else {
                let mut tag = msg.clone();
                tag.push(0);
                for i in 0..=u8::MAX {
                    tag[msg.len()] = i;
                    let row = attempt(&domain, &tag);
                    let success = !row["result"].is_null();
                    attempts.push(row);
                    if success {
                        counter = Some(i);
                        break;
                    }
                }
            }
            let result = &attempts.last().unwrap()["result"];
            let literal = q["fixed"].as_str().map(|name| subgroup(fixed(name)));
            let row = json!({"original": q, "beacon": hex::encode(c::GH_FIRST_BLOCK), "attempts": attempts,
                "counter": counter, "result": result, "fixed": literal});
            #[cfg(feature = "sdk-search")]
            let row = if q["fixed"].is_string() {
                let mut row = row;
                row["sdkFind"] = subgroup(c::observe_find_group_hash(&msg, domain.as_slice().try_into().unwrap()));
                row
            } else {
                row
            };
            row
        }
        _ => panic!("unknown observation operation"),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        println!("{}", observe(&serde_json::from_str(&line?)?));
    }
    Ok(())
}
