//! Persistent, bounded primitive-only Script and signing-digest transport.
use std::{ffi::OsString, io::{self, BufRead, Read}};
use serde::{Deserialize, Serialize};
use serde_json::{value::RawValue, Value};
use sha2::{Digest, Sha256};
use sha1::Sha1;
use ripemd::Ripemd160;
use secp256k1::{ecdsa::{self, Signature}, Message, PublicKey};

use super::write_frame;

const MAX_FRAME: usize = 40 * 1024 * 1024;
const MAX_INPUT: usize = 16 * 1024 * 1024;
const MAX_STREAM_CHUNK: usize = 1024 * 1024;
const MAX_BATCH: usize = 1024;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Request {
    Blake { identity: Value, personalization: String, input: String,
        offset: Option<u64>, last: Option<bool> },
    Event { #[serde(rename = "context")] _context: Value, event: Event },
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Event {
    Hash { phase: String, program: String, pc: u64, opcode: u64, ordinal: u64,
        algorithm: String, input: String, output: String },
    Verify { phase: String, program: String, pc: u64, opcode: u64, ordinal: u64,
        #[serde(rename = "signatureIndex")] signature_index: u64,
        #[serde(rename = "keyIndex")] key_index: u64,
        operand: String, key: String, der: String, tag: u8, digest: String, result: bool },
}

#[derive(Serialize)]
struct Reply<'a> { request: &'a RawValue, result: Value }

fn bytes(s: &str, max: usize) -> Result<Vec<u8>, String> {
    if s.len() > max * 2 || s.len() % 2 != 0 || !s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
        return Err("invalid or oversized lowercase hex".into());
    }
    hex::decode(s).map_err(|e| e.to_string())
}
fn site(phase: &str, program: &str, pc: u64, opcode: u64, ordinal: u64) -> Result<(), String> {
    if !matches!(phase, "unlock" | "lock" | "redeem") || opcode > 255 || pc > u32::MAX as u64 || ordinal > u32::MAX as u64 {
        return Err("invalid site".into());
    }
    bytes(program, 10_000)?;
    Ok(())
}
struct BlakeStream {
    identity: Value,
    personalization: [u8; 16],
    next: u64,
    hash: blake2b_simd::State,
}

fn compute(raw: &RawValue, stream: &mut Option<BlakeStream>, singleton: bool) -> Result<Value, String> {
    let request: Request = serde_json::from_str(raw.get()).map_err(|e| e.to_string())?;
    match request {
        Request::Blake { identity, personalization, input, offset, last } => {
            if !identity.is_object() { return Err("invalid identity".into()); }
            let person: [u8; 16] = bytes(&personalization, 16)?.try_into()
                .map_err(|_| "invalid personalization width")?;
            let digest = match (offset, last) {
                (None, None) if stream.is_none() => {
                    let input = bytes(&input, MAX_INPUT)?;
                    blake2b_simd::Params::new().hash_length(32).personal(&person).hash(&input)
                }
                (Some(offset), Some(last)) if singleton => {
                    let input = bytes(&input, MAX_STREAM_CHUNK)?;
                    if input.is_empty() { return Err("empty BLAKE stream piece".into()); }
                    let mut state = match stream.take() {
                        None if offset == 0 => BlakeStream { identity, personalization: person, next: 0,
                            hash: blake2b_simd::Params::new().hash_length(32).personal(&person).to_state() },
                        Some(state) if offset != 0 && state.next == offset && state.identity == identity
                            && state.personalization == person => state,
                        _ => return Err("BLAKE stream association".into()),
                    };
                    state.next = offset.checked_add(input.len() as u64).ok_or("BLAKE stream extent")?;
                    state.hash.update(&input);
                    if !last {
                        *stream = Some(state);
                        return Ok(Value::Null);
                    }
                    state.hash.finalize()
                }
                _ => return Err("BLAKE stream frame".into()),
            };
            Ok(Value::String(hex::encode(digest.as_bytes())))
        }
        Request::Event { _context: _, event } => {
            if stream.is_some() { return Err("interrupted BLAKE stream".into()); }
            match event {
                Event::Hash { phase, program, pc, opcode, ordinal, algorithm, input, output } => {
                    site(&phase, &program, pc, opcode, ordinal)?;
                    if !output.is_empty() { return Err("hash output must be empty".into()); }
                    let input = bytes(&input, MAX_INPUT)?;
                    let digest = match algorithm.as_str() {
                        "ripemd160" => Ripemd160::digest(&input).to_vec(),
                        "sha1" => Sha1::digest(&input).to_vec(),
                        "sha256" => Sha256::digest(&input).to_vec(),
                        "hash160" => Ripemd160::digest(Sha256::digest(&input)).to_vec(),
                        "hash256" => Sha256::digest(Sha256::digest(&input)).to_vec(),
                        _ => return Err("unknown hash algorithm".into()),
                    };
                    Ok(Value::String(hex::encode(digest)))
                }
                Event::Verify { phase, program, pc, opcode, ordinal, signature_index, key_index, operand, key, der, tag, digest, result } => {
                    site(&phase, &program, pc, opcode, ordinal)?;
                    if result || signature_index > u32::MAX as u64 || key_index > u32::MAX as u64 { return Err("invalid verify request".into()); }
                    let operand = bytes(&operand, 520)?;
                    let key = bytes(&key, 520)?;
                    let der = bytes(&der, 520)?;
                    let digest = bytes(&digest, 32)?;
                    if digest.len() != 32 || operand.len() != der.len() + 1 || operand[..der.len()] != der || operand[der.len()] != tag {
                        return Err("invalid verify association".into());
                    }
                    // OpenSSL accepts hybrid points only when their prefix agrees with Y.
                    let mut parsed_key = key;
                    let hybrid_ok = if parsed_key.len() == 65 && matches!(parsed_key[0], 6 | 7) {
                        let ok = parsed_key[0] & 1 == parsed_key[64] & 1;
                        parsed_key[0] = 4;
                        ok
                    } else { true };
                    let verified = match (PublicKey::from_slice(&parsed_key), Signature::from_der(&der)) {
                        (Ok(key), Ok(mut signature)) if hybrid_ok => {
                            signature.normalize_s();
                            let message = Message::from_digest(digest.try_into().map_err(|_| "digest width")?);
                            ecdsa::verify(&signature, message, &key).is_ok()
                        }
                        _ => false,
                    };
                    Ok(Value::Bool(verified))
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use secp256k1::SecretKey;

    fn evaluate(value: Value) -> Result<Value, String> {
        let raw = serde_json::value::to_raw_value(&value).unwrap();
        compute(&raw, &mut None, true)
    }

    fn hash_request(algorithm: &str) -> Value {
        json!({"kind":"event","context":{"occurrence":7},"event":{
            "kind":"hash","phase":"lock","program":"a8","pc":0,"opcode":168,"ordinal":0,
            "algorithm":algorithm,"input":"616263","output":""}})
    }

    #[test]
    fn known_hashes_and_blake() {
        for (algorithm, expected) in [
            ("sha1", "a9993e364706816aba3e25717850c26c9cd0d89d"),
            ("sha256", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
            ("ripemd160", "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"),
            ("hash160", "bb1be98c142444d7a56aa3981c3942a978e4dc33"),
            ("hash256", "4f8b42c22dd3729b519ba6f68d2da7cc5b2d606d05daed5ad5128cc03e6c6358"),
        ] {
            assert_eq!(evaluate(hash_request(algorithm)).unwrap(), expected);
        }
        let blake = json!({"kind":"blake","identity":{"job":1},
            "personalization":"00000000000000000000000000000000","input":""});
        assert_eq!(evaluate(blake).unwrap(), "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8");
        let mut bad = hash_request("sha256");
        bad["event"]["output"] = json!("00");
        assert!(evaluate(bad).is_err());
    }

    #[test]
    fn incremental_blake_checks_identity_and_order() {
        let personalization = *b"ZTxTrScriptsHash";
        let piece = |job, offset, input, last, personalization: [u8; 16]| {
            serde_json::value::to_raw_value(&json!({
                "kind": "blake", "identity": {"job": job, "stage": "v5ScriptPubKeys"},
                "personalization": hex::encode(personalization), "input": input,
                "offset": offset, "last": last,
            })).unwrap()
        };
        let first = piece(42, 0, "6162", false, personalization);
        let last = piece(42, 2, "63", true, personalization);
        let digest = blake2b_simd::Params::new().hash_length(32).personal(&personalization).hash(b"abc");
        let mut state = None;
        assert!(compute(&first, &mut state, false).is_err());
        assert!(compute(&last, &mut state, true).is_err());
        for wrong in [
            piece(43, 2, "63", true, personalization),
            piece(42, 1, "63", true, personalization),
            piece(42, 2, "63", true, [0; 16]),
        ] {
            assert!(compute(&first, &mut state, true).unwrap().is_null());
            assert!(compute(&wrong, &mut state, true).is_err());
        }
        assert!(compute(&first, &mut state, true).unwrap().is_null());
        assert_eq!(compute(&last, &mut state, true).unwrap(), hex::encode(digest.as_bytes()));
        assert!(compute(&last, &mut state, true).is_err());
    }

    #[test]
    fn genuine_high_s_and_hybrid_keys() {
        let secret = SecretKey::from_secret_bytes([1; 32]).unwrap();
        let digest = [42; 32];
        let signature = ecdsa::sign(Message::from_digest(digest), &secret);
        let mut compact = signature.serialize_compact();
        let order = hex::decode("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141").unwrap();
        let mut borrow = 0i16;
        for i in (0..32).rev() {
            let n = order[i] as i16 - compact[32 + i] as i16 - borrow;
            compact[32 + i] = n as u8;
            borrow = (n < 0) as i16;
        }
        let high = Signature::from_compact(&compact).unwrap().serialize_der();
        let der = high.as_ref();
        let mut operand = der.to_vec();
        operand.push(1);
        let mut key = PublicKey::from_secret_key(&secret).serialize_uncompressed();
        key[0] = 6 | (key[64] & 1);
        let mut request = json!({"kind":"event","context":null,"event":{
            "kind":"verify","phase":"lock","program":"ac","pc":0,"opcode":172,"ordinal":0,
            "signatureIndex":0,"keyIndex":0,"operand":hex::encode(&operand),"key":hex::encode(key),
            "der":hex::encode(der),"tag":1,"digest":hex::encode(digest),"result":false}});
        assert_eq!(evaluate(request.clone()).unwrap(), true);
        key[0] ^= 1;
        request["event"]["key"] = json!(hex::encode(key));
        assert_eq!(evaluate(request.clone()).unwrap(), false);
        request["event"]["digest"] = json!("00");
        assert!(evaluate(request).is_err());
    }
}

pub(super) fn run_lines(arguments: &[OsString]) -> Result<(), String> {
    if !arguments.is_empty() { return Err("--script-primitive-lines takes no arguments".into()); }
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut line = Vec::new();
    let mut stream = None;
    loop {
        line.clear();
        let n = (&mut input).take((MAX_FRAME + 1) as u64).read_until(b'\n', &mut line).map_err(|e| e.to_string())?;
        if n == 0 {
            return if stream.is_none() { Ok(()) } else { Err("truncated BLAKE stream".into()) };
        }
        if n > MAX_FRAME || line.last() != Some(&b'\n') { return Err("script primitive frame limit or truncation".into()); }
        let requests: Vec<&RawValue> = serde_json::from_slice(&line).map_err(|e| e.to_string())?;
        if requests.is_empty() || requests.len() > MAX_BATCH { return Err("script primitive batch limit".into()); }
        let singleton = requests.len() == 1;
        let replies: Vec<_> = requests.into_iter().map(|request| {
            Ok(Reply { request, result: compute(request, &mut stream, singleton)? })
        }).collect::<Result<_, String>>()?;
        write_frame(&mut output, replies)?;
    }
}
