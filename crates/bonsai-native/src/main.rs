use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::io::{self, BufRead, Read, Write};

const MAX_FRAME: usize = 32 * 1024 * 1024;

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

fn bytes(v: &Value, name: &str) -> Result<Vec<u8>> {
    let s = v.get(name).and_then(Value::as_str).ok_or("missing hex field")?;
    if !s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
        return Err("hex must be lowercase".into());
    }
    Ok(hex::decode(s)?)
}

fn verify_request(v: Value) -> Result<Value> {
    if !v.is_object() || !v.get("binding").is_some_and(Value::is_object) {
        return Err("request must contain object binding".into());
    }
    let op = v.get("operation").and_then(Value::as_str).ok_or("missing operation")?;
    match op {
        "verify" => {
            let key = bytes(&v, "key")?;
            let message = bytes(&v, "message")?;
            let context = bytes(&v, "context")?;
            let signature = bytes(&v, "signature")?;
            let accepted = zpq_blake2_160::verify(&key, &message, &context, &signature);
            Ok(json!({"request":v,"accepted":accepted}))
        }
        "sha256" | "hash256" => {
            let input = bytes(&v, "input")?;
            let hash = Sha256::digest(&input);
            let out = if op == "hash256" { Sha256::digest(hash) } else { hash };
            Ok(json!({"request":v,"output":hex::encode(out)}))
        }
        _ => Err("unknown operation".into()),
    }
}

#[cfg(feature = "fixture-factory")]
fn fixture(v: Value, cache: &mut std::collections::HashMap<u8, zpq_blake2_160::SigningKey>) -> Result<Value> {
    use zpq_blake2_160::{KeyMode, SigningKey};
    let seed: u8 = v.get("seed").and_then(Value::as_u64).ok_or("missing seed")?.try_into()?;
    let message = bytes(&v, "message")?;
    let context = bytes(&v, "context")?;
    let key = cache.entry(seed).or_insert_with(|| SigningKey::from_seed(KeyMode::Regular, [seed; 40], [seed.wrapping_add(1); 20]));
    let signature = key.sign(&message, &context)?;
    Ok(json!({"key":hex::encode(key.public_key()),"signature":hex::encode(signature)}))
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let fixture_mode = args == ["fixture"];
    if !args.is_empty() && !fixture_mode { return Err("unknown arguments".into()); }
    #[cfg(not(feature = "fixture-factory"))]
    if fixture_mode { return Err("fixture-factory feature not enabled".into()); }
    #[cfg(feature = "fixture-factory")]
    let mut cache = std::collections::HashMap::new();
    let stdin = io::stdin();
    let mut input = stdin.lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    loop {
        let mut line = Vec::new();
        let n = input.by_ref().take((MAX_FRAME + 1) as u64).read_until(b'\n', &mut line)?;
        if n == 0 { break; }
        if line.len() > MAX_FRAME || line.last() != Some(&b'\n') { return Err("invalid or oversized frame".into()); }
        let v: Value = serde_json::from_slice(&line)?;
        let reply = if fixture_mode {
            #[cfg(feature = "fixture-factory")]
            { fixture(v, &mut cache)? }
            #[cfg(not(feature = "fixture-factory"))]
            { unreachable!() }
        } else { verify_request(v)? };
        serde_json::to_writer(&mut output, &reply)?;
        output.write_all(b"\n")?;
        output.flush()?;
    }
    Ok(())
}
