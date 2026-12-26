use std::io::{self, BufRead};

// Identify the actual monomorphization, not the requested role. Only a
// verify row denotes an SDK signature call; the two gates consume less.
fn verify<T: redjubjub::SigType>(key: &[u8], message: &[u8], sig: &[u8]) -> String {
    let role = std::any::type_name::<T>();
    let (Ok(key), Ok(sig)): (Result<[u8; 32], _>, Result<[u8; 64], _>) =
        (key.try_into(), sig.try_into())
    else {
        return format!("width\t{role}\t{}\t{}", key.len(), sig.len());
    };
    let Ok(vk) = redjubjub::VerificationKey::<T>::try_from(key) else {
        return format!("try_from\t{role}\t{}\tinvalid", hex::encode(key));
    };
    let signature = redjubjub::Signature::<T>::from(sig);
    let result = vk.verify(message, &signature);
    format!(
        "verify\t{role}\t{}\t{}\t{}\t{}",
        hex::encode(<[u8; 32]>::from(vk)),
        hex::encode(message),
        hex::encode(<[u8; 64]>::from(signature)),
        if result.is_ok() { "ok" } else { "invalid" }
    )
}

fn decode(raw: &[u8], legacy: bool) -> String {
    let Ok(raw) = raw.try_into() else {
        return format!("width\tpoint\t{}", raw.len());
    };
    let p = if legacy {
        jubjub::AffinePoint::from_bytes_pre_zip216_compatibility(raw)
    } else {
        jubjub::AffinePoint::from_bytes(raw)
    };
    let operation = if legacy { "pre-zip216" } else { "decode" };
    let result = match Option::<jubjub::AffinePoint>::from(p) {
        None => "invalid".into(),
        Some(p) => format!(
            "{}:{}:{}",
            hex::encode(p.to_bytes()),
            bool::from(p.is_small_order()),
            bool::from(p.is_torsion_free())
        ),
    };
    format!("{operation}\t{}\t{result}", hex::encode(raw))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let columns: Vec<_> = line.split('\t').collect();
        let outcome = match columns.as_slice() {
            [_, "spend", key, message, sig] => verify::<redjubjub::SpendAuth>(
                &hex::decode(key)?,
                &hex::decode(message)?,
                &hex::decode(sig)?,
            ),
            [_, "binding", key, message, sig] => verify::<redjubjub::Binding>(
                &hex::decode(key)?,
                &hex::decode(message)?,
                &hex::decode(sig)?,
            ),
            [_, "decode", raw] => decode(&hex::decode(raw)?, false),
            [_, "pre-zip216", raw] => decode(&hex::decode(raw)?, true),
            [_, "hstar", r, key, message] => {
                // A separate hash observation, not an internal trace of verify.
                let input = [hex::decode(r)?, hex::decode(key)?, hex::decode(message)?].concat();
                let digest = blake2b_simd::Params::new()
                    .hash_length(64)
                    .personal(b"Zcash_RedJubjubH")
                    .hash(&input);
                format!("blake2b_simd\tZcash_RedJubjubH\t{}\t{}", hex::encode(input), digest.to_hex())
            }
            _ => return Err("invalid RedJubjub observation row".into()),
        };
        println!("{}\t{outcome}", columns[0]);
    }
    Ok(())
}
