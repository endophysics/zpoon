use std::io::{self, BufRead};

// The protocol of this probe keeps arbitrary messages and the exact fixed
// role explicit. A width error is rejected before the SDK operation.
fn verify<T: redjubjub::SigType>(key: &[u8], message: &[u8], sig: &[u8]) -> &'static str {
    let (Ok(key), Ok(sig)): (Result<[u8; 32], _>, Result<[u8; 64], _>) = (key.try_into(), sig.try_into()) else {
        return "width";
    };
    let Ok(vk) = redjubjub::VerificationKey::<T>::try_from(key) else {
        return "key";
    };
    if vk.verify(message, &redjubjub::Signature::<T>::from(sig)).is_ok() { "ok" } else { "invalid" }
}

fn decode(raw: &[u8], legacy: bool) -> String {
    let Ok(raw) = raw.try_into() else { return "width".into() };
    let p = if legacy {
        jubjub::AffinePoint::from_bytes_pre_zip216_compatibility(raw)
    } else {
        jubjub::AffinePoint::from_bytes(raw)
    };
    match Option::<jubjub::AffinePoint>::from(p) {
        None => "invalid".into(),
        Some(p) => format!("{}:{}:{}", hex::encode(p.to_bytes()), bool::from(p.is_small_order()), bool::from(p.is_torsion_free())),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let columns: Vec<_> = line.split('\t').collect();
        let outcome = match columns.as_slice() {
            [_, "spend", key, message, sig] => verify::<redjubjub::SpendAuth>(
                &hex::decode(key)?, &hex::decode(message)?, &hex::decode(sig)?).into(),
            [_, "binding", key, message, sig] => verify::<redjubjub::Binding>(
                &hex::decode(key)?, &hex::decode(message)?, &hex::decode(sig)?).into(),
            [_, "decode", raw] => decode(&hex::decode(raw)?, false),
            [_, "pre-zip216", raw] => decode(&hex::decode(raw)?, true),
            [_, "hstar", r, key, message] => {
                let mut h = blake2b_simd::Params::new().hash_length(64).personal(b"Zcash_RedJubjubH").to_state();
                h.update(&hex::decode(r)?).update(&hex::decode(key)?).update(&hex::decode(message)?);
                hex::encode(h.finalize().as_bytes())
            }
            _ => return Err("invalid RedJubjub observation row".into()),
        };
        println!("{line}\t{outcome}");
    }
    Ok(())
}
