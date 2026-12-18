use std::{
    collections::HashMap,
    sync::{LazyLock, Mutex},
};

use orchard::{
    builder::{Builder, BundleType, InProgress, Unauthorized},
    bundle::{Bundle, BundleVersion, Flags},
    circuit::{OrchardCircuitVersion, ProvingKey},
    keys::{FullViewingKey, Scope, SpendingKey},
    value::NoteValue,
    Anchor, Proof,
};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use serde_json::{json, Value};

use crate::types::{bytes, Result};

type Proven = Bundle<InProgress<Proof, Unauthorized>, i64>;
static PK: LazyLock<ProvingKey> =
    LazyLock::new(|| ProvingKey::build(OrchardCircuitVersion::PostNu6_3));
static CACHE: LazyLock<Mutex<HashMap<&'static str, Proven>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

fn compact(out: &mut Vec<u8>, n: usize) {
    if n < 253 {
        out.push(n as u8);
    } else if n <= u16::MAX as usize {
        out.push(253);
        out.extend_from_slice(&(n as u16).to_le_bytes());
    } else {
        out.push(254);
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }
}

fn create(name: &str) -> Result<Proven> {
    let (version, flags, kind, seed) = match name {
        "orchard" => (
            BundleVersion::orchard_v3(),
            Flags::CROSS_ADDRESS_DISABLED,
            BundleType::Transactional {
                bundle_required: true,
                pad_to_minimum: Some(2),
            },
            31,
        ),
        "ironwood" => (
            BundleVersion::ironwood_v3(),
            Flags::ENABLED,
            BundleType::Transactional {
                bundle_required: true,
                pad_to_minimum: Some(2),
            },
            32,
        ),
        "coinbase" => (
            BundleVersion::ironwood_v3(),
            Flags::SPENDS_DISABLED,
            BundleType::Coinbase,
            33,
        ),
        _ => return Err("unknown protocol fixture".into()),
    };
    let mut rng = ChaCha20Rng::from_seed([seed; 32]);
    let mut builder = Builder::new(kind, version, flags, Anchor::empty_tree())
        .map_err(|e| format!("fixture builder: {e:?}"))?;
    if name == "coinbase" {
        let key = Option::<SpendingKey>::from(SpendingKey::from_bytes([0x42; 32]))
            .ok_or("invalid deterministic fixture spending key")?;
        let recipient = FullViewingKey::from(&key).address_at(0u32, Scope::External);
        for value in [5, 0] {
            builder
                .add_output(None, recipient, NoteValue::from_raw(value), [0; 512])
                .map_err(|e| format!("fixture output: {e:?}"))?;
        }
    }
    let (bundle, _) = builder
        .build::<i64>(&mut rng)
        .map_err(|e| format!("fixture build: {e:?}"))?
        .ok_or("fixture builder returned empty bundle")?;
    bundle
        .create_proof(&PK, &mut rng)
        .map_err(|e| format!("fixture proof: {e:?}"))
}

pub fn fixture(name: &str, messages: &[String]) -> Result<Value> {
    let name = match name {
        "orchard" => "orchard",
        "ironwood" => "ironwood",
        "coinbase" => "coinbase",
        _ => return Err("unknown protocol fixture".into()),
    };
    let mut cache = CACHE.lock().map_err(|_| "fixture cache poisoned")?;
    if !cache.contains_key(name) {
        cache.insert(name, create(name)?);
    }
    let bundle = cache.get(name).ok_or("fixture cache failure")?;
    let count = bundle.actions().len();
    if !messages.is_empty() && messages.len() != count + 1 {
        return Err("wrong protocol fixture message count".into());
    }
    let messages: Vec<[u8; 32]> = messages.iter().map(|m| bytes(m)).collect::<Result<_>>()?;
    // SDK signing consumes one common message. Clone the same proven bundle for each
    // site and retain only the signature for that site's own message.
    let base = bundle
        .clone()
        .apply_signatures(ChaCha20Rng::from_seed([41; 32]), [0; 32], &[])
        .map_err(|e| format!("fixture authorization: {e:?}"))?;
    let mut effect = Vec::new();
    compact(&mut effect, count);
    for action in base.actions().iter() {
        let encrypted = action.encrypted_note();
        effect.extend_from_slice(&action.cv_net().to_bytes());
        effect.extend_from_slice(&action.nullifier().to_bytes());
        effect.extend_from_slice(&<[u8; 32]>::from(action.rk()));
        effect.extend_from_slice(&action.cmx().to_bytes());
        effect.extend_from_slice(&encrypted.epk_bytes);
        effect.extend_from_slice(&encrypted.enc_ciphertext.0);
        effect.extend_from_slice(&encrypted.out_ciphertext);
    }
    effect.push(base.flag_byte());
    let mut auth = Vec::new();
    auth.extend_from_slice(&base.anchor().to_bytes());
    let proof = base.authorization().proof().as_ref();
    compact(&mut auth, proof.len());
    auth.extend_from_slice(proof);
    for i in 0..=count {
        auth.extend_from_slice(&[1, 0]);
        if messages.is_empty() {
            auth.extend_from_slice(&[0; 64]);
            continue;
        }
        let mut seed = [42; 32];
        seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
        let signed = bundle
            .clone()
            .apply_signatures(ChaCha20Rng::from_seed(seed), messages[i], &[])
            .map_err(|e| format!("fixture site authorization: {e:?}"))?;
        let signature = if i == count {
            <[u8; 64]>::from(signed.authorization().binding_signature())
        } else {
            <[u8; 64]>::from(
                signed
                    .actions()
                    .iter()
                    .nth(i)
                    .ok_or("missing fixture action")?
                    .authorization(),
            )
        };
        auth.extend_from_slice(&signature);
    }
    Ok(
        json!({"effect":hex::encode(effect), "auth":hex::encode(auth), "balance":*base.value_balance()}),
    )
}
