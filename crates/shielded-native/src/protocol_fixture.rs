use std::{
    collections::HashMap,
    sync::{LazyLock, Mutex},
};

use incrementalmerkletree::{Hashable, Level};
use orchard::{
    builder::{Builder, BundleType, InProgress, Unauthorized},
    bundle::{Bundle, BundleVersion, Flags},
    circuit::{OrchardCircuitVersion, ProvingKey},
    keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{RandomSeed, Rho},
    tree::{MerkleHashOrchard, MerklePath},
    value::NoteValue,
    Anchor, Note, Proof,
};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use serde_json::{json, Value};

use crate::types::{bytes, Result};

type Proven = Bundle<InProgress<Proof, Unauthorized>, i64>;
static PK: LazyLock<ProvingKey> =
    LazyLock::new(|| ProvingKey::build(OrchardCircuitVersion::PostNu6_3));
static CACHE: LazyLock<Mutex<HashMap<&'static str, (Proven, SpendingKey)>>> =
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

fn create(name: &str) -> Result<(Proven, SpendingKey)> {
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
        "orchard-positive-balance" | "orchard-negative-balance" => (
            BundleVersion::orchard_v3(),
            Flags::CROSS_ADDRESS_DISABLED,
            BundleType::Transactional {
                bundle_required: true,
                pad_to_minimum: Some(2),
            },
            if name == "orchard-positive-balance" {
                34
            } else {
                35
            },
        ),
        "ironwood-positive-balance" | "ironwood-negative-balance" | "nu8-ironwood-transfer" => (
            BundleVersion::ironwood_v3(),
            Flags::ENABLED,
            BundleType::Transactional {
                bundle_required: true,
                pad_to_minimum: Some(2),
            },
            match name {
                "ironwood-positive-balance" => 36,
                "ironwood-negative-balance" => 37,
                // Seed 37's dummy nullifiers were already consumed by H601.
                _ => 93,
            },
        ),
        "coinbase" | "recoverable-coinbase" | "nu8-v6-valid" | "nu8-v6-invalid-note" => (
            BundleVersion::ironwood_v3(),
            Flags::SPENDS_DISABLED,
            BundleType::Coinbase,
            match name {
                "coinbase" => 33,
                "recoverable-coinbase" => 38,
                "nu8-v6-valid" => 91,
                _ => 92,
            },
        ),
        _ => return Err("unknown protocol fixture".into()),
    };
    let mut rng = ChaCha20Rng::from_seed([seed; 32]);
    let key = Option::<SpendingKey>::from(SpendingKey::from_bytes([0x42; 32]))
        .ok_or("invalid deterministic fixture spending key")?;
    let fvk = FullViewingKey::from(&key);
    let recipient = fvk.address_at(0u32, Scope::External);
    let value = match name {
        "orchard-positive-balance" => 11,
        "ironwood-positive-balance" => 5,
        _ => 0,
    };
    let spend = if value != 0 {
        let rho = Option::<Rho>::from(Rho::from_bytes(&[0; 32])).ok_or("invalid rho")?;
        let rseed = Option::<RandomSeed>::from(RandomSeed::from_bytes([seed; 32], &rho))
            .ok_or("invalid note seed")?;
        let note = Option::<Note>::from(Note::from_parts(
            recipient,
            NoteValue::from_raw(value),
            rho,
            rseed,
            version.note_version(),
        ))
        .ok_or("invalid note")?;
        let path = MerklePath::from_parts(
            0,
            std::array::from_fn(|level| MerkleHashOrchard::empty_root(Level::from(level as u8))),
        );
        Some((note, path))
    } else {
        None
    };
    let anchor = spend
        .as_ref()
        .map_or_else(Anchor::empty_tree, |(note, path)| {
            path.root(note.commitment().into())
        });
    let mut builder = Builder::new(kind, version, flags, anchor)
        .map_err(|e| format!("fixture builder: {e:?}"))?;
    if let Some((note, path)) = spend {
        builder
            .add_spend(fvk.clone(), note, path)
            .map_err(|e| format!("fixture spend: {e:?}"))?;
    }
    if name == "orchard-negative-balance" {
        builder
            .add_change_output(
                fvk.clone(),
                None,
                recipient,
                NoteValue::from_raw(3),
                [0; 512],
            )
            .map_err(|e| format!("fixture output: {e:?}"))?;
    }
    if matches!(name, "ironwood-negative-balance" | "nu8-ironwood-transfer") {
        builder
            .add_output(None, recipient, NoteValue::from_raw(3), [0; 512])
            .map_err(|e| format!("fixture output: {e:?}"))?;
    }
    if matches!(name, "coinbase" | "recoverable-coinbase" | "nu8-v6-valid" | "nu8-v6-invalid-note") {
        for value in [5, 0] {
            let ovk = matches!(name, "recoverable-coinbase" | "nu8-v6-valid")
                .then(|| orchard::keys::OutgoingViewingKey::from([0; 32]));
            builder
                .add_output(ovk, recipient, NoteValue::from_raw(value), [0; 512])
                .map_err(|e| format!("fixture output: {e:?}"))?;
        }
    }
    let (bundle, _) = builder
        .build::<i64>(&mut rng)
        .map_err(|e| format!("fixture build: {e:?}"))?
        .ok_or("fixture builder returned empty bundle")?;
    let bundle = bundle
        .create_proof(&PK, &mut rng)
        .map_err(|e| format!("fixture proof: {e:?}"))?;
    Ok((bundle, key))
}

pub fn fixture(name: &str, messages: &[String]) -> Result<Value> {
    let name = match name {
        "orchard" => "orchard",
        "ironwood" => "ironwood",
        "coinbase" => "coinbase",
        "recoverable-coinbase" => "recoverable-coinbase",
        "nu8-v6-valid" => "nu8-v6-valid",
        "nu8-v6-invalid-note" => "nu8-v6-invalid-note",
        "orchard-positive-balance" => "orchard-positive-balance",
        "orchard-negative-balance" => "orchard-negative-balance",
        "ironwood-positive-balance" => "ironwood-positive-balance",
        "ironwood-negative-balance" => "ironwood-negative-balance",
        "nu8-ironwood-transfer" => "nu8-ironwood-transfer",
        _ => return Err("unknown protocol fixture".into()),
    };
    let mut cache = CACHE.lock().map_err(|_| "fixture cache poisoned")?;
    if !cache.contains_key(name) {
        cache.insert(name, create(name)?);
    }
    let (bundle, key) = cache.get(name).ok_or("fixture cache failure")?;
    let ask = SpendAuthorizingKey::from(key);
    let count = bundle.actions().len();
    if !messages.is_empty() && messages.len() != count + 1 {
        return Err("wrong protocol fixture message count".into());
    }
    let messages: Vec<[u8; 32]> = messages.iter().map(|m| bytes(m)).collect::<Result<_>>()?;
    // SDK signing consumes one common message. Clone the same proven bundle for each
    // site and retain only the signature for that site's own message.
    let base = bundle
        .clone()
        .apply_signatures(
            ChaCha20Rng::from_seed([41; 32]),
            [0; 32],
            std::slice::from_ref(&ask),
        )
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
            .apply_signatures(
                ChaCha20Rng::from_seed(seed),
                messages[i],
                std::slice::from_ref(&ask),
            )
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
