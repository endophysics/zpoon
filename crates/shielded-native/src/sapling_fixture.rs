//! Deterministic test fixtures. These keys and notes must never be used by a wallet.
use std::sync::LazyLock;

use incrementalmerkletree::{Hashable, Level, MerklePath, Position};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use sapling_crypto::{
    builder::{Builder, BundleType, InProgress, Proven, Unsigned},
    note_encryption::Zip212Enforcement,
    value::NoteValue,
    zip32::ExtendedSpendingKey,
    Anchor, Bundle, Node, Rseed,
};
use zcash_proofs::prover::LocalTxProver;

use crate::types::{bytes, Result};

struct Fixture {
    bundle: Bundle<InProgress<Proven, Unsigned>, i64>,
    key: ExtendedSpendingKey,
    anchor: Anchor,
}

fn make_fixture(with_spends: bool, balance: u64) -> Result<Fixture> {
    let seed = if balance != 0 {
        0x33
    } else if with_spends {
        0x31
    } else {
        0x32
    };
    let mut rng = ChaCha20Rng::from_seed([seed; 32]);
    let key =
        ExtendedSpendingKey::master(&[seed; 32]).ok_or("invalid deterministic fixture key")?;
    let (_, address) = key.default_address();
    let note0 = address.create_note(NoteValue::from_raw(balance), Rseed::AfterZip212([0x51; 32]));
    let note1 = address.create_note(NoteValue::ZERO, Rseed::AfterZip212([0x52; 32]));
    let leaf0 = Node::from_cmu(&note0.cmu());
    let leaf1 = Node::from_cmu(&note1.cmu());
    let path = |sibling: Node, pos: u64| -> Result<MerklePath<Node, 32>> {
        let mut siblings = vec![sibling];
        siblings.extend((1..32).map(|height| Node::empty_root(Level::from(height))));
        MerklePath::from_parts(siblings, Position::from(pos))
            .map_err(|_| "invalid fixture Merkle path".into())
    };
    let path0 = path(leaf1, 0)?;
    let path1 = path(leaf0, 1)?;
    let anchor = Anchor::from(path0.root(leaf0));
    let mut builder = Builder::new(
        Zip212Enforcement::On,
        BundleType::Transactional {
            bundle_required: false,
        },
        anchor,
    );
    if with_spends {
        let fvk = key.to_diversifiable_full_viewing_key().fvk().clone();
        builder
            .add_spend(fvk.clone(), note0, path0)
            .map_err(|e| e.to_string())?;
        builder
            .add_spend(fvk, note1, path1)
            .map_err(|e| e.to_string())?;
    }
    for _ in 0..2 {
        builder
            .add_output(None, address, NoteValue::ZERO, [0; 512])
            .map_err(|e| e.to_string())?;
    }
    let (bundle, _) = builder
        .build::<LocalTxProver, LocalTxProver, _, i64>(&[key.clone()], &mut rng)
        .map_err(|e| e.to_string())?
        .ok_or("empty Sapling fixture")?;
    let prover = LocalTxProver::bundled();
    let bundle = bundle.create_proofs(&prover, &prover, &mut rng, ());
    Ok(Fixture {
        bundle,
        key,
        anchor,
    })
}

static SAPLING: LazyLock<Result<Fixture>> = LazyLock::new(|| make_fixture(true, 0));
static OUTPUT: LazyLock<Result<Fixture>> = LazyLock::new(|| make_fixture(false, 0));
static POSITIVE: LazyLock<Result<Fixture>> = LazyLock::new(|| make_fixture(true, 7));

pub fn fixture(name: &str, messages: &[String]) -> Result<serde_json::Value> {
    let fixture = match name {
        "sapling" => &*SAPLING,
        "output" => &*OUTPUT,
        "sapling-positive-balance" => &*POSITIVE,
        _ => return Err("unknown Sapling fixture".into()),
    }
    .as_ref()
    .map_err(Clone::clone)?;
    let bundle = &fixture.bundle;
    let spends = bundle.shielded_spends();
    let outputs = bundle.shielded_outputs();
    if !messages.is_empty() && messages.len() != spends.len() + 1 {
        return Err("wrong Sapling fixture message count".into());
    }
    let mut signatures = Vec::with_capacity(spends.len() + 1);
    if messages.is_empty() {
        signatures.resize(spends.len() + 1, [0u8; 64]);
    } else {
        for (i, message) in messages.iter().enumerate() {
            let message = bytes::<32>(message)?;
            // `apply_signatures` signs all sites with one digest. Cloning the
            // immutable proved bundle per site lets us retain its private bsk
            // and take only the signature for this site's actual message.
            let mut rng = ChaCha20Rng::from_seed([0x80 + i as u8; 32]);
            let signed = bundle
                .clone()
                .apply_signatures(&mut rng, message, &[fixture.key.expsk().ask().clone()])
                .map_err(|e| e.to_string())?;
            signatures.push(if i < spends.len() {
                (*signed.shielded_spends()[i].spend_auth_sig()).into()
            } else {
                signed.authorization().binding_sig.into()
            });
        }
    }
    // These fixtures are deliberately below the CompactSize single-byte boundary.
    let mut effect = vec![spends.len() as u8];
    for spend in spends {
        effect.extend_from_slice(&spend.cv().to_bytes());
        effect.extend_from_slice(&spend.nullifier().0);
        effect.extend_from_slice(&<[u8; 32]>::from(*spend.rk()));
    }
    effect.push(outputs.len() as u8);
    for output in outputs {
        effect.extend_from_slice(&output.cv().to_bytes());
        effect.extend_from_slice(&output.cmu().to_bytes());
        effect.extend_from_slice(&output.ephemeral_key().0);
        effect.extend_from_slice(output.enc_ciphertext());
        effect.extend_from_slice(output.out_ciphertext());
    }
    let mut auth = Vec::new();
    if !spends.is_empty() {
        auth.extend_from_slice(&fixture.anchor.to_bytes());
    }
    for spend in spends {
        auth.extend_from_slice(spend.zkproof());
    }
    for sig in &signatures[..spends.len()] {
        auth.extend_from_slice(&[1, 0]);
        auth.extend_from_slice(sig);
    }
    for output in outputs {
        auth.extend_from_slice(output.zkproof());
    }
    auth.extend_from_slice(&[1, 0]);
    auth.extend_from_slice(&signatures[spends.len()]);
    Ok(
        serde_json::json!({"effect": hex::encode(effect), "auth": hex::encode(auth), "balance": *bundle.value_balance()}),
    )
}
