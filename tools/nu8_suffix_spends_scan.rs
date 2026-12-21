//! Scan genuine original H0..H599 for publicly seeded fixture notes.
//! Test keys are public domain-byte seeds, never production keys.
use std::{collections::BTreeSet, env, fs, path::Path};
use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
use sapling_crypto::{note_encryption::{try_sapling_note_decryption, Zip212Enforcement}, Node as SaplingNode};
use zcash_note_encryption::try_note_decryption;
use zebra_chain::{block::Block, serialization::ZcashDeserialize};
use serde_json::json;

struct SaplingFound {
    seed: u8, height: u32, txid: String, position: usize,
    note: sapling_crypto::Note,
    witness: IncrementalWitness<SaplingNode, 32>,
}
struct OrchardFound {
    seed: u8, scope: &'static str, height: u32, txid: String, position: usize,
    note: orchard::Note,
    witness: IncrementalWitness<orchard::tree::MerkleHashOrchard, 32>,
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    if args.len() != 3 { return Err("usage: nu8-suffix-spends-scan CORPUS_DIR OUTPUT_JSON".into()); }
    let root = Path::new(&args[1]);
    let mut sapling_tree = CommitmentTree::<SaplingNode, 32>::empty();
    let mut orchard_tree = CommitmentTree::<orchard::tree::MerkleHashOrchard, 32>::empty();
    let mut sapling_notes: Vec<SaplingFound> = Vec::new();
    let mut orchard_notes: Vec<OrchardFound> = Vec::new();
    let mut sapling_spent = BTreeSet::new();
    let mut orchard_spent = BTreeSet::new();
    let sapling_keys: Vec<_> = (0..=255u8).filter_map(|seed| {
        let key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[seed;32])?;
        let dfvk = key.to_diversifiable_full_viewing_key();
        let ivk = sapling_crypto::note_encryption::PreparedIncomingViewingKey::new(&dfvk.fvk().vk.ivk());
        Some((seed, key, ivk))
    }).collect();
    let orchard_keys: Vec<_> = (0..=255u8).filter_map(|seed| {
        let key = Option::<orchard::keys::SpendingKey>::from(orchard::keys::SpendingKey::from_bytes([seed;32]))?;
        let fvk = orchard::keys::FullViewingKey::from(&key);
        let external = orchard::keys::PreparedIncomingViewingKey::new(&fvk.to_ivk(orchard::keys::Scope::External));
        let internal = orchard::keys::PreparedIncomingViewingKey::new(&fvk.to_ivk(orchard::keys::Scope::Internal));
        Some((seed, key, external, internal))
    }).collect();
    for height in 0..=599u32 {
        let raw = fs::read(root.join(format!("blocks/{height:010}.raw")))?;
        let block = Block::zcash_deserialize(raw.as_slice())?;
        for tx in &block.transactions {
            let txid = hex::encode(tx.hash().0.iter().rev().copied().collect::<Vec<_>>());
            for spend in tx.sapling_spends() { sapling_spent.insert(spend.nullifier().0); }
            for action in tx.orchard_actions() { orchard_spent.insert(action.nullifier().to_bytes()); }
            for output in tx.sapling_outputs() {
                let node = SaplingNode::from_cmu(output.cmu());
                for found in &mut sapling_notes { found.witness.append(node).map_err(|_| "sapling witness full")?; }
                let position = sapling_tree.size();
                sapling_tree.append(node).map_err(|_| "sapling tree full")?;
                for (seed, _, ivk) in &sapling_keys {
                    if let Some((note, _, _)) = try_sapling_note_decryption(ivk, output, Zip212Enforcement::On) {
                        let witness = IncrementalWitness::from_tree(sapling_tree.clone()).ok_or("sapling witness missing")?;
                        sapling_notes.push(SaplingFound { seed:*seed, height, txid:txid.clone(), position, note, witness });
                    }
                }
            }
            for action in tx.orchard_actions() {
                let node = orchard::tree::MerkleHashOrchard::from_cmx(action.cmx());
                for found in &mut orchard_notes { found.witness.append(node).map_err(|_| "orchard witness full")?; }
                let position = orchard_tree.size();
                orchard_tree.append(node).map_err(|_| "orchard tree full")?;
                for (seed, _, external, internal) in &orchard_keys {
                    for (scope, ivk) in [("external", external), ("internal", internal)] {
                        if let Some((note, _, _)) = try_note_decryption(&orchard::note_encryption::OrchardDomain::for_action(action), ivk, action) {
                            let witness = IncrementalWitness::from_tree(orchard_tree.clone()).ok_or("orchard witness missing")?;
                            orchard_notes.push(OrchardFound {seed:*seed, scope, height, txid:txid.clone(), position, note, witness});
                        }
                    }
                }
            }
        }
    }
    let mut sapling = Vec::new();
    for found in sapling_notes {
        let (_, key, _) = sapling_keys.iter().find(|(s,_,_)| *s == found.seed).unwrap();
        let dfvk = key.to_diversifiable_full_viewing_key();
        let nf = found.note.nf(dfvk.fvk().vk.nk(), found.position as u64);
        let path = found.witness.path().ok_or("sapling path missing")?;
        sapling.push(json!({"seed":found.seed,"originHeight":found.height,"txid":found.txid,
            "position":found.position,"value":found.note.value().inner(),"nullifierWire":hex::encode(nf.0),
            "spent":sapling_spent.contains(&nf.0),"anchorWire":hex::encode(found.witness.root().to_bytes()),
            "pathDebug":format!("{path:?}")}));
    }
    let mut orchard = Vec::new();
    for found in orchard_notes {
        let (_, key, _, _) = orchard_keys.iter().find(|(s,_,_,_)| *s == found.seed).unwrap();
        let fvk = orchard::keys::FullViewingKey::from(key);
        let nf = found.note.nullifier(&fvk).to_bytes();
        let path = found.witness.path().ok_or("orchard path missing")?;
        orchard.push(json!({"seed":found.seed,"scope":found.scope,"originHeight":found.height,"txid":found.txid,
            "position":found.position,"value":found.note.value().inner(),"nullifierWire":hex::encode(nf),
            "spent":orchard_spent.contains(&nf),"anchorWire":hex::encode(found.witness.root().to_bytes()),
            "pathDebug":format!("{path:?}")}));
    }
    fs::write(&args[2], serde_json::to_string_pretty(&json!({"scope":"historical-note-scan-not-acceptance",
        "notice":"All byte seeds are public deterministic nonproduction material.",
        "throughHeight":599,"sapling":sapling,"orchard":orchard}))? + "\n")?;
    Ok(())
}
