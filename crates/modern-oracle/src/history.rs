//! Supplied post-block note roots, production ZIP 221 history calculations.
//! Parent linkage and publication are explicitly first-party harness checks.
use anyhow::{ensure, Context, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{collections::BTreeMap, io::Cursor, sync::Arc};
use zebra_chain::{
    block::{Block, Height},
    history_tree::NonEmptyHistoryTree,
    orchard,
    parameters::NetworkUpgrade,
    primitives::zcash_history::{BlockCommitmentTreeRoots, Entry},
    sapling,
    serialization::ZcashDeserialize,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    parent: Parent,
    attempts: Vec<Attempt>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Parent {
    tip: String,
    height: u32,
    history: Cache,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Cache {
    branch_id: u32,
    leaf_count: u32,
    node_count: u32,
    root: String,
    peaks: Vec<Peak>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Peak {
    index: u32,
    entry: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Attempt {
    block: String,
    roots: [String; 3],
}

fn root(value: &str) -> Result<[u8; 32]> {
    let mut bytes = [0; 32];
    hex::decode_to_slice(value, &mut bytes)?;
    bytes.reverse();
    Ok(bytes)
}

fn inspect(tree: &NonEmptyHistoryTree) -> Result<Value> {
    let nu = NetworkUpgrade::current(tree.network(), tree.current_height());
    let branch = nu.branch_id().context("branch")?.to_string();
    let first = nu.activation_height(tree.network()).context("activation")?;
    let mut peaks = Vec::new();
    for (index, entry) in tree.peaks() {
        let bytes: Vec<u8> = serde_json::from_value(serde_json::to_value(entry)?["inner"].take())?;
        peaks.push(json!({"index":index,"entry":hex::encode(bytes)}));
    }
    Ok(
        json!({"branchId":u32::from_str_radix(&branch,16)?,"nodeCount":tree.size(),
        "leafCount":tree.current_height().0-first.0+1,"root":tree.hash().to_string(),"peaks":peaks}),
    )
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let req: Request = serde_json::from_value(input)?;
    let p = req.parent;
    let h = p.history;
    if p.height != 599 || h.branch_id != 0x77190ad9 || h.leaf_count != 120 || h.node_count != 236 {
        return Ok(json!({"status":"precondition","stage":"epoch"}));
    }
    let network = super::economics::network("configured", p.height)?.context("network")?;
    let mut peaks = BTreeMap::new();
    for peak in h.peaks {
        let bytes = hex::decode(peak.entry)?;
        ensure!(bytes.len() == 326, "V3 peak width");
        ensure!(
            peaks
                .insert(peak.index, Entry::from_raw_bytes_padded(&bytes))
                .is_none(),
            "duplicate peak"
        );
    }
    let mut tree =
        NonEmptyHistoryTree::from_cache(&network, h.node_count, peaks, Height(p.height))?;
    if tree.hash().to_string() != h.root {
        return Ok(json!({"status":"precondition","stage":"history-root"}));
    }
    let mut tip = p.tip;
    let mut steps = Vec::new();
    let before = inspect(&tree)?;
    for attempt in req.attempts {
        let raw = hex::decode(&attempt.block)?;
        let mut reader = Cursor::new(raw.as_slice());
        let block = match Block::zcash_deserialize(&mut reader) {
            Ok(block) if reader.position() == raw.len() as u64 => block,
            _ => return Ok(json!({"status":"refused","stage":"codec"})),
        };
        let height = tree.current_height().0 + 1;
        let linked = block.header.previous_block_hash.to_string() == tip
            && block.coinbase_height() == Some(Height(height));
        let stage = if linked {
            let sapling = sapling::tree::Root::try_from(root(&attempt.roots[0])?)?;
            let orchard = orchard::tree::Root::try_from(root(&attempt.roots[1])?)?;
            let ironwood = orchard::tree::Root::try_from(root(&attempt.roots[2])?)?;
            let roots = BlockCommitmentTreeRoots {
                sapling: &sapling,
                orchard: &orchard,
                ironwood: &ironwood,
            };
            let hash = block.hash().to_string();
            tree.push(Arc::new(block), roots)?;
            tip = hash;
            "appended"
        } else {
            "unlinked"
        };
        steps.push(json!({"stage":stage, "tip":tip,"history":inspect(&tree)?}));
    }
    Ok(json!({"status":"ok","parent":before,"steps":steps}))
}
