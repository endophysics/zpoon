use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

use anyhow::{anyhow, bail, ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use tower::ServiceExt;
use zebra_chain::{
    block::{Block, Height},
    parameters::{Network, NetworkUpgrade},
    serialization::{BytesInDisplayOrder, ZcashSerialize},
    transparent::{self, OutPoint},
    work::difficulty::Work,
};
use zebra_state::{ReadRequest, ReadResponse, ReadStateService};

async fn request(read: &ReadStateService, req: ReadRequest) -> Result<ReadResponse> {
    read.clone()
        .oneshot(req)
        .await
        .map_err(|e| anyhow!("state read: {e}"))
}

fn display(bytes: [u8; 32]) -> String {
    hex::encode(bytes)
}
fn reversed(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}

fn sapling_frontier(mut data: Vec<u8>) -> Result<String> {
    fn node(data: &[u8], pos: &mut usize) -> Result<bool> {
        let flag = *data.get(*pos).context("missing Sapling frontier node")?;
        let n = match flag {
            0 => 1,
            1 => 33,
            _ => bail!("invalid Sapling frontier node"),
        };
        ensure!(data.len() >= *pos + n, "truncated Sapling frontier node");
        *pos += n;
        Ok(flag == 1)
    }
    let mut pos = 0;
    node(&data, &mut pos)?;
    node(&data, &mut pos)?;
    let offset = pos;
    let count = *data.get(pos).context("missing Sapling parents")?;
    ensure!(count <= 31, "invalid Sapling parent count");
    pos += 1;
    let mut end = pos;
    let mut retained = 0;
    for i in 0..count {
        if node(&data, &mut pos)? {
            end = pos;
            retained = i + 1;
        }
    }
    ensure!(pos == data.len(), "trailing Sapling frontier data");
    data[offset] = retained;
    data.truncate(end);
    Ok(hex::encode(data))
}

fn coin(outpoint: OutPoint, utxo: &transparent::Utxo, version: u32) -> Value {
    let payload = if let Some(lock) = utxo.pq_lock.as_ref() {
        json!({"kind":"pq", "value":u64::from(utxo.output.value),
            "format":lock.format.to_u8(), "scheme":lock.scheme.to_u8(),
            "commitment":reversed(lock.commitment)})
    } else {
        json!({"kind":"legacy", "value":u64::from(utxo.output.value),
            "scriptPubKey":hex::encode(utxo.output.lock_script.as_raw_bytes())})
    };
    json!({"hash":display(outpoint.hash.bytes_in_display_order()), "index":outpoint.index,
        "payload":payload, "created":utxo.height.0, "coinbase":utxo.from_coinbase,
        "version":version, "creator":null})
}

/// The supplied blocks only enumerate possible keys and provenance. Values, tip,
/// trees, pool balances and membership are read from the installed best chain.
pub(super) async fn capture(
    read: &ReadStateService,
    network: &Network,
    chain: &[Arc<Block>],
    probes: &[Arc<Block>],
) -> Result<Value> {
    let tip = chain.last().context("empty canonical chain")?;
    let height = tip.coinbase_height().context("tip lacks height")?;
    ensure!(
        height.0 as usize + 1 == chain.len(),
        "chain must start at genesis"
    );
    let expected_tip = (height, tip.hash());
    let ReadResponse::Tip(Some(actual_tip)) = request(read, ReadRequest::Tip).await? else {
        bail!("missing installed tip")
    };
    ensure!(
        actual_tip == expected_tip,
        "installed best tip differs from supplied chain"
    );
    let ReadResponse::ChainInfo(info) = request(read, ReadRequest::ChainInfo).await? else {
        bail!("missing chain info")
    };
    ensure!(
        (info.tip_height, info.tip_hash) == expected_tip,
        "chain info tip changed"
    );

    let mut candidates = HashMap::new();
    let mut physical_expected = HashMap::new();
    let mut exclusions = HashMap::new();
    let mut touched = HashMap::new();
    let mut spent_keys = std::collections::HashSet::new();
    let mut probe_spent = std::collections::HashSet::new();
    let mut probe_created = std::collections::HashSet::new();
    let mut touched_nullifiers: [std::collections::BTreeMap<String, bool>; 4] = Default::default();
    let mut touched_anchors: [std::collections::BTreeMap<String, bool>; 4] = Default::default();
    let mut prefix = Vec::with_capacity(chain.len());
    let mut headers = Vec::with_capacity(chain.len());
    let mut work = Vec::with_capacity(chain.len());
    let mut total_work = 0u128;
    let mut nullifiers: [Vec<String>; 4] = Default::default();
    let mut anchors: [BTreeSet<String>; 4] = Default::default();
    let mut sprout_tree = zebra_chain::sprout::tree::NoteCommitmentTree::default();
    let mut sapling_tree = zebra_chain::sapling::tree::NoteCommitmentTree::default();
    let mut orchard_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
    let mut ironwood_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
    let probe_parents: std::collections::HashSet<_> = probes.iter().map(|b| b.header.previous_block_hash).collect();
    let mut tree_states = HashMap::new();
    anchors[3].insert(reversed(<[u8; 32]>::from(ironwood_tree.root())));
    for (number, block) in chain.iter().enumerate() {
        ensure!(
            block.coinbase_height() == Some(Height(number as u32)),
            "chain height mismatch"
        );
        if number > 0 {
            ensure!(
                block.header.previous_block_hash == chain[number - 1].hash(),
                "chain parent mismatch"
            );
        }
        let ReadResponse::Block(Some(installed)) =
            request(read, ReadRequest::Block(Height(number as u32).into())).await?
        else {
            bail!("best-chain block missing at {number}")
        };
        ensure!(
            installed.hash() == block.hash(),
            "best-chain block differs at {number}"
        );
        let mut bytes = Vec::new();
        installed
            .zcash_serialize(&mut bytes)
            .context("serialize installed block")?;
        let mut supplied = Vec::new();
        block
            .zcash_serialize(&mut supplied)
            .context("serialize supplied block")?;
        ensure!(
            bytes == supplied,
            "installed block bytes differ at {number}"
        );
        prefix.push(json!({"height":number,"blockHash":display(installed.hash().bytes_in_display_order()),"rawSha256":hex::encode(Sha256::digest(&bytes))}));
        let bits = u32::from_be_bytes(block.header.difficulty_threshold.bytes_in_display_order());
        let w = Work::try_from(
            block
                .header
                .difficulty_threshold
                .to_expanded()
                .context("invalid difficulty")?,
        )
        .map_err(|()| anyhow!("invalid work"))?
        .as_u128();
        total_work = total_work.checked_add(w).context("chain work overflow")?;
        work.push(u64::try_from(w).context("work exceeds JSON integer domain")?);
        headers.push(json!({"hash":display(block.hash().bytes_in_display_order()),"time":block.header.time.timestamp(),"nBits":bits}));
        for node in block.sprout_note_commitments() {
            sprout_tree
                .append(node)
                .map_err(|e| anyhow!("Sprout tree: {e}"))?;
        }
        for node in block.sapling_note_commitments() {
            sapling_tree
                .append(node)
                .map_err(|e| anyhow!("Sapling tree: {e}"))?;
        }
        for node in block.orchard_note_commitments() {
            orchard_tree
                .append(node)
                .map_err(|e| anyhow!("Orchard tree: {e}"))?;
        }
        for node in block.ironwood_note_commitments() {
            ironwood_tree
                .append(node)
                .map_err(|e| anyhow!("Ironwood tree: {e}"))?;
        }
        if probe_parents.contains(&block.hash()) {
            tree_states.insert(block.hash(), (sprout_tree.clone(), sapling_tree.clone(),
                orchard_tree.clone(), ironwood_tree.clone()));
        }
        let roots = (
            sprout_tree.root(),
            sapling_tree.root(),
            orchard_tree.root(),
            ironwood_tree.root(),
        );
        let present = read.conformance_anchors(roots.0, roots.1, roots.2, roots.3);
        for (i, key) in [
            display(roots.0.bytes_in_display_order()), display(roots.1.bytes_in_display_order()),
            reversed(<[u8; 32]>::from(roots.2)), reversed(<[u8; 32]>::from(roots.3)),
        ].into_iter().enumerate() {
            touched_anchors[i].insert(key, present[i]);
        }
        ensure!(
            present[0] && present[1],
            "installed Sprout/Sapling historical anchor missing at {number}"
        );
        anchors[0].insert(display(roots.0.bytes_in_display_order()));
        anchors[1].insert(display(roots.1.bytes_in_display_order()));
        if present[2] {
            anchors[2].insert(reversed(<[u8; 32]>::from(roots.2)));
        } else {
            ensure!(
                NetworkUpgrade::current(network, Height(number as u32)) < NetworkUpgrade::Nu5,
                "installed Orchard historical anchor missing at {number}"
            );
        }
        ensure!(
            present[3],
            "installed Ironwood historical anchor missing at {number}"
        );
        anchors[3].insert(reversed(<[u8; 32]>::from(roots.3)));
        for tx in &block.transactions {
            let membership = read.conformance_nullifiers(tx);
            let keys: [Vec<String>; 4] = [
                tx.sprout_nullifiers().map(|n| display(n.bytes_in_display_order())).collect(),
                tx.sapling_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
                tx.orchard_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
                tx.ironwood_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
            ];
            for i in 0..4 {
                for (key, found) in keys[i].iter().zip(&membership[i]) {
                    touched_nullifiers[i].insert(key.clone(), *found);
                }
            }
            for (i, pool) in membership.iter().enumerate() {
                ensure!(
                    pool.iter().all(|found| *found),
                    "installed nullifier missing at height {number} pool {i}"
                );
            }
            nullifiers[0].extend(
                tx.sprout_nullifiers()
                    .map(|n| display(n.bytes_in_display_order())),
            );
            nullifiers[1].extend(
                tx.sapling_nullifiers()
                    .map(|n| reversed(<[u8; 32]>::from(n))),
            );
            nullifiers[2].extend(
                tx.orchard_nullifiers()
                    .map(|n| reversed(<[u8; 32]>::from(n))),
            );
            nullifiers[3].extend(
                tx.ironwood_nullifiers()
                    .map(|n| reversed(<[u8; 32]>::from(n))),
            );
            for spent in tx.spent_outpoints() {
                touched.entry(spent).or_insert(None);
                spent_keys.insert(spent);
                candidates.remove(&spent);
                physical_expected.remove(&spent);
            }
            for (index, output) in transparent::created_outputs(tx) {
                let expected = output.into_utxo(Height(number as u32), tx.is_coinbase());
                let outpoint = OutPoint::from_usize(tx.hash(), index);
                touched.insert(outpoint, Some(tx.version()));
                let excluded = if number == 0 { Some("genesis") }
                    else if expected.pq_lock.is_none()
                        && (expected.output.lock_script.as_raw_bytes().first() == Some(&0x6a)
                            || expected.output.lock_script.as_raw_bytes().len() > 10_000)
                    { Some("unspendable-script") } else { None };
                if let Some(reason) = excluded {
                    exclusions.insert(outpoint, reason);
                }
                // Zebra indexes unspendable scripts, but omits genesis outputs.
                if number != 0 {
                    physical_expected.insert(outpoint, (expected.clone(), tx.version()));
                }
                if excluded.is_some() {
                    continue;
                }
                let outpoint = OutPoint::from_usize(tx.hash(), index);
                ensure!(
                    candidates
                        .insert(outpoint, (expected, tx.version()))
                        .is_none(),
                    "duplicate unspent outpoint"
                );
            }
        }
    }
    // Derive candidate roots only from a known parent frontier. Shared roots
    // remain present; membership, rather than branch identity, decides absence.
    let mut pending: Vec<_> = probes.iter().collect();
    let mut unresolved_anchors = BTreeSet::new();
    loop {
        let mut next = Vec::new();
        let mut progressed = false;
        for block in pending {
            let Some((mut sprout, mut sapling, mut orchard, mut ironwood)) =
                tree_states.get(&block.header.previous_block_hash).cloned() else {
                next.push(block);
                continue;
            };
            let valid = block.sprout_note_commitments().all(|n| sprout.append(n).is_ok())
                && block.sapling_note_commitments().all(|n| sapling.append(n).is_ok())
                && block.orchard_note_commitments().all(|n| orchard.append(n).is_ok())
                && block.ironwood_note_commitments().all(|n| ironwood.append(n).is_ok());
            if !valid {
                next.push(block);
                continue;
            }
            let roots = (sprout.root(), sapling.root(), orchard.root(), ironwood.root());
            let found = read.conformance_anchors(roots.0, roots.1, roots.2, roots.3);
            for (i, key) in [
                display(roots.0.bytes_in_display_order()), display(roots.1.bytes_in_display_order()),
                reversed(<[u8; 32]>::from(roots.2)), reversed(<[u8; 32]>::from(roots.3)),
            ].into_iter().enumerate() {
                touched_anchors[i].insert(key, found[i]);
            }
            if probe_parents.contains(&block.hash()) {
                tree_states.insert(block.hash(), (sprout, sapling, orchard, ironwood));
            }
            progressed = true;
        }
        if !progressed {
            for block in next {
                let mut bytes = Vec::new();
                block.zcash_serialize(&mut bytes)?;
                unresolved_anchors.insert(hex::encode(Sha256::digest(&bytes)));
            }
            break;
        }
        pending = next;
    }
    // Also probe anchors named by spends, including foreign anchors on rejected
    // candidates. A root produced by another branch may legitimately be shared.
    let defaults = (sprout_tree.root(), sapling_tree.root(), orchard_tree.root(), ironwood_tree.root());
    for block in chain.iter().chain(probes.iter()) {
        for tx in &block.transactions {
            for js in tx.sprout_joinsplit_descriptions() {
                let root = zebra_chain::sprout::tree::Root::from(js.anchor());
                let found = read.conformance_anchors(root, defaults.1, defaults.2, defaults.3)[0];
                touched_anchors[0].insert(display(root.bytes_in_display_order()), found);
            }
            for root in tx.sapling_anchors() {
                let found = read.conformance_anchors(defaults.0, root, defaults.2, defaults.3)[1];
                touched_anchors[1].insert(display(root.bytes_in_display_order()), found);
            }
            if let Some(root) = tx.orchard_anchor() {
                let found = read.conformance_anchors(defaults.0, defaults.1, root, defaults.3)[2];
                touched_anchors[2].insert(reversed(<[u8; 32]>::from(root)), found);
            }
            if let Some(root) = tx.ironwood_anchor() {
                let found = read.conformance_anchors(defaults.0, defaults.1, defaults.2, root)[3];
                touched_anchors[3].insert(reversed(<[u8; 32]>::from(root)), found);
            }
        }
    }
    let mut probe_hashes = BTreeSet::new();
    for block in probes {
        let mut bytes = Vec::new();
        block.zcash_serialize(&mut bytes)?;
        probe_hashes.insert(hex::encode(Sha256::digest(&bytes)));
        for tx in &block.transactions {
            for spent in tx.spent_outpoints() {
                probe_spent.insert(spent);
                touched.entry(spent).or_insert(None);
            }
            for (index, _) in transparent::created_outputs(tx) {
                let outpoint = OutPoint::from_usize(tx.hash(), index);
                probe_created.insert(outpoint);
                touched.entry(outpoint).or_insert(Some(tx.version()));
            }
            let membership = read.conformance_nullifiers(tx);
            let keys: [Vec<String>; 4] = [
                tx.sprout_nullifiers().map(|n| display(n.bytes_in_display_order())).collect(),
                tx.sapling_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
                tx.orchard_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
                tx.ironwood_nullifiers().map(|n| reversed(<[u8; 32]>::from(n))).collect(),
            ];
            for i in 0..4 {
                for (key, found) in keys[i].iter().zip(&membership[i]) {
                    touched_nullifiers[i].insert(key.clone(), *found);
                }
            }
        }
    }
    let mut footprint_utxos = Vec::with_capacity(touched.len());
    for (outpoint, version) in touched {
        let ReadResponse::UnspentBestChainUtxo(actual) =
            request(read, ReadRequest::UnspentBestChainUtxo(outpoint)).await?
        else {
            bail!("unexpected UTXO response");
        };
        let value = match &actual {
            Some(utxo) => Some(coin(outpoint, utxo, version.unwrap_or(0))),
            None => None,
        };
        let expected = physical_expected.get(&outpoint)
            .map(|(utxo, version)| coin(outpoint, utxo, *version));
        footprint_utxos.push(json!({"hash":display(outpoint.hash.bytes_in_display_order()),
            "index":outpoint.index, "value":value, "expected":expected,
            "spent":spent_keys.contains(&outpoint), "probeSpent":probe_spent.contains(&outpoint),
            "probeCreated":probe_created.contains(&outpoint),
            "exclusion":exclusions.get(&outpoint)}));
    }
    footprint_utxos.sort_unstable_by(|a, b| {
        a["hash"].as_str().cmp(&b["hash"].as_str())
            .then_with(|| a["index"].as_u64().cmp(&b["index"].as_u64()))
    });
    let (finalized_height, first_non_finalized, installed_work) = read.conformance_work();
    let mut entries = Vec::with_capacity(candidates.len());
    for (outpoint, (expected, version)) in candidates {
        let ReadResponse::UnspentBestChainUtxo(Some(actual)) =
            request(read, ReadRequest::UnspentBestChainUtxo(outpoint)).await?
        else {
            bail!("installed best chain missing expected UTXO {outpoint:?}")
        };
        ensure!(
            actual == expected,
            "installed UTXO differs from creation for {outpoint:?}"
        );
        entries.push(coin(outpoint, &actual, version));
    }
    entries.sort_unstable_by(|a, b| {
        a["hash"]
            .as_str()
            .cmp(&b["hash"].as_str())
            .then_with(|| a["index"].as_u64().cmp(&b["index"].as_u64()))
    });
    let ReadResponse::SaplingTree(Some(sapling)) =
        request(read, ReadRequest::SaplingTree(height.into())).await?
    else {
        bail!("missing installed Sapling tree")
    };
    let ReadResponse::OrchardTree(Some(orchard)) =
        request(read, ReadRequest::OrchardTree(height.into())).await?
    else {
        bail!("missing installed Orchard tree")
    };
    let ReadResponse::IronwoodTree(Some(ironwood)) =
        request(read, ReadRequest::IronwoodTree(height.into())).await?
    else {
        bail!("missing installed Ironwood tree")
    };
    let sprout = read.conformance_sprout_tree();
    let anchor_membership = read.conformance_anchors(
        sprout.root(),
        sapling.root(),
        orchard.root(),
        ironwood.root(),
    );
    ensure!(
        anchor_membership.iter().all(|v| *v),
        "installed current tree anchor missing"
    );
    let pools = info.chain_value_pools;
    let history = read.conformance_history_tree();
    let current = history
        .as_ref()
        .as_ref()
        .context("missing installed history tree")?;
    let peaks = current
        .peaks()
        .iter()
        .map(|(index, entry)| -> Result<Value> {
            let value = serde_json::to_value(entry)?;
            let bytes = value
                .get("inner")
                .and_then(Value::as_array)
                .context("history entry bytes")?
                .iter()
                .map(|x| {
                    x.as_u64()
                        .and_then(|n| u8::try_from(n).ok())
                        .context("history entry byte")
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(json!({"index":index,"entry":hex::encode(bytes)}))
        })
        .collect::<Result<Vec<_>>>()?;
    let history_root = display(current.hash().bytes_in_display_order());
    ensure!(
        info.chain_history_root
            .map(|r| display(r.bytes_in_display_order()))
            == Some(history_root.clone()),
        "installed history root mismatch"
    );
    let ReadResponse::Tip(Some(final_tip)) = request(read, ReadRequest::Tip).await? else {
        bail!("tip disappeared")
    };
    ensure!(final_tip == expected_tip, "tip changed during observation");
    Ok(json!({
        "height":height.0, "tip":display(tip.hash().bytes_in_display_order()),
        "entries":entries, "prefix":prefix, "headers":headers, "headerWork":work,
        "chainWork":total_work.to_string(), "nullifiers":nullifiers, "anchors":anchors,
        "installedWork":{"finalizedHeight":finalized_height,"firstNonFinalized":first_non_finalized,
            "partial":installed_work.to_string()},
        "footprint":{"probeSha256":probe_hashes,"unresolvedAnchorProbes":unresolved_anchors,
            "utxos":footprint_utxos, "nullifiers":touched_nullifiers,"anchors":touched_anchors},
        "currentAnchorMembership":anchor_membership,
        "pools":{
            "transparent":u64::from(pools.transparent_amount()), "sprout":u64::from(pools.sprout_amount()),
            "sapling":u64::from(pools.sapling_amount()), "orchard":u64::from(pools.orchard_amount()),
            "ironwood":u64::from(pools.ironwood_amount()), "deferred":u64::from(pools.deferred_amount()),
            "nsm":u64::from(pools.nsm_amount()), "fdldf":u64::from(pools.fdldf_amount())},
        "sprout":{"root":display(sprout.root().bytes_in_display_order()),"count":sprout.count(),
            "frontier":serde_json::to_value(sprout.as_ref())?["inner"]["frontier"]},
        "sapling":{"root":display(sapling.root().bytes_in_display_order()),"count":sapling.count(),"frontier":sapling_frontier(sapling.to_rpc_bytes())?},
        "orchard":{"root":reversed(<[u8;32]>::from(orchard.root())),"count":orchard.count(),"rpcFrontier":hex::encode(orchard.to_rpc_bytes())},
        "ironwood":{"root":reversed(<[u8;32]>::from(ironwood.root())),"count":ironwood.count(),"rpcFrontier":hex::encode(ironwood.to_rpc_bytes())},
        "history":{"root":history_root,"nodeCount":current.size(),"peaks":peaks,
            "branchId":NetworkUpgrade::current(network, current.current_height()).branch_id().map(u32::from)},
        "provenance":{"entries":"best-chain UTXO reads; version from creating transaction", "prefix":"best-chain blocks", "headerWork":"derived from best-chain headers", "installedWork":"actual non-finalized partial accumulator and finalized database height", "footprint":"chain and candidate outpoints, nullifiers, spend anchors, and roots from known parent frontiers; unresolved probes listed", "nullifiers":"best-chain membership probes, keys from blocks", "history":"installed best-chain history tree", "anchors":"chain-derived historical roots checked by best-chain membership probes", "sproutTree":"installed best-chain legacy frontier", "orchardFrontiers":"raw Zebra RPC encoding"}
    }))
}
