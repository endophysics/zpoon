//! Bounded supplied-state component comparison, not transaction or block acceptance.
//! Zebra parses the original transaction and supplies IDs, typed transparent
//! effects and shielded balance deltas. Inventory installation is first-party.
//! Shielded-only transactions additionally update production trees:
//! Sapling and Orchard start empty; Ironwood starts from supplied complete leaves.
//! This is not a full-state or history transition.
use anyhow::{bail, ensure, Result};
use ff::PrimeField;
use pasta_curves::pallas;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Cursor,
};
use zebra_chain::{
    amount::{Amount, NegativeAllowed, NonNegative},
    serialization::ZcashDeserialize,
    transaction::Transaction,
    value_balance::ValueBalance,
};

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Coin {
    hash: String,
    index: u32,
    kind: String,
    value: i64,
    lock: String,
    height: u32,
    coinbase: bool,
    creator_version: u32,
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Pools {
    sapling: Vec<String>,
    orchard: Vec<String>,
    ironwood: Vec<String>,
}
impl Pools {
    fn canonicalize(&mut self) -> Result<()> {
        for pool in [&mut self.sapling, &mut self.orchard, &mut self.ironwood] {
            ensure!(pool.len() <= 10_000, "pool bound");
            for item in pool.iter() {
                valid_hex(item, Some(32))?;
            }
            pool.sort();
            ensure!(
                pool.windows(2).all(|p| p[0] != p[1]),
                "duplicate supplied pool element"
            );
        }
        Ok(())
    }
    fn add_events(&mut self, s: &[String], o: &[String], i: &[String]) {
        for (pool, events) in [
            (&mut self.sapling, s),
            (&mut self.orchard, o),
            (&mut self.ironwood, i),
        ] {
            let mut merged: BTreeSet<String> = std::mem::take(pool).into_iter().collect();
            merged.extend(events.iter().cloned());
            *pool = merged.into_iter().collect();
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    transaction: String,
    height: u32,
    balances: [i64; 8],
    coins: Vec<Coin>,
    history: String,
    ironwood_leaves: Vec<String>,
    nullifiers: Pools,
    anchors: Pools,
}

fn key(hash: &str, index: u32) -> (String, u32) {
    (hash.to_owned(), index)
}
fn valid_hex(s: &str, bytes: Option<usize>) -> Result<Vec<u8>> {
    let raw = hex::decode(s)?;
    ensure!(
        hex::encode(&raw) == s && bytes.is_none_or(|n| raw.len() == n),
        "noncanonical hex"
    );
    Ok(raw)
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let mut req: Request = serde_json::from_value(input)?;
    req.nullifiers.canonicalize()?;
    req.anchors.canonicalize()?;
    let raw = valid_hex(&req.transaction, None)?;
    valid_hex(&req.history, Some(32))?;
    ensure!(
        raw.len() <= 2_000_000 && req.coins.len() <= 10_000 && req.ironwood_leaves.len() <= 10_000,
        "component bound"
    );
    let mut initial_ironwood = Vec::with_capacity(req.ironwood_leaves.len());
    for leaf in &req.ironwood_leaves {
        let bytes: [u8; 32] = valid_hex(leaf, Some(32))?
            .try_into()
            .expect("checked length");
        initial_ironwood.push(
            Option::<pallas::Base>::from(pallas::Base::from_repr(bytes))
                .ok_or_else(|| anyhow::anyhow!("noncanonical ironwood leaf"))?,
        );
    }
    let mut coins = BTreeMap::new();
    for c in req.coins {
        valid_hex(&c.hash, Some(32))?;
        let lock = valid_hex(&c.lock, None)?;
        ensure!(
            c.kind == "legacy" || (c.kind == "pq" && lock.len() == 34),
            "coin kind/lock"
        );
        let _: Amount<NonNegative> = c.value.try_into()?;
        ensure!(
            c.height <= req.height && (1..=7).contains(&c.creator_version),
            "creator metadata"
        );
        ensure!(
            coins.insert(key(&c.hash, c.index), c).is_none(),
            "duplicate supplied coin"
        );
    }
    let mut bytes = [0u8; 64];
    for (dst, n) in bytes.chunks_exact_mut(8).zip(req.balances) {
        dst.copy_from_slice(&n.to_le_bytes());
    }
    let parent = ValueBalance::<NonNegative>::from_bytes(&bytes)?;
    let mut cursor = Cursor::new(raw.as_slice());
    let tx = match Transaction::zcash_deserialize(&mut cursor) {
        Ok(tx) if cursor.position() == raw.len() as u64 => tx,
        _ => return Ok(json!({"status":"refused", "stage":"codec"})),
    };
    if tx.has_sprout_joinsplit_data()
        || tx.has_sapling_shielded_data()
        || tx.has_orchard_shielded_data()
        || tx.has_ironwood_shielded_data()
    {
        // Events and the first-party set union are component observations,
        // not an admission verdict or a block-level anchor installation.
        let sapling_nullifiers: Vec<String> = tx
            .sapling_spends()
            .map(|s| hex::encode(s.nullifier().0))
            .collect();
        let sapling_commitments: Vec<String> = tx
            .sapling_note_commitments()
            .map(|c| hex::encode(c.to_bytes()))
            .collect();
        let sapling_anchors: Vec<String> = tx
            .sapling_spends()
            .map(|s| hex::encode(s.anchor().to_bytes()))
            .collect();
        let orchard_nullifiers: Vec<String> = tx
            .orchard_actions()
            .map(|a| hex::encode(a.nullifier().to_bytes()))
            .collect();
        let orchard_commitments: Vec<String> = tx
            .orchard_note_commitments()
            .map(|c| hex::encode(c.to_bytes()))
            .collect();
        let ironwood_nullifiers: Vec<String> = tx
            .ironwood_actions()
            .map(|a| hex::encode(a.nullifier().to_bytes()))
            .collect();
        let ironwood_commitments: Vec<String> = tx
            .ironwood_note_commitments()
            .map(|c| hex::encode(c.to_bytes()))
            .collect();
        let orchard_anchor = tx
            .orchard_anchor()
            .map(|r| hex::encode(<[u8; 32]>::from(r)));
        let ironwood_anchor = tx
            .ironwood_anchor()
            .map(|r| hex::encode(<[u8; 32]>::from(r)));
        if tx.has_sprout_joinsplit_data()
            || tx.has_transparent_inputs_or_outputs()
            || tx.is_coinbase()
        {
            return Ok(json!({"status":"unsupported", "stage":"shielded-composition"}));
        }
        let change = ((-tx.sapling_value_balance() + -tx.orchard_value_balance())?
            + -tx.ironwood_value_balance())?;
        let change = (change + -tx.nsm_value_balance())?;
        let balance = match parent.add_chain_value_pool_change(change) {
            Ok(x) => x,
            Err(_) => return Ok(json!({"status":"refused", "stage":"chain-value-balance"})),
        };
        let balances: Vec<i64> = balance
            .to_bytes()
            .chunks_exact(8)
            .map(|x| i64::from_le_bytes(x.try_into().expect("eight bytes")))
            .collect();
        let mut sapling_tree = zebra_chain::sapling::tree::NoteCommitmentTree::default();
        let mut orchard_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
        let mut ironwood_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
        for c in initial_ironwood {
            ironwood_tree.append(c)?;
        }
        for c in tx.sapling_note_commitments() {
            sapling_tree.append(c)?;
        }
        for c in tx.orchard_note_commitments() {
            orchard_tree.append(
                Option::<pallas::Base>::from(pallas::Base::from_repr(c.to_bytes()))
                    .expect("parsed commitment"),
            )?;
        }
        for c in tx.ironwood_note_commitments() {
            ironwood_tree.append(
                Option::<pallas::Base>::from(pallas::Base::from_repr(c.to_bytes()))
                    .expect("parsed commitment"),
            )?;
        }
        let mut ironwood_leaves = req.ironwood_leaves;
        ironwood_leaves.extend(ironwood_commitments.iter().cloned());
        req.nullifiers.add_events(
            &sapling_nullifiers,
            &orchard_nullifiers,
            &ironwood_nullifiers,
        );
        return Ok(
            json!({"status":"ok", "scope":"standalone-shielded-tree-effects",
            "native_events": {
                "sapling":{"nullifiers":sapling_nullifiers,"commitments":sapling_commitments,"anchors":sapling_anchors},
                "orchard":{"nullifiers":orchard_nullifiers,"commitments":orchard_commitments,"anchor":orchard_anchor},
                "ironwood":{"nullifiers":ironwood_nullifiers,"commitments":ironwood_commitments,"anchor":ironwood_anchor}
            },
            "native_trees":{
                "sapling":{"count":sapling_tree.count(),"root":hex::encode(sapling_tree.hash())},
                "orchard":{"count":orchard_tree.count(),"root":hex::encode(<[u8;32]>::from(orchard_tree.root()))},
                "ironwood":{"count":ironwood_tree.count(),"root":hex::encode(<[u8;32]>::from(ironwood_tree.root()))}
            },
            "coins":coins.into_values().collect::<Vec<_>>(), "balances":balances,
            "ironwood_leaves":ironwood_leaves, "history":req.history,
            "folded_nullifiers":req.nullifiers, "carried_anchors":req.anchors}),
        );
    }
    if tx.is_coinbase() {
        return Ok(json!({"status":"unsupported", "stage":"coinbase"}));
    }
    let version = u32::from_le_bytes(raw[..4].try_into()?) & 0x7fff_ffff;
    if !(5..=7).contains(&version) {
        return Ok(json!({"status":"unsupported", "stage":"version"}));
    }
    let mut spent = Vec::new();
    let mut transparent_delta = 0i64;
    let legacy = tx
        .inputs()
        .into_iter()
        .filter_map(|x| x.outpoint())
        .map(|x| (x, "legacy"));
    let pq = tx.pq_spent_outpoints().map(|x| (x, "pq"));
    for (outpoint, kind) in legacy.chain(pq) {
        let hash = hex::encode(outpoint.hash.0);
        let Some(coin) = coins.remove(&key(&hash, outpoint.index)) else {
            return Ok(json!({"status":"precondition", "stage":"missing-coin"}));
        };
        if coin.kind != kind {
            return Ok(json!({"status":"precondition", "stage":"coin-kind"}));
        }
        transparent_delta = transparent_delta
            .checked_sub(coin.value)
            .ok_or_else(|| anyhow::anyhow!("delta overflow"))?;
        spent.push(coin);
    }
    let hash = hex::encode(tx.hash().0);
    let outputs = tx.outputs();
    let legacy_count = outputs.len();
    for (index, out) in outputs.into_iter().enumerate() {
        let coin = Coin {
            hash: hash.clone(),
            index: index as u32,
            kind: "legacy".into(),
            value: out.value.zatoshis(),
            lock: hex::encode(out.lock_script.as_raw_bytes()),
            height: req.height,
            coinbase: false,
            creator_version: version,
        };
        transparent_delta = transparent_delta
            .checked_add(coin.value)
            .ok_or_else(|| anyhow::anyhow!("delta overflow"))?;
        if coins.insert(key(&hash, coin.index), coin).is_some() {
            bail!("created outpoint collision");
        }
    }
    for (i, out) in tx.pq_outputs().into_iter().enumerate() {
        let coin = Coin {
            hash: hash.clone(),
            index: (legacy_count + i) as u32,
            kind: "pq".into(),
            value: out.value.zatoshis(),
            lock: hex::encode(out.lock.lookup_key()),
            height: req.height,
            coinbase: false,
            creator_version: version,
        };
        transparent_delta = transparent_delta
            .checked_add(coin.value)
            .ok_or_else(|| anyhow::anyhow!("delta overflow"))?;
        if coins.insert(key(&hash, coin.index), coin).is_some() {
            bail!("created outpoint collision");
        }
    }
    let amount: Amount<NegativeAllowed> = transparent_delta.try_into()?;
    let nsm = tx.nsm_value_balance().nsm_amount().zatoshis();
    let change = (ValueBalance::from_transparent_amount(amount) + (-tx.nsm_value_balance()))?;
    let balance = match parent.add_chain_value_pool_change(change) {
        Ok(x) => x,
        Err(_) => return Ok(json!({"status":"refused", "stage":"chain-value-balance"})),
    };
    let result_balances: Vec<i64> = balance
        .to_bytes()
        .chunks_exact(8)
        .map(|x| i64::from_le_bytes(x.try_into().expect("eight bytes")))
        .collect();
    Ok(
        json!({"status":"ok", "scope":"standalone-transparent-effects", "txid":hash, "version":version,
        "spent":spent, "coins":coins.into_values().collect::<Vec<_>>(), "balances":result_balances,
        "history":req.history, "ironwood_leaves":req.ironwood_leaves,
        "folded_nullifiers":req.nullifiers, "carried_anchors":req.anchors,
        "native_tx_nsm_delta":nsm, "folded_chain_transparent_delta":transparent_delta}),
    )
}
