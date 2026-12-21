//! Supplied late configured cut. Typed inventory and publication are first-party;
//! original codec, transaction IDs, fees, installation and frontier are SDK calls.
use anyhow::{ensure, Context, Result};
use orchard::tree::MerkleHashOrchard;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::Cursor,
};
use zcash_primitives::merkle_tree::{read_frontier_v1, write_frontier_v1};
use zebra_chain::{
    amount::NonNegative,
    block::{Block, Height},
    parameters::subsidy,
    serialization::ZcashDeserialize,
    transparent,
    value_balance::ValueBalance,
};

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Payload {
    Legacy {
        value: i64,
        #[serde(rename = "scriptPubKey")]
        script: String,
    },
    Pq {
        value: i64,
        format: u8,
        scheme: u8,
        commitment: String,
    },
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Coin {
    hash: String,
    index: u32,
    coinbase: bool,
    created: u32,
    version: u32,
    creator: Option<u32>,
    payload: Payload,
}
#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Tree {
    active: bool,
    root: String,
    frontier: String,
    leaf_count: u64,
    value_balance: i64,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    block: String,
    height: u32,
    tip: String,
    coins: Vec<Coin>,
    balances: [i64; 8],
    anchors: Vec<String>,
    nullifiers: Vec<String>,
    ironwood: Tree,
}

fn display(mut word: [u8; 32]) -> String {
    word.reverse();
    hex::encode(word)
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let mut r: Request = serde_json::from_value(input)?;
    if !(600..=602).contains(&r.height) {
        return Ok(json!({"status":"unsupported","stage":"cut"}));
    }
    let net = super::economics::network("configured", r.height)?.context("network")?;
    let bytes = hex::decode(r.block)?;
    let mut cursor = Cursor::new(bytes.as_slice());
    let block = match Block::zcash_deserialize(&mut cursor) {
        Ok(b) if cursor.position() == bytes.len() as u64 => b,
        _ => return Ok(json!({"status":"refused","stage":"codec"})),
    };
    let height = Height(r.height);
    if block.header.previous_block_hash.to_string() != r.tip
        || block.coinbase_height() != Some(height)
    {
        return Ok(json!({"status":"precondition","stage":"link"}));
    }
    let mut raw = [0; 64];
    for (dst, amount) in raw.chunks_exact_mut(8).zip(r.balances) {
        dst.copy_from_slice(&amount.to_le_bytes());
    }
    let parent = ValueBalance::<NonNegative>::from_bytes(&raw)?;
    let frontier = hex::decode(&r.ironwood.frontier)?;
    let mut reader = &frontier[..];
    let mut tree = read_frontier_v1::<MerkleHashOrchard, _>(&mut reader)?;
    if !r.ironwood.active
        || tree.tree_size() != r.ironwood.leaf_count
        || !reader.is_empty()
        || display(tree.root().to_bytes()) != r.ironwood.root
        || r.balances[5] != r.ironwood.value_balance
    {
        return Ok(json!({"status":"precondition","stage":"frontier"}));
    }
    let mut coins = BTreeMap::new();
    for c in r.coins {
        ensure!(
            c.creator.is_none()
                && c.created < r.height
                && coins.insert((c.hash.clone(), c.index), c).is_none(),
            "invalid parent inventory"
        );
    }
    let mut anchors: BTreeSet<_> = r.anchors.into_iter().collect();
    let mut nullifiers: BTreeSet<_> = r.nullifiers.into_iter().collect();
    let mut utxos = HashMap::new();
    let mut rows = Vec::new();
    for (ordinal, tx) in block.transactions.iter().enumerate() {
        if tx.has_sprout_joinsplit_data()
            || tx.has_sapling_shielded_data()
            || tx.has_orchard_shielded_data()
        {
            return Ok(json!({"status":"unsupported","stage":"pool-or-input"}));
        }
        let mut spent = Vec::new();
        let legacy = tx
            .inputs()
            .into_iter()
            .filter_map(|i| i.outpoint())
            .map(|o| (o, false));
        let pq = tx.pq_spent_outpoints().map(|o| (o, true));
        for (outpoint, is_pq) in legacy.chain(pq) {
            let Some(coin) = coins.remove(&(outpoint.hash.to_string(), outpoint.index)) else {
                return Ok(json!({"status":"precondition","stage":"missing-coin"}));
            };
            let utxo = match (&coin.payload, is_pq) {
                (Payload::Legacy { value, script }, false) => {
                    let output = transparent::Output::new(
                        (*value).try_into()?,
                        transparent::Script::new(&hex::decode(script)?),
                    );
                    transparent::Utxo::new(output, Height(coin.created), coin.coinbase)
                }
                (
                    Payload::Pq {
                        value,
                        format,
                        scheme,
                        commitment,
                    },
                    true,
                ) => {
                    let mut raw = [0; 32];
                    hex::decode_to_slice(commitment, &mut raw)?;
                    raw.reverse();
                    let lock = transparent::PqLock {
                        format: transparent::PqFormat::from_u8(*format),
                        scheme: transparent::PqScheme::from_u8(*scheme),
                        commitment: raw,
                    };
                    transparent::Utxo::new_pq(
                        transparent::PqOutput::new((*value).try_into()?, lock),
                        Height(coin.created),
                        coin.coinbase,
                    )
                }
                _ => return Ok(json!({"status":"precondition","stage":"coin-kind"})),
            };
            ensure!(utxos.insert(outpoint, utxo).is_none(), "repeated outpoint");
            spent.push(coin);
        }
        let hash = tx.hash().to_string();
        let legacy = tx.outputs().into_iter().map(|o| Payload::Legacy {
            value: o.value.zatoshis(),
            script: hex::encode(o.lock_script.as_raw_bytes()),
        });
        let pq = tx.pq_outputs().into_iter().map(|o| Payload::Pq {
            value: o.value.zatoshis(),
            format: o.lock.format.to_u8(),
            scheme: o.lock.scheme.to_u8(),
            commitment: display(o.lock.commitment),
        });
        let mut made = Vec::new();
        for (index, payload) in legacy.chain(pq).enumerate() {
            let c = Coin {
                hash: hash.clone(),
                index: index as u32,
                created: r.height,
                coinbase: tx.is_coinbase(),
                version: tx.version(),
                creator: Some(ordinal as u32),
                payload,
            };
            made.push(serde_json::to_value(&c)?);
            ensure!(
                coins.insert((hash.clone(), c.index), c).is_none(),
                "output collision"
            );
        }
        for action in tx.ironwood_actions() {
            if !nullifiers.insert(display(action.nullifier().to_bytes())) {
                return Ok(json!({"status":"precondition","stage":"nullifier"}));
            }
        }
        for cm in tx.ironwood_note_commitments() {
            let leaf =
                Option::<MerkleHashOrchard>::from(MerkleHashOrchard::from_bytes(&cm.to_bytes()))
                    .context("noncanonical commitment")?;
            ensure!(tree.append(leaf), "tree capacity");
        }
        rows.push(json!({"hash":hash,"version":tx.version(),"coinbase":tx.is_coinbase(),"spent":spent,"created":made}));
    }
    let total = subsidy::block_subsidy_with_parent_pools(height, &net, parent)?;
    let deferred = subsidy::subsidy_is_valid(&block, &net, total)?;
    let (change, fees) = block.chain_value_pool_change_and_fees(&utxos, deferred, &net, parent)?;
    let fees = fees.context("NU7 fees unavailable")?;
    let valid =
        subsidy::miner_fees_are_valid(&block.transactions[0], height, fees, total, deferred, &net)
            .is_ok();
    let installed = parent.add_chain_value_pool_change(change)?;
    let balances: Vec<_> = installed
        .to_bytes()
        .chunks_exact(8)
        .map(|a| i64::from_le_bytes(a.try_into().expect("eight bytes")))
        .collect();
    let mut wire = Vec::new();
    write_frontier_v1(&mut wire, &tree)?;
    r.ironwood.frontier = hex::encode(wire);
    r.ironwood.leaf_count = tree.tree_size();
    r.ironwood.root = display(tree.root().to_bytes());
    r.ironwood.value_balance = balances[5];
    anchors.insert(r.ironwood.root.clone());
    let retained: Vec<_> = coins
        .into_values()
        .map(|mut c| {
            c.creator = None;
            c
        })
        .collect();
    Ok(
        json!({"status":"ok","tip":block.hash().to_string(),"coins":retained,"rows":rows,
        "fees":fees.zatoshis(),"subsidy":total.zatoshis(),"minerClaim":valid,"balances":balances,
        "ironwood":r.ironwood,"anchors":anchors,"nullifiers":nullifiers}),
    )
}
