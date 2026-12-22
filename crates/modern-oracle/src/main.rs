//! Serial, process-private Zebra validation. No peer, mempool, proposal or external state input.
mod classify;
use classify::classify;
mod network;
mod state;

use std::{
    io::{self, BufRead, Write},
    sync::Arc,
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use tokio::{sync::oneshot, time::timeout};
use tower::{buffer::Buffer, util::BoxService, ServiceExt};
use zebra_chain::{
    block::{Block, Hash, Height},
    parameters::{Network, NetworkUpgrade},
    serialization::{ZcashDeserialize, ZcashSerialize},
    transition,
};
use zebra_consensus::{router, BoxError, Request, RouterError};
use zebra_node_services::mempool;
use zebra_state::ReadStateService;

type Router = Buffer<BoxService<Request, Hash, RouterError>, Request>;
type Mempool = Buffer<BoxService<mempool::Request, mempool::Response, BoxError>, mempool::Request>;
const LAST_CHECKPOINT: usize = 105;
const DEADLINE: Duration = Duration::from_secs(120);

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Frame {
    source_hex: String,
    received_at: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Boot {
    profile: Value,
    prefix: Vec<Frame>,
    probes: Vec<String>,
    trace: bool,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
enum Command {
    Commit(Frame),
    Invalidate,
    Reconsider,
}

fn decode(raw: &[u8]) -> Result<Arc<Block>> {
    let mut input = raw;
    let block = Block::zcash_deserialize(&mut input)?;
    ensure!(input.is_empty(), "trailing block bytes");
    ensure!(
        block.zcash_serialize_to_vec()? == raw,
        "round trip changed input"
    );
    Ok(Arc::new(block))
}

fn identity(block: &Block, network: &Network) -> Result<Value> {
    let epoch = block
        .coinbase_height()
        .map(|h| NetworkUpgrade::current(network, h));
    let mut rows = Vec::with_capacity(block.transactions.len());
    for (i, tx) in block.transactions.iter().enumerate() {
        let bytes = tx.zcash_serialize_to_vec()?;
        rows.push(
            json!({"ordinal":i, "bytes":bytes.len(), "sha256":hex::encode(Sha256::digest(&bytes)),
            "version":tx.version(), "txid":hex::encode(tx.hash().0),
            "auth":tx.auth_digest().map(|a| hex::encode(a.0)),
            "removalBalance":i64::from(tx.nsm_value_balance().nsm_amount()),
            "branch":tx.network_upgrade().and_then(|nu| nu.branch_id()).map(u32::from)}),
        );
    }
    Ok(
        json!({"hash":block.hash().to_string(), "height":block.coinbase_height().map(|h| h.0),
        "parent":block.header.previous_block_hash.to_string(), "transactions":rows,
        "branch":epoch.and_then(|nu| nu.branch_id()).map(u32::from)}),
    )
}

async fn commit(router: &Router, block: &Arc<Block>, at: u32, trace: bool,
                sequence: usize, original: &str, detail: bool) -> Result<Value> {
    let owner = transition::begin(format!("{sequence}:{original}:{at}"), at, trace, detail);
    let result = timeout(
        DEADLINE,
        router.clone().oneshot(Request::Commit(block.clone())),
    )
    .await
    .context("commit timeout (not a consensus refusal)")?;
    let (events, operations) = owner.finish();
    let mut row = match result {
        Ok(hash) => {
            ensure!(hash == block.hash(), "commit acknowledged different block");
            json!({"status":"ok", "hash":hash.to_string()})
        }
        Err(error) => {
            let (status, stage) = classify(&error);
            json!({"status":status, "stage":stage, "error":format!("{error:?}")})
        }
    };
    row["events"] = json!(events);
    if detail {
        row["requestId"] = json!(owner.id());
        row["operations"] = json!(operations);
    }
    Ok(row)
}

async fn tip(read: &ReadStateService, chain: &[Arc<Block>]) -> Result<()> {
    let expected = (
        Height((chain.len() - 1) as u32),
        chain.last().unwrap().hash(),
    );
    timeout(Duration::from_secs(5), async {
        while read.best_tip() != Some(expected) {
            tokio::time::sleep(Duration::from_millis(2)).await;
        }
    })
    .await
    .with_context(|| format!("published tip {:?}, expected {expected:?}", read.best_tip()))?;
    Ok(())
}

fn send(value: Value) -> Result<()> {
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &value)?;
    out.write_all(b"\n")?;
    out.flush()?;
    Ok(())
}

async fn run() -> Result<()> {
    let stdin = io::stdin();
    let mut lines = stdin.lock().lines();
    let boot: Boot = serde_json::from_str(&lines.next().context("missing deployment")??)?;
    let origin = boot.prefix.len();
    ensure!(origin > LAST_CHECKPOINT, "incomplete configured prefix");
    let mut chain = Vec::with_capacity(origin + 7);
    let mut prefix = Vec::with_capacity(origin);
    for (height, frame) in boot.prefix.iter().enumerate() {
        let raw = hex::decode(&frame.source_hex)?;
        let block = decode(&raw).with_context(|| format!("decode H{height}"))?;
        ensure!(
            block.coinbase_height() == Some(Height(height as u32)),
            "prefix height"
        );
        if height == 0 {
            ensure!(
                boot.profile["consensus"]["genesis"]["rawHex"] == frame.source_hex,
                "wrong genesis"
            );
        } else {
            let parent: &Arc<Block> = &chain[height - 1];
            ensure!(
                block.header.previous_block_hash == parent.hash(),
                "broken prefix at H{height}"
            );
        }
        prefix.push(json!({"height":height, "sha256":hex::encode(Sha256::digest(&raw)),
            "receivedAt":frame.received_at, "route":if height <= LAST_CHECKPOINT {"checkpoint"} else {"full"}}));
        chain.push(block);
    }
    let checkpoints = chain[..=LAST_CHECKPOINT]
        .iter()
        .enumerate()
        .map(|(i, b)| (Height(i as u32), b.hash()))
        .collect();
    let (network, parameters) = network::build(&boot.profile, checkpoints)?;
    ensure!(
        NetworkUpgrade::Nu8.activation_height(&network) == Some(Height(u32::try_from(origin)?)),
        "original prefix must end at the activation predecessor"
    );
    ensure!(!network.disable_pow(), "no proof of work");
    let config = zebra_consensus::Config::default();
    let (_, cut) = router::init_checkpoint_list(config.clone(), &network);
    ensure!(
        cut == Height(LAST_CHECKPOINT as u32),
        "unexpected checkpoint cutoff"
    );
    let freezes = config.shielded_pool_freezes(&network)?;
    let (writer, read, _tip, _change) = zebra_state::init(
        zebra_state::Config {
            ephemeral: true,
            should_backup_non_finalized_state: false,
            delete_old_database: false,
            ..Default::default()
        },
        &network,
        cut,
        freezes,
        1,
    )
    .await;
    ensure!(read.best_tip().is_none(), "expected empty state");
    let writer = Buffer::new(writer, 8);
    let (no_mempool, receiver) = oneshot::channel::<Mempool>();
    drop(no_mempool);
    let (router, _unused, tasks, limit) =
        router::init(config, &network, writer.clone(), receiver).await;
    ensure!(limit == cut, "router checkpoint drift");
    tasks.state_checkpoint_verify_handle.await?;
    for (h, block) in chain.iter().enumerate() {
        let result = commit(&router, block, boot.prefix[h].received_at, boot.trace, h,
                            prefix[h]["sha256"].as_str().unwrap(), false).await?;
        if result["status"] != "ok" {
            send(
                json!({"status":"prefix-stopped", "height":h, "parameters":parameters, "result":result, "prefix":&prefix[..h]}),
            )?;
            bail!("original prefix stopped at H{h}: {result}");
        }
        prefix[h]["result"] = result;
    }
    tip(&read, &chain).await?;
    // Observation input only. A malformed original with no decoded transactions
    // has no addressable candidate keys. Never submit the probes to the router.
    let mut probes = Vec::new();
    for source in boot.probes {
        if let Ok(block) = decode(&hex::decode(source)?) {
            probes.push(block);
        }
    }
    let initial = state::capture(&read, &network, &chain, &probes).await?;
    send(
        json!({"status":"initialized", "parameters":parameters, "prefix":prefix, "observed":initial,
        "checkpointThrough":cut.0, "trace":boot.trace, "maxBlockBytes":zebra_chain::block::MAX_BLOCK_BYTES}),
    )?;
    let mut removed = None;
    for (index, line) in lines.enumerate() {
        let command = line?;
        let mut row = match serde_json::from_str::<Command>(&command)? {
            Command::Commit(frame) => {
                let raw = hex::decode(frame.source_hex)?;
                let original = hex::encode(Sha256::digest(&raw));
                let mut row = match decode(&raw) {
                    Ok(block) => {
                        let id = identity(&block, &network)?;
                        let mut result =
                            commit(&router, &block, frame.received_at, boot.trace,
                                   origin + index, &original, true).await?;
                        result["identity"] = id;
                        if result["status"] == "ok" {
                            ensure!(
                                block.header.previous_block_hash == chain.last().unwrap().hash(),
                                "not a tip extension"
                            );
                            chain.push(block);
                        }
                        result
                    }
                    Err(e) => {
                        json!({"status":"rejected", "stage":"codec", "error":format!("{e:?}"), "events":[]})
                    }
                };
                row["sha256"] = json!(original);
                row["receivedAt"] = json!(frame.received_at);
                row
            }
            Command::Invalidate => {
                ensure!(
                    chain.len() > origin && removed.is_none(),
                    "no detachable tip"
                );
                let hash = chain.last().unwrap().hash();
                let result = timeout(
                    DEADLINE,
                    writer
                        .clone()
                        .oneshot(zebra_state::Request::InvalidateBlock(hash)),
                )
                .await?
                .map_err(|e| anyhow::anyhow!("invalidate: {e:?}"))?;
                ensure!(
                    matches!(result, zebra_state::Response::Invalidated(h) if h == hash),
                    "unexpected invalidation"
                );
                removed = chain.pop();
                json!({"status":"invalidated", "hash":hash.to_string()})
            }
            Command::Reconsider => {
                let block = removed.take().context("nothing to restore")?;
                let hash = block.hash();
                let result = timeout(
                    DEADLINE,
                    writer
                        .clone()
                        .oneshot(zebra_state::Request::ReconsiderBlock(hash)),
                )
                .await?
                .map_err(|e| anyhow::anyhow!("reconsider: {e:?}"))?;
                ensure!(
                    matches!(result, zebra_state::Response::Reconsidered(h) if h == [hash]),
                    "unexpected restoration"
                );
                chain.push(block);
                json!({"status":"reconsidered", "hash":hash.to_string()})
            }
        };
        tip(&read, &chain).await?;
        row["observed"] = state::capture(&read, &network, &chain, &probes).await?;
        send(row)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::transition;
    use std::{sync::mpsc, thread};

    #[test]
    fn late_callback_is_not_owned_by_the_next_request() {
        let early = transition::begin("early".into(), 1, true, true);
        let delayed = transition::Script {
            tx: early.transaction(3, [0; 32]), pool: "Pq", index: 1, context: [8; 32],
        };
        let (go, wait) = mpsc::sync_channel(0);
        let callback = thread::spawn(move || {
            wait.recv().unwrap();
            delayed.run(|| zebra_script::conformance_no_signature().unwrap())
        });
        early.note(format_args!("early failure"));
        assert!(early.finish().1.is_empty());
        let next = transition::begin("next".into(), 2, true, true);
        go.send(()).unwrap();
        assert!(callback.join().unwrap());
        let local = transition::Script {
            tx: next.transaction(2, [1; 32]), pool: "Pq", index: 3, context: [9; 32],
        };
        assert!(local.run(|| zebra_script::conformance_no_signature()).unwrap());
        let (_, events) = next.finish();
        let data = serde_json::to_value(&events).unwrap();
        assert_eq!(events.len(), 1);
        assert_eq!(data[0]["event"], "checker");
        assert_eq!(data[0]["request"], "next");
        assert_eq!(data[0]["occurrence"], 2);
        assert_eq!(data[0]["index"], 3);
    }
}

fn main() -> Result<()> {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(4)
        .enable_all()
        .build()?
        .block_on(run())
}
