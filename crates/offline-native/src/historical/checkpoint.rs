use std::{
    fs::{self, File},
    io::{BufRead, BufReader, BufWriter, Read, Write},
    future::Future,
    sync::Arc,
    time::Duration,
};

use futures::{stream::FuturesUnordered, StreamExt};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use tokio::{sync::oneshot, task::JoinHandle, time::timeout};
use tower::{buffer::Buffer, util::BoxService, Service, ServiceExt};
use validation_core::historical::{LoadedProfile, PrefixEntry};
use zebra_chain::{block::{Block, Hash, Height}, parameters::Network};
use zebra_consensus::{block::Request as BlockRequest, router, RouterError};
use zebra_node_services::mempool;
use zebra_state::{CheckpointVerifiedBlock, Request, Response};

use super::{
    engine::{checked_prefix_block, display_hash, persist_raw, Arguments, StateService},
    snapshot::Collector,
};

const MAX_INDEX_LINE_BYTES: usize = 32 * 1024;
const RANGE_TIMEOUT: Duration = Duration::from_secs(120);

/// The public production router owns the private, unmodified checkpoint verifier.
pub(super) struct Router {
    service: Buffer<BoxService<BlockRequest, Hash, RouterError>, BlockRequest>,
    task: JoinHandle<()>,
    maximum: Height,
}

impl Router {
    pub(super) async fn new(network: &Network, state: StateService) -> Self {
        let (sender, receiver) = oneshot::channel::<
            Buffer<BoxService<mempool::Request, mempool::Response, zebra_consensus::BoxError>, mempool::Request>
        >();
        // Checkpoint admission has no mempool dependency; unexpected use fails closed.
        drop(sender);
        let (service, transactions, tasks, maximum) = router::init(
            zebra_consensus::Config { checkpoint_sync: true, ..Default::default() },
            network, state, receiver,
        ).await;
        drop(transactions);
        Self { service, task: tasks.state_checkpoint_verify_handle, maximum }
    }

    pub(super) async fn queue(&mut self, block: Arc<Block>)
        -> Result<impl Future<Output = Result<Hash, String>> + Send + 'static, String>
    {
        let height = block.coinbase_height().ok_or("checkpoint input lacks a coinbase height")?;
        if height > self.maximum {
            return Err("checkpoint input would enter the router's semantic path".into());
        }
        let service = timeout(RANGE_TIMEOUT, self.service.ready()).await
            .map_err(|_| "checkpoint service readiness timed out".to_owned())?
            .map_err(|error| format!("checkpoint service readiness: {error}"))?;
        let future = service.call(BlockRequest::Commit(block));
        Ok(async move { future.await.map_err(|error| format!("original checkpoint router: {error}")) })
    }
}

impl Drop for Router {
    fn drop(&mut self) { self.task.abort(); }
}

/// Admit original Mainnet bytes using Zebra's unmodified official checkpoints.
/// The auxiliary state reaches the next actual checkpoint; the handoff state
/// receives only its already-verified prefix, never the lookahead blocks.
pub(super) async fn replay_mainnet(
    arguments: &Arguments,
    loaded: &LoadedProfile,
    prefix: &[PrefixEntry],
    state: StateService,
    collector: &mut Collector,
) -> Result<Value, String> {
    let network = Network::Mainnet;
    let checkpoints = network.checkpoint_list();
    let target = checkpoints.min_height_in_range(Height(arguments.parent_height)..)
        .ok_or_else(|| "official Mainnet checkpoints do not cover the requested parent".to_owned())?;
    let official_hash = checkpoints.hash(target)
        .ok_or_else(|| "selected official checkpoint has no hash".to_owned())?;
    let auxiliary_path = arguments.state_dir.join("official-checkpoint-admission");
    let config = zebra_state::Config {
        cache_dir: auxiliary_path,
        ephemeral: false,
        should_backup_non_finalized_state: true,
        delete_old_database: false,
        debug_skip_non_finalized_state_backup_task: true,
        ..Default::default()
    };
    let (auxiliary, _read_auxiliary, _, _) = zebra_state::init(config, &network, target, 1).await;
    let mut verifier = Router::new(&network, Buffer::new(auxiliary, 1)).await;
    let index_path = arguments.lookahead_root.join("prefix.index.jsonl");
    let mut reader = BufReader::new(File::open(&index_path)
        .map_err(|error| format!("opening original Mainnet checkpoint index {}: {error}", index_path.display()))?);
    let mut line = Vec::new();
    let mut original_index_digest = Sha256::new();
    let mut retained_index = BufWriter::new(File::options().create_new(true).write(true)
        .open(arguments.evidence_dir.join("original-lookahead.index.jsonl"))
        .map_err(|error| format!("creating original lookahead index: {error}"))?);
    let mut ranges = BufWriter::new(File::options().create_new(true).write(true)
        .open(arguments.evidence_dir.join("observed-official-ranges.jsonl"))
        .map_err(|error| format!("creating official checkpoint observations: {error}"))?);
    let mut next_height = 0_u32;
    let mut range_count = 0_u64;
    for (end, checkpoint_hash) in checkpoints.iter_cloned().take_while(|(height, _)| *height <= target) {
        let start = next_height;
        let mut pending = FuturesUnordered::new();
        let mut raw_digest = Sha256::new();
        loop {
            line.clear();
            let bytes = (&mut reader).take((MAX_INDEX_LINE_BYTES + 1) as u64).read_until(b'\n', &mut line)
                .map_err(|error| format!("reading original Mainnet index at {next_height}: {error}"))?;
            if bytes == 0 || bytes > MAX_INDEX_LINE_BYTES || line.last() != Some(&b'\n') {
                return Err(format!("original Mainnet index has no bounded complete row at {next_height}"));
            }
            let entry: PrefixEntry = serde_json::from_slice(&line)
                .map_err(|error| format!("decoding original Mainnet index at {next_height}: {error}"))?;
            if entry.height != next_height {
                return Err(format!("original Mainnet index is not contiguous at {next_height}"));
            }
            original_index_digest.update(&line);
            let (block, raw) = checked_prefix_block(&loaded.document, &loaded.genesis_raw,
                &arguments.lookahead_root, &entry)?;
            if entry.height <= arguments.parent_height {
                if prefix.get(entry.height as usize) != Some(&entry) {
                    return Err(format!("Mainnet checkpoint input differs from the retained historical prefix at {}", entry.height));
                }
            } else {
                retained_index.write_all(&line).map_err(|error| format!("retaining exact lookahead row: {error}"))?;
                let destination = arguments.evidence_dir.join("lookahead").join(&entry.path);
                fs::create_dir_all(destination.parent().ok_or("lookahead path has no parent")?)
                    .map_err(|error| format!("creating lookahead directory: {error}"))?;
                persist_raw(&destination, &raw)?;
            }
            raw_digest.update(entry.height.to_le_bytes());
            raw_digest.update(entry.block_hash.as_bytes());
            raw_digest.update(entry.raw_sha256.as_bytes());
            let expected = block.hash();
            let future = verifier.queue(block).await?;
            pending.push(async move {
                let observed = future.await.map_err(|error| format!("official checkpoint admission at {}: {error}", entry.height))?;
                if observed != expected {
                    return Err(format!("official checkpoint verifier returned a different hash at {}", entry.height));
                }
                Ok::<_, String>(entry.height)
            });
            if next_height == end.0 { break; }
            next_height = next_height.checked_add(1).ok_or("Mainnet checkpoint height overflow")?;
        }
        let verified_count = timeout(RANGE_TIMEOUT, async {
            let mut count = 0_u64;
            while let Some(result) = pending.next().await {
                result?;
                count += 1;
            }
            Ok::<_, String>(count)
        }).await.map_err(|_| format!("official Mainnet checkpoint range {start}..={} timed out", end.0))??;
        if verified_count != u64::from(end.0 - start) + 1 {
            return Err("official checkpoint range omitted a submitted raw block".into());
        }
        serde_json::to_writer(&mut ranges, &json!({
            "startHeight": start, "endHeight": end.0,
            "officialCheckpointHash": display_hash(checkpoint_hash),
            "observedSuccessfulFutures": verified_count,
            "indexedRawIdentitiesSha256": hex::encode(raw_digest.finalize()),
            "verification": "original Zebra router::init checkpoint path; auxiliary state commit completed",
        })).map_err(|error| format!("encoding official checkpoint observation: {error}"))?;
        ranges.write_all(b"\n").and_then(|_| ranges.flush())
            .map_err(|error| format!("retaining official checkpoint observation: {error}"))?;
        range_count += 1;
        next_height = end.0.checked_add(1).ok_or("Mainnet checkpoint height overflow")?;
    }
    retained_index.flush().map_err(|error| format!("flushing retained lookahead index: {error}"))?;
    for entry in prefix {
        let (block, _) = checked_prefix_block(&loaded.document, &loaded.genesis_raw, &arguments.corpus_root, entry)?;
        let expected = block.hash();
        let response = timeout(RANGE_TIMEOUT, state.clone().oneshot(
            Request::CommitCheckpointVerifiedBlock(CheckpointVerifiedBlock::from(block.clone()))))
            .await.map_err(|_| format!("materializing verified Mainnet prefix at {} timed out", entry.height))?
            .map_err(|error| format!("materializing verified Mainnet prefix at {}: {error}", entry.height))?;
        if !matches!(response, Response::Committed(hash) if hash == expected) {
            return Err(format!("Mainnet prefix materialization returned a different result at {}", entry.height));
        }
        collector.push(entry.height, &entry.block_hash, true, block)?;
    }
    Ok(json!({
        "mode": "original-mainnet-official-sparse-checkpoint-ranges",
        "historicalParentHeight": arguments.parent_height,
        "officialEndHeight": target.0,
        "officialEndHash": display_hash(official_hash),
        "observedRanges": range_count,
        "lookaheadBlocks": target.0 - arguments.parent_height,
        "originalIndexThroughOfficialEndSha256": hex::encode(original_index_digest.finalize()),
        "materializedPrefixBlocks": prefix.len(),
        "preCanopyFullValidation": false,
    }))
}
