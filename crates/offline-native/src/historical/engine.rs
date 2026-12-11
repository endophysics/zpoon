use std::{
    fs::{self, File},
    io::{BufRead, Read, Write},
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use tokio::time::timeout;
use tower::{buffer::Buffer, util::BoxService, ServiceExt};
use validation_core::historical::{
    resolve_corpus_path, validate_hex, HistoricalProfile, LoadedProfile, NetworkKind, PrefixEntry,
};
use zebra_chain::{
    block::{Block, Hash, Height},
    parameters::{Network, NetworkUpgrade},
    serialization::{BytesInDisplayOrder, ZcashDeserialize, ZcashSerialize},
};
use zebra_consensus::{
    block::{check, Request as BlockRequest, SemanticBlockVerifier, VerifyBlockError},
    transaction::BlockTxVerifier,
};
use zebra_state::{CommitBlockError, ReadStateService, Request as StateRequest, Response as StateResponse};

use super::{checkpoint, profile, snapshot::{self, Collector, CommittedBlock, Snapshot}};

const MAX_BLOCK_BYTES: usize = 2_000_000;
const PREFIX_LINE_BYTES: usize = 32 * 1024;
const CHECKPOINT_TIMEOUT: Duration = Duration::from_secs(120);
const SEMANTIC_TIMEOUT: Duration = Duration::from_secs(180);

pub(super) type StateService = Buffer<BoxService<StateRequest, StateResponse, zebra_state::BoxError>, StateRequest>;

pub struct Engine {
    loaded: LoadedProfile,
    network: Network,
    prefix: Vec<PrefixEntry>,
    state: StateService,
    read_state: ReadStateService,
    parent_height: u32,
    parent_hash: String,
    candidates: Vec<CommittedBlock>,
    candidate_dir: PathBuf,
    collector: Collector,
    attempts: u64,
    admission: Value,
}

#[derive(Debug)]
pub enum InitError {
    Unsupported(profile::UnsupportedProfile),
    Operational(String),
}

impl Engine {
    pub async fn initialize(arguments: &Arguments) -> Result<Self, InitError> {
        let loaded = LoadedProfile::load(&arguments.profile)
            .map_err(|error| InitError::Operational(format!("loading historical profile: {error}")))?;
        let prefix = load_prefix(&arguments.prefix_index, arguments.parent_height)
            .map_err(InitError::Operational)?;
        let checkpoints = prefix_checkpoints(&prefix)
            .map_err(InitError::Operational)?;
        let network = profile::build_network(&loaded, &checkpoints).map_err(InitError::Unsupported)?;
        if network.disable_pow() {
            return Err(InitError::Unsupported(profile::UnsupportedProfile(
                "configured historical reference may not disable proof of work".into(),
            )));
        }
        let expected_parent = loaded
            .document
            .consensus
            .activations
            .canopy
            .and_then(|height| height.checked_sub(1))
            .ok_or_else(|| InitError::Operational("Canopy activation cannot be height zero".into()))?;
        if arguments.parent_height != expected_parent {
            return Err(InitError::Unsupported(profile::UnsupportedProfile(format!(
                "parent height {} must be the exact Canopy parent {expected_parent}",
                arguments.parent_height
            ))));
        }
        create_fresh_dir(&arguments.evidence_dir).map_err(InitError::Operational)?;
        create_fresh_dir(&arguments.state_dir).map_err(InitError::Operational)?;
        let config = zebra_state::Config {
            cache_dir: arguments.state_dir.clone(),
            ephemeral: false,
            should_backup_non_finalized_state: true,
            delete_old_database: false,
            debug_skip_non_finalized_state_backup_task: true,
            ..Default::default()
        };
        let (state, read_state, _, _) = zebra_state::init(
            config,
            &network,
            Height(arguments.parent_height),
            1,
        )
        .await;
        let state = Buffer::new(state, 1);
        let mut collector = Collector::new(&network);
        let admission = if loaded.document.network.kind == NetworkKind::Mainnet {
            checkpoint::replay_mainnet(arguments, &loaded, &prefix, state.clone(), &mut collector)
                .await.map_err(InitError::Operational)?
        } else {
            replay_prefix(&loaded.document, &loaded.genesis_raw, &arguments.corpus_root, &prefix,
                &network, state.clone(), &mut collector).await.map_err(InitError::Operational)?;
            json!({"mode":"configured-network-explicit-original-checkpoints",
                "observedCheckpointFutures":prefix.len(),"materializedPrefixBlocks":prefix.len(),
                "preCanopyFullValidation":false})
        };

        let parent_hash = prefix
            .last()
            .map(|entry| entry.block_hash.clone())
            .ok_or_else(|| InitError::Operational("empty historical prefix".into()))?;
        let candidate_dir = arguments.state_dir.join("candidates");
        fs::create_dir(&candidate_dir).map_err(|error| {
            InitError::Operational(format!("creating {}: {error}", candidate_dir.display()))
        })?;
        Ok(Self {
            loaded,
            network,
            prefix,
            state,
            read_state,
            parent_height: arguments.parent_height,
            parent_hash,
            candidates: Vec::new(),
            candidate_dir,
            collector,
            attempts: 0,
            admission,
        })
    }

    pub fn profile(&self) -> &HistoricalProfile {
        &self.loaded.document
    }

    pub fn profile_sha256(&self) -> &str {
        &self.loaded.sha256
    }

    pub fn parent_height(&self) -> u32 {
        self.parent_height
    }

    pub fn parent_hash(&self) -> &str {
        &self.parent_hash
    }

    pub fn admission(&self) -> &Value { &self.admission }

    #[cfg(feature = "fixture-factory")]
    pub fn network(&self) -> &Network { &self.network }

    /// Independent Zebra template data for the bounded fixture generator.
    /// The candidate validator cannot call this path.
    #[cfg(feature = "fixture-factory")]
    pub async fn candidate_template(&self) -> Result<CandidateTemplate, String> {
        if self.unsupported_nu8_height().is_some() {
            return Err("unsupported nu8 candidate template".into());
        }
        let zebra_state::ReadResponse::ChainInfo(info) =
            snapshot::state_request(&self.read_state, zebra_state::ReadRequest::ChainInfo).await?
        else {
            return Err("Zebra returned no template chain information".into());
        };
        Ok(CandidateTemplate {
            parent_hash: info.tip_hash,
            candidate_height: Height(info.tip_height.0.checked_add(1).ok_or("template height overflow")?),
            expected_difficulty: info.expected_difficulty,
            // The target is derived by Zebra for this exact timestamp; fixture generation must
            // keep later timestamps within the exported bound.
            time: info.cur_time.to_chrono(),
            max_time: info.max_time.to_chrono(),
            parent_history_root: info.chain_history_root.ok_or("template requires Heartwood-or-later parent history")?,
            parent_pools: info.chain_value_pools,
        })
    }

    /// Capability is selected from retained committed state, never from candidate bytes.
    pub fn unsupported_nu8_height(&self) -> Option<u32> {
        let expected = self.candidates.last()
            .map(|candidate| candidate.height.saturating_add(1))
            .unwrap_or_else(|| self.parent_height.saturating_add(1));
        self.loaded.document.consensus.activations.unsupported_nu8_at(expected).then_some(expected)
    }

    pub async fn validate(&mut self, raw: Vec<u8>, commit: bool) -> CandidateResult {
        if let Some(height) = self.unsupported_nu8_height() {
            return CandidateResult::Unsupported { height, reason: "nu8" };
        }
        let block = match parse_canonical_block(&raw) {
            Ok(block) => block,
            Err(error) => return CandidateResult::Rejected { reason: error },
        };
        let expected = self.candidates.last()
            .map(|candidate| candidate.height.saturating_add(1))
            .unwrap_or_else(|| self.parent_height.saturating_add(1));
        let upgrade = NetworkUpgrade::current(&self.network, Height(expected));
        if !profile::supports_upgrade(&self.loaded.document, upgrade) {
            return CandidateResult::Unsupported { height: expected, reason: "nu7" };
        }
        let Some(height) = block.coinbase_height() else {
            return CandidateResult::Rejected {
                reason: "candidate has no coinbase height".into(),
            };
        };
        if height.0 != expected {
            return CandidateResult::Rejected {
                reason: format!("candidate height {} is not the next canonical height {expected}", height.0),
            };
        }
        let block_hash = display_hash(block.hash());
        let raw_sha256 = hex::encode(Sha256::digest(&raw));
        self.attempts = match self.attempts.checked_add(1) {
            Some(attempt) => attempt,
            None => return CandidateResult::Operational { reason: "candidate observation counter overflow".into() },
        };
        let path = self.candidate_dir.join(format!("{:010}-{:010}-{raw_sha256}.raw", self.attempts, height.0));
        if let Err(error) = persist_raw(&path, &raw) {
            return CandidateResult::Operational {
                reason: format!("persisting candidate observation: {error}"),
            };
        }
        if !commit {
            if let Err(error) = check::difficulty_is_valid(&block.header, &self.network, &height, &block.hash()) {
                return CandidateResult::Rejected { reason: error.to_string() };
            }
            if let Err(error) = check::equihash_solution_is_valid(&block.header) {
                return CandidateResult::Rejected { reason: error.to_string() };
            }
        }
        let transactions = Buffer::new(BlockTxVerifier::new(&self.network, self.state.clone()), 1);
        let verifier = SemanticBlockVerifier::new(&self.network, self.state.clone(), transactions);
        let request = if commit { BlockRequest::Commit(block.clone()) } else { BlockRequest::CheckProposal(block.clone()) };
        match timeout(SEMANTIC_TIMEOUT, verifier.oneshot(request)).await {
            Err(_) => {
                CandidateResult::Operational {
                    reason: "SemanticBlockVerifier Commit timed out".into(),
                }
            }
            Ok(Ok(committed_hash)) => {
                if display_hash(committed_hash) != block_hash {
                    return CandidateResult::Operational {
                        reason: "Zebra Commit returned a hash different from the submitted raw block".into(),
                    };
                }
                if commit {
                    if let Err(reason) = self.collector.push(height.0, &block_hash, false, block) {
                        return CandidateResult::Operational { reason };
                    }
                    self.candidates.push(CommittedBlock {
                        height: height.0,
                        block_hash: block_hash.clone(),
                        raw_sha256,
                    });
                }
                CandidateResult::Accepted { height: height.0, block_hash }
            }
            Ok(Err(error)) => {
                if operational_commit_error(&error) {
                    CandidateResult::Operational {
                        reason: format!("SemanticBlockVerifier Commit operational failure: {error:?}"),
                    }
                } else {
                    CandidateResult::Rejected {
                        reason: format!("{error:?}"),
                    }
                }
            }
        }
    }

    pub async fn snapshot(&self) -> Result<Snapshot<'_>, String> {
        snapshot::capture(
            &self.loaded.document,
            &self.loaded.sha256,
            &self.collector,
            &self.prefix,
            &self.candidates,
            &self.read_state,
        )
        .await
    }
}

#[cfg(feature = "fixture-factory")]
pub struct CandidateTemplate {
    pub parent_hash: Hash,
    pub candidate_height: Height,
    pub expected_difficulty: zebra_chain::work::difficulty::CompactDifficulty,
    pub time: chrono::DateTime<chrono::Utc>,
    pub(crate) max_time: chrono::DateTime<chrono::Utc>,
    pub parent_history_root: zebra_chain::block::ChainHistoryMmrRootHash,
    pub parent_pools: zebra_chain::value_balance::ValueBalance<zebra_chain::amount::NonNegative>,
}

pub enum CandidateResult {
    Accepted { height: u32, block_hash: String },
    Rejected { reason: String },
    Unsupported { height: u32, reason: &'static str },
    Operational { reason: String },
}

pub struct Arguments {
    pub profile: PathBuf,
    pub prefix_index: PathBuf,
    pub corpus_root: PathBuf,
    pub lookahead_root: PathBuf,
    pub state_dir: PathBuf,
    pub evidence_dir: PathBuf,
    pub parent_height: u32,
}

async fn replay_prefix(
    profile: &HistoricalProfile,
    genesis_raw: &[u8],
    corpus_root: &Path,
    prefix: &[PrefixEntry],
    network: &Network,
    state: StateService,
    collector: &mut Collector,
) -> Result<(), String> {
    let mut checkpoint = checkpoint::Router::new(network, state).await;
    for entry in prefix {
        let (block, _) = checked_prefix_block(profile, genesis_raw, corpus_root, entry)?;
        let verified = timeout(CHECKPOINT_TIMEOUT, async {
            checkpoint.queue(block.clone()).await?.await
        })
            .await
            .map_err(|_| format!("checkpoint verification timed out at height {}", entry.height))?
            .map_err(|error| format!("checkpoint verification failed at height {}: {error}", entry.height))?;
        if verified != block.hash() {
            return Err(format!("checkpoint verifier returned a different hash at height {}", entry.height));
        }
        collector.push(entry.height, &entry.block_hash, true, block)?;
    }
    Ok(())
}

pub(super) fn checked_prefix_block(profile: &HistoricalProfile, genesis_raw: &[u8],
    corpus_root: &Path, entry: &PrefixEntry) -> Result<(Arc<Block>, Vec<u8>), String> {
    if profile.consensus.activations.unsupported_nu8_at(entry.height) {
        return Err(format!("unsupported nu8 historical prefix at height {}", entry.height));
    }
    let path = resolve_corpus_path(corpus_root, &entry.path)
        .map_err(|error| format!("resolving historical prefix {}: {error}", entry.height))?;
    let raw = read_bounded(&path, MAX_BLOCK_BYTES)?;
    if hex::encode(Sha256::digest(&raw)) != entry.raw_sha256 {
        return Err(format!("historical prefix raw SHA-256 mismatch at height {}", entry.height));
    }
    let block = parse_canonical_block(&raw)?;
    if block.coinbase_height() != Some(Height(entry.height)) || display_hash(block.hash()) != entry.block_hash {
        return Err(format!("historical prefix raw height/hash mismatch at {}", entry.height));
    }
    if entry.height == 0 && (raw != genesis_raw || entry.block_hash != profile.consensus.genesis.block_hash) {
        return Err("historical prefix genesis differs from the original profile genesis".into());
    }
    Ok((block, raw))
}

pub(super) fn load_prefix(path: &Path, parent_height: u32) -> Result<Vec<PrefixEntry>, String> {
    let file = File::open(path).map_err(|error| format!("opening {}: {error}", path.display()))?;
    let mut reader = std::io::BufReader::new(file);
    let mut prefix = Vec::with_capacity(usize::try_from(parent_height).unwrap_or(0).saturating_add(1));
    let mut line = Vec::new();
    loop {
        line.clear();
        let bytes = (&mut reader).take((PREFIX_LINE_BYTES + 1) as u64).read_until(b'\n', &mut line)
            .map_err(|error| format!("reading {}: {error}", path.display()))?;
        if bytes == 0 {
            break;
        }
        if bytes > PREFIX_LINE_BYTES || line.last() != Some(&b'\n') {
            return Err(format!("prefix index requires complete rows of at most {PREFIX_LINE_BYTES} bytes"));
        }
        let entry: PrefixEntry = serde_json::from_slice(&line)
            .map_err(|error| format!("decoding strict prefix index line {}: {error}", prefix.len() + 1))?;
        let expected_height = u32::try_from(prefix.len())
            .map_err(|_| "prefix index exceeds u32 height range".to_owned())?;
        if entry.height != expected_height {
            return Err(format!("prefix index height {} is not expected height {expected_height}", entry.height));
        }
        validate_hex(&entry.block_hash, Some(32), "prefix block hash")
            .map_err(|error| format!("prefix block hash at {}: {error}", entry.height))?;
        validate_hex(&entry.raw_sha256, Some(32), "prefix raw SHA-256")
            .map_err(|error| format!("prefix raw SHA-256 at {}: {error}", entry.height))?;
        let complete = entry.height == parent_height;
        prefix.push(entry);
        if complete { break; }
    }
    let expected_length = usize::try_from(parent_height)
        .map_err(|_| "parent height does not fit usize".to_owned())?
        .checked_add(1)
        .ok_or_else(|| "prefix length overflow".to_owned())?;
    if prefix.len() != expected_length {
        return Err(format!("prefix index contains {} entries, expected {expected_length}", prefix.len()));
    }
    Ok(prefix)
}

fn parse_canonical_block(raw: &[u8]) -> Result<Arc<Block>, String> {
    if raw.len() > MAX_BLOCK_BYTES {
        return Err(format!("block exceeds {MAX_BLOCK_BYTES}-byte transport limit"));
    }
    let block = Arc::new(Block::zcash_deserialize(raw).map_err(|error| format!("deserializing raw block: {error}"))?);
    let mut canonical = Vec::with_capacity(raw.len());
    block
        .zcash_serialize(&mut canonical)
        .map_err(|error| format!("serializing raw block: {error}"))?;
    if canonical != raw {
        return Err("raw block is not canonical Zebra serialization".into());
    }
    Ok(block)
}

pub(super) fn prefix_checkpoints(prefix: &[PrefixEntry]) -> Result<Vec<(Height, Hash)>, String> {
    prefix.iter().map(|entry| {
        let bytes = decode_display_hash(&entry.block_hash)?;
        Ok((Height(entry.height), Hash::from_bytes_in_display_order(&bytes)))
    }).collect()
}

fn decode_display_hash(text: &str) -> Result<[u8; 32], String> {
    let bytes = hex::decode(text).map_err(|error| format!("decoding hash hex: {error}"))?;
    bytes
        .try_into()
        .map_err(|_| "hash does not contain 32 bytes".to_owned())
}

pub(super) fn display_hash(hash: Hash) -> String {
    hex::encode(hash.bytes_in_display_order())
}

fn read_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, String> {
    let mut file = File::open(path).map_err(|error| format!("opening {}: {error}", path.display()))?;
    let mut raw = Vec::with_capacity(max_bytes.min(4096));
    std::io::Read::by_ref(&mut file)
        .take(u64::try_from(max_bytes + 1).map_err(|_| "block input bound overflow".to_owned())?)
        .read_to_end(&mut raw)
        .map_err(|error| format!("reading {}: {error}", path.display()))?;
    if raw.len() > max_bytes {
        return Err(format!("{} exceeds {max_bytes}-byte bound", path.display()));
    }
    Ok(raw)
}

fn create_fresh_dir(path: &Path) -> Result<(), String> {
    if path.exists() {
        return Err(format!("state directory {} must be fresh", path.display()));
    }
    fs::create_dir(path).map_err(|error| format!("creating fresh state directory {}: {error}", path.display()))
}

pub(super) fn persist_raw(path: &Path, raw: &[u8]) -> Result<(), String> {
    let mut file = File::options()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|error| format!("creating {}: {error}", path.display()))?;
    file.write_all(raw)
        .map_err(|error| format!("writing {}: {error}", path.display()))?;
    file.sync_all()
        .map_err(|error| format!("syncing {}: {error}", path.display()))
}

fn operational_commit_error(error: &VerifyBlockError) -> bool {
    if let VerifyBlockError::ValidateProposal(source) = error {
        return source.downcast_ref::<zebra_state::ValidateContextError>()
            .is_none_or(|error| matches!(error, zebra_state::ValidateContextError::NotReadyToBeCommitted { .. }));
    }
    if let VerifyBlockError::Commit(source) = error {
        return match source {
            CommitBlockError::ValidateContextError(context) =>
                matches!(context.as_ref(), zebra_state::ValidateContextError::NotReadyToBeCommitted { .. }),
            CommitBlockError::Duplicate { .. } => false,
            _ => true,
        };
    }
    matches!(
        error,
        VerifyBlockError::Depth { .. }
            | VerifyBlockError::StateService { .. }
    )
}
