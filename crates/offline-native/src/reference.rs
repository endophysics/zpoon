//! Native full-block reference validation over real Zebra services.
//!
//! Candidate blocks always take Zebra's `SemanticBlockVerifier::Commit` path.
//! Checkpoint commits are restricted to the separately typed, explicitly
//! unvalidated bootstrap prefix used to initialize an ephemeral state snapshot.

use std::{
    collections::{BTreeMap, BTreeSet},
    future::Future,
    sync::Arc,
};

use bincode::Options;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use thiserror::Error;
use tower::{buffer::Buffer, ServiceExt};
use validation_core::offline::types::{
    OfflineHeaderContextStateDto, OfflineHistorySeedDto, OfflineNoteTreeSeedDto, OfflineNsmStateDto, OfflineOutPointDto,
    OfflineParentHeaderDto, OfflineParentId, OfflinePoolStateDto, OfflineSeedDto, OfflineSeedProvenanceDto, OfflineSeedUtxoDto,
    OfflineStateDto, OfflineTransparentOutputDto, OfflineValuePoolsDto, OFFLINE_HISTORY_CACHE_FORMAT,
    OFFLINE_NOTE_TREE_FRONTIER_FORMAT,
};
use zebra_chain::{
    amount::NonNegative,
    block::{Block, ChainHistoryMmrRootHash, Hash, Height},
    history_tree::HistoryTree,
    parameters::{NetworkKind, NetworkUpgrade},
    primitives::zcash_history::{BlockCommitmentTreeRoots, Entry},
    serialization::{BytesInDisplayOrder, ZcashDeserialize, ZcashSerialize},
    value_balance::ValueBalance,
    work::difficulty::CompactDifficulty,
};
use zebra_consensus::{
    block::{Request as BlockRequest, SemanticBlockVerifier, VerifyBlockError},
    error::TransactionError,
    transaction::BlockTxVerifier,
    BlockError,
};
use zebra_state::{
    CommitBlockError, ReadRequest, ReadResponse, Request as StateRequest,
    Response as StateResponse, ValidateContextError,
};

use crate::profile::{self, ProfileError};

/// Explicit provenance for a state prefix accepted through Zebra checkpointing.
///
/// This is intentionally not an authentication claim. The prefix exists solely
/// to make a local candidate's parent/context available to the genuine state
/// service; every candidate is subsequently sent through semantic verification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SeedProvenance {
    /// An unvalidated, local checkpoint bootstrap. It must never be reported as
    /// a candidate acceptance result.
    UnvalidatedCheckpointBootstrap,
}

/// Canonical raw blocks for a reusable, explicitly unvalidated state prefix.
#[derive(Clone, Debug)]
pub struct SeedPrefix {
    provenance: SeedProvenance,
    raw_blocks: Arc<[Vec<u8>]>,
}

impl SeedPrefix {
    /// Creates a prefix whose only permitted admission route is the explicit
    /// checkpoint bootstrap route in [`NativeReference`].
    pub fn unvalidated_checkpoint_bootstrap(raw_blocks: Vec<Vec<u8>>) -> Self {
        Self {
            provenance: SeedProvenance::UnvalidatedCheckpointBootstrap,
            raw_blocks: raw_blocks.into(),
        }
    }

    /// Returns the explicit, non-candidate provenance for this prefix.
    pub fn provenance(&self) -> SeedProvenance {
        self.provenance
    }

    /// Returns canonical original bytes in ancestor order, including genesis.
    pub fn raw_blocks(&self) -> &[Vec<u8>] {
        &self.raw_blocks
    }
}

/// Source stages which have actually completed for a candidate observation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SourceStage {
    /// Zebra parsed the supplied original bytes as a block.
    ParsedRaw,
    /// Re-serializing the parsed block reproduced the original bytes exactly.
    CanonicalBytes,
    /// A non-proposal `SemanticBlockVerifier::Commit` request was submitted.
    FullCommitRequested,
    /// The PoW-enabled semantic path and actual transaction verifier completed.
    FullPowAndTransactionVerification,
    /// Zebra state contextually committed the semantically verified block.
    ContextualCommit,
}

/// The semantic source-error family derived from Zebra's real typed errors.
///
/// The enum intentionally records only distinctions present in the error constructors. In
/// particular, it never manufactures an Orchard-versus-Ironwood attribution from an aggregate
/// Halo2 error.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SourceRejectionFamily {
    BlockStructure,
    BlockHeight,
    HeaderDifficulty,
    HeaderTime,
    Equihash,
    Subsidy,
    TransactionCoinbase,
    TransactionStructure,
    TransactionTiming,
    TransactionConsensusBranch,
    TransparentScript,
    TransparentSpend,
    ShieldedCryptographic,
    SproutCryptographic,
    SaplingCryptographic,
    OrchardOrIronwoodCryptographic,
    ShieldedSignature,
    SproutNullifier,
    SaplingNullifier,
    OrchardNullifier,
    IronwoodNullifier,
    SproutAnchor,
    SaplingAnchor,
    OrchardAnchor,
    IronwoodAnchor,
    TransactionValue,
    Contextual,
    NoteCommitmentTree,
    HistoryTree,
    BlockCommitment,
}

/// How specifically Zebra's typed source error identifies its rejecting work.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SourceRejectionPrecision {
    /// The source error identifies this family without relying on a batch aggregate.
    Exact,
    /// The batch verifier reported only an aggregate failure for the listed family.
    Batched,
}

/// A source rejection classification that remains distinct from Zebra's diagnostic text.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub struct SourceRejection {
    /// Semantic family from the actual typed source error.
    pub family: SourceRejectionFamily,
    /// Whether this source family came from exact or aggregate verifier evidence.
    pub precision: SourceRejectionPrecision,
}

/// Canonical state effects after a successful candidate contextual commit.
///
/// `post_commit_state` is read from the very same Zebra state service that
/// accepted the candidate. It is not a separately checkpointed reconstruction,
/// and retains the bootstrap prefix's explicit unauthenticated provenance.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct StateEffects {
    /// The state service's committed block hash in Zebra serialized byte order.
    pub committed_block_hash: [u8; 32],
    /// Best-chain height after the commit.
    pub tip_height: u32,
    /// Best-chain hash after the commit in Zebra serialized byte order.
    pub tip_hash: [u8; 32],
    /// Transparent, Sprout, Sapling, Orchard, Ironwood, and NSM pools in order.
    pub value_pools: [u64; 6],
    /// Final Sapling, Orchard, and Ironwood note-tree roots for this exact
    /// candidate hash, in their canonical serialized byte orders.
    pub shielded_tree_roots: [Option<[u8; 32]>; 3],
    /// Complete compact offline state observed after this actual full commit:
    /// UTXOs, nullifiers, anchors/frontiers, history, and header context.
    pub post_commit_state: OfflineStateDto,
    /// Canonical strict-roundtripped JSON serialization of `post_commit_state`.
    pub post_commit_state_json: Vec<u8>,
}

/// Facts retained for comparison with another full-block implementation.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct ValidationReport {
    /// Fixed offline configured-Testnet profile identifier.
    pub profile_id: &'static str,
    /// Exact caller bytes submitted to Zebra's parser.
    pub original_raw: Vec<u8>,
    /// SHA-256 of the caller's original block bytes.
    pub original_raw_sha256: [u8; 32],
    /// Length of the caller's original block bytes.
    pub original_raw_len: usize,
    /// Candidate height recovered from its coinbase input, if the parsed
    /// candidate has a recoverable coinbase height. Absence is left for the
    /// actual full Commit path to reject.
    pub height: Option<u32>,
    /// Candidate block hash in Zebra serialized byte order.
    pub block_hash: [u8; 32],
    /// Completed source stages, in source execution order.
    pub stages: Vec<SourceStage>,
    /// Effects from the actual contextual state commit.
    pub state_effects: Option<StateEffects>,
}

/// Full-block observation. Rejections still retain completed source stages.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(tag = "outcome", content = "details", rename_all = "snake_case")]
pub enum CandidateOutcome {
    /// Full PoW, transaction verification, and contextual commit all succeeded.
    Accepted(ValidationReport),
    /// Zebra returned a completed, typed consensus rejection after the recorded
    /// source stages. Service and worker failures are [`ReferenceError`]s.
    Rejected {
        /// Observed candidate facts through the submitted full commit request.
        report: ValidationReport,
        /// Zebra's exact diagnostic, retained only for human inspection.
        source_error: String,
        /// Typed source-error classification derived from Zebra error constructors.
        source_rejection: SourceRejection,
    },
}

/// Errors outside candidate validity, such as non-canonical source bytes or a
/// broken local state bootstrap.
#[derive(Debug, Error)]
pub enum ReferenceError {
    /// The block encoding could not be parsed by Zebra.
    #[error("Zebra could not parse the raw block: {0}")]
    Deserialize(#[from] zebra_chain::serialization::SerializationError),
    /// Serializing Zebra's parsed block did not reproduce the supplied bytes.
    #[error("raw block bytes are not Zebra-canonical")]
    NonCanonicalBytes,
    /// Serializing a parsed block failed.
    #[error("Zebra could not serialize the parsed block: {0}")]
    Serialize(#[source] std::io::Error),
    /// The fixed offline profile could not be constructed.
    #[error(transparent)]
    Profile(#[from] ProfileError),
    /// A real Zebra state service request failed.
    #[error("Zebra state service request failed: {0}")]
    State(#[source] tower::BoxError),
    /// Zebra returned a response inconsistent with the request this crate made.
    #[error("unexpected Zebra state response while {0}")]
    UnexpectedStateResponse(&'static str),
    /// A canonical state DTO or compact cache could not be serialized.
    #[error("offline seed snapshot construction failed: {0}")]
    SeedSnapshot(String),
    /// A complete offline state read after an actual candidate commit was inconsistent.
    #[error("offline post-commit state observation failed: {0}")]
    PostCommitState(String),
    /// A full candidate commit did not reach a completed consensus result.
    ///
    /// This preserves state-service closure, worker failure, duplicate request,
    /// and other operational source errors rather than misreporting them as
    /// candidate rejections.
    #[error("Zebra full candidate commit failed operationally: {source}")]
    OperationalCandidateCommit {
        #[source]
        source: VerifyBlockError,
    },
    /// This would violate the profile's fixed PoW trust boundary.
    #[error("the fixed offline profile unexpectedly has proof-of-work disabled")]
    PowDisabled,
}

/// A factory-independent full reference backed by a fresh genuine Zebra state
/// snapshot for each candidate observation.
#[derive(Clone, Debug)]
pub struct NativeReference {
    seed: SeedPrefix,
}

/// Exact source state needed to construct a candidate on the bootstrapped tip.
///
/// This is crate-private because it is construction input, not an acceptance
/// observation. It is read from Zebra's own `ChainInfo` response rather than
/// re-derived from the fixture factory.
#[derive(Clone, Debug)]
pub(crate) struct SourceCandidateContext {
    pub candidate_height: Height,
    pub parent_hash: Hash,
    pub parent_history_root: ChainHistoryMmrRootHash,
    pub parent_pools: ValueBalance<NonNegative>,
    pub expected_difficulty: CompactDifficulty,
    pub time: chrono::DateTime<chrono::Utc>,
}

/// StateService detaches a metrics task holding a database clone. Own those
/// tasks separately from the caller's long-lived cryptographic batch services.
struct StateTaskRuntime(Option<tokio::runtime::Runtime>);

impl StateTaskRuntime {
    async fn finish(mut self) -> Result<(), ReferenceError> {
        let runtime = self.0.take().expect("state runtime finishes exactly once");
        tokio::task::spawn_blocking(move || drop(runtime))
            .await
            .map_err(|error| ReferenceError::State(Box::new(error)))
    }
}

impl Drop for StateTaskRuntime {
    fn drop(&mut self) {
        if let Some(runtime) = self.0.take() {
            // Cancellation must not drop a blocking Runtime inside async code.
            runtime.shutdown_background();
        }
    }
}

impl NativeReference {
    /// Creates a reference from an explicitly marked bootstrap prefix.
    pub fn new(seed: SeedPrefix) -> Self {
        Self { seed }
    }

    /// Reads the exact parent pools, header context result, and template time
    /// that Zebra derives after bootstrapping this declared-trusted prefix.
    pub(crate) async fn source_candidate_context(
        &self,
    ) -> Result<SourceCandidateContext, ReferenceError> {
        self.with_bootstrapped_state(|_, read_state| async move {
            let ReadResponse::ChainInfo(chain_info) = read_state
                .clone()
                .oneshot(ReadRequest::ChainInfo)
                .await
                .map_err(ReferenceError::State)?
            else {
                return Err(ReferenceError::UnexpectedStateResponse(
                    "reading bootstrapped candidate context",
                ));
            };

            let expected_tip = self
                .seed
                .raw_blocks()
                .last()
                .ok_or(ReferenceError::UnexpectedStateResponse(
                    "reading an empty seed prefix",
                ))
                .and_then(|raw| parse_block(raw))?;
            if chain_info.tip_hash != expected_tip.hash() {
                return Err(ReferenceError::UnexpectedStateResponse(
                    "binding bootstrapped candidate context tip",
                ));
            }
            let parent_history_root =
                chain_info
                    .chain_history_root
                    .ok_or(ReferenceError::UnexpectedStateResponse(
                        "reading bootstrapped candidate context history root",
                    ))?;
            let candidate_height = chain_info.tip_height.next().map_err(|error| {
                ReferenceError::SeedSnapshot(format!(
                    "bootstrapped candidate height overflows: {error}"
                ))
            })?;

            Ok(SourceCandidateContext {
                candidate_height,
                parent_hash: chain_info.tip_hash,
                parent_history_root,
                parent_pools: chain_info.chain_value_pools,
                expected_difficulty: chain_info.expected_difficulty,
                time: chain_info.cur_time.into(),
            })
        })
        .await
    }

    /// Exports the exact declared-trusted bootstrap state as a canonical offline DTO.
    ///
    /// The snapshot is observed from a fresh genuine Zebra state service after
    /// the explicit checkpoint bootstrap; it is never an authentication claim.
    pub async fn export_seed(&self) -> Result<OfflineSeedDto, ReferenceError> {
        self.with_bootstrapped_state(|_, read_state| async move {
            export_seed_dto(&self.seed, &read_state).await
        })
        .await
    }

    /// Parses, canonically round-trips, fully verifies, and contextually commits
    /// one candidate against a fresh real state initialized from the prefix.
    ///
    /// This method never invokes proposal validation and never submits the
    /// candidate via checkpointing.
    pub async fn validate_candidate(
        &self,
        original_raw: &[u8],
    ) -> Result<CandidateOutcome, ReferenceError> {
        if profile::network().disable_pow() {
            return Err(ReferenceError::PowDisabled);
        }

        let candidate = parse_block(original_raw)?;
        let height = candidate.coinbase_height().map(|height| height.0);
        let hash = candidate.hash();
        let mut report = ValidationReport {
            profile_id: profile::PROFILE_ID,
            original_raw: original_raw.to_vec(),
            original_raw_sha256: Sha256::digest(original_raw).into(),
            original_raw_len: original_raw.len(),
            height,
            block_hash: hash.0,
            stages: vec![SourceStage::ParsedRaw, SourceStage::CanonicalBytes],
            state_effects: None,
        };

        self.with_bootstrapped_state(|state, read_state| async move {
            let transactions =
                Buffer::new(BlockTxVerifier::new(profile::network(), state.clone()), 1);
            let verifier = SemanticBlockVerifier::new(profile::network(), state, transactions);

            report.stages.push(SourceStage::FullCommitRequested);
            match verifier
                .oneshot(BlockRequest::Commit(candidate.clone()))
                .await
            {
                Ok(committed_hash) => {
                    let state_effects =
                        collect_state_effects(&self.seed, candidate, &read_state, committed_hash)
                            .await?;
                    report
                        .stages
                        .push(SourceStage::FullPowAndTransactionVerification);
                    report.stages.push(SourceStage::ContextualCommit);
                    report.state_effects = Some(state_effects);
                    Ok(CandidateOutcome::Accepted(report))
                }
                Err(source_error) => {
                    let Some(source_rejection) = classify_source_rejection(&source_error) else {
                        return Err(ReferenceError::OperationalCandidateCommit {
                            source: source_error,
                        });
                    };
                    if matches!(
                        &source_error,
                        VerifyBlockError::Commit(CommitBlockError::ValidateContextError(_))
                    ) {
                        report
                            .stages
                            .push(SourceStage::FullPowAndTransactionVerification);
                    }
                    Ok(CandidateOutcome::Rejected {
                        report,
                        source_error: source_error.to_string(),
                        source_rejection,
                    })
                }
            }
        })
        .await
    }

    async fn with_bootstrapped_state<R, F, Fut>(&self, operation: F) -> Result<R, ReferenceError>
    where
        F: FnOnce(
            Buffer<
                tower::util::BoxService<StateRequest, StateResponse, tower::BoxError>,
                StateRequest,
            >,
            zebra_state::ReadStateService,
        ) -> Fut,
        Fut: Future<Output = Result<R, ReferenceError>>,
    {
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .map_err(|error| ReferenceError::State(Box::new(error)))?;
        let owner = StateTaskRuntime(Some(runtime));
        let initialized = owner
            .0
            .as_ref()
            .expect("new state runtime is present")
            .spawn(async { zebra_state::init_test_services(profile::network()).await })
            .await;
        let result = async {
            let (state, read_state, _, _) =
                initialized.map_err(|error| ReferenceError::State(Box::new(error)))?;
            for raw in self.seed.raw_blocks() {
                let block = parse_block(raw)?;
                let expected_hash = block.hash();
                let response = state
                    .clone()
                    .oneshot(StateRequest::CommitCheckpointVerifiedBlock(block.into()))
                    .await
                    .map_err(ReferenceError::State)?;
                if !matches!(response, StateResponse::Committed(hash) if hash == expected_hash) {
                    return Err(ReferenceError::UnexpectedStateResponse(
                        "bootstrapping checkpoint prefix",
                    ));
                }
            }
            operation(state, read_state).await
        }
        .await;
        owner.finish().await?;
        result
    }
}

/// Maps only completed semantic source errors to their typed rejection family.
///
/// Unknown, service, conversion, duplicate, and backend paths deliberately return `None`: they
/// must remain [`ReferenceError::OperationalCandidateCommit`] rather than gain consensus meaning.
fn classify_source_rejection(error: &VerifyBlockError) -> Option<SourceRejection> {
    match error {
        VerifyBlockError::Block { source } => classify_block_rejection(source),
        VerifyBlockError::Equihash { .. } => Some(exact(SourceRejectionFamily::Equihash)),
        VerifyBlockError::Time(_) => Some(exact(SourceRejectionFamily::HeaderTime)),
        VerifyBlockError::Subsidy(_) => Some(exact(SourceRejectionFamily::Subsidy)),
        VerifyBlockError::Transaction(source) => classify_transaction_rejection(source),
        VerifyBlockError::Commit(CommitBlockError::ValidateContextError(source)) => {
            classify_context_rejection(source)
        }
        VerifyBlockError::Depth { .. }
        | VerifyBlockError::ValidateProposal(_)
        | VerifyBlockError::StateService { .. }
        | VerifyBlockError::Commit(_) => None,
        _ => None,
    }
}

fn classify_block_rejection(error: &BlockError) -> Option<SourceRejection> {
    match error {
        BlockError::Transaction(source) => classify_transaction_rejection(source),
        BlockError::NoTransactions
        | BlockError::BadMerkleRoot { .. }
        | BlockError::DuplicateTransaction
        | BlockError::WrongTransactionConsensusBranchId
        | BlockError::TooManyShieldedActions { .. }
        | BlockError::TooManyTransparentSignatureOperations { .. } => {
            Some(exact(SourceRejectionFamily::BlockStructure))
        }
        BlockError::MissingHeight(_) | BlockError::MaxHeight(..) => {
            Some(exact(SourceRejectionFamily::BlockHeight))
        }
        BlockError::InvalidDifficulty(..)
        | BlockError::TargetDifficultyLimit(..)
        | BlockError::DifficultyFilter(..) => Some(exact(SourceRejectionFamily::HeaderDifficulty)),
        BlockError::SummingMinerFees { .. } => Some(exact(SourceRejectionFamily::TransactionValue)),
        BlockError::AlreadyInChain(..) | BlockError::Other(_) => None,
    }
}

fn classify_transaction_rejection(error: &TransactionError) -> Option<SourceRejection> {
    match error {
        TransactionError::CoinbasePosition
        | TransactionError::CoinbaseAfterFirst
        | TransactionError::CoinbaseHasJoinSplit
        | TransactionError::CoinbaseHasSpend
        | TransactionError::CoinbaseHasOutputPreHeartwood
        | TransactionError::CoinbaseHasEnableSpendsOrchard
        | TransactionError::CoinbaseHasEnableSpendsIronwood
        | TransactionError::CoinbaseHasOrchardActions
        | TransactionError::CoinbaseOutputsNotDecryptable
        | TransactionError::NonCoinbaseHasCoinbaseInput
        | TransactionError::NotCoinbase
        | TransactionError::CoinbaseExpiryBlockHeight { .. } => {
            Some(exact(SourceRejectionFamily::TransactionCoinbase))
        }
        TransactionError::LockedUntilAfterBlockHeight(_)
        | TransactionError::LockedUntilAfterBlockTime(_)
        | TransactionError::MaximumExpiryHeight { .. }
        | TransactionError::ExpiredTransaction { .. } => {
            Some(exact(SourceRejectionFamily::TransactionTiming))
        }
        TransactionError::Script(error) => classify_source_script_rejection(error),
        TransactionError::SmallOrder => Some(exact(SourceRejectionFamily::ShieldedCryptographic)),
        TransactionError::Groth16(_) | TransactionError::MalformedGroth16(_) => {
            Some(exact(SourceRejectionFamily::SproutCryptographic))
        }
        TransactionError::Ed25519(_)
        | TransactionError::RedJubjub(_)
        | TransactionError::RedPallas(_) => Some(exact(SourceRejectionFamily::ShieldedSignature)),
        TransactionError::SaplingVerificationFailed => {
            Some(batched(SourceRejectionFamily::SaplingCryptographic))
        }
        TransactionError::Halo2VerificationFailed => Some(batched(
            SourceRejectionFamily::OrchardOrIronwoodCryptographic,
        )),
        TransactionError::Subsidy(_) => Some(exact(SourceRejectionFamily::Subsidy)),
        TransactionError::IncorrectFee | TransactionError::NegativeOrchardValueBalance => {
            Some(exact(SourceRejectionFamily::TransactionValue))
        }
        TransactionError::DuplicateTransparentSpend(_)
        | TransactionError::TransparentInputNotFound
        | TransactionError::ImmatureTransparentCoinbaseSpend { .. }
        | TransactionError::UnshieldedTransparentCoinbaseSpend { .. } => {
            Some(exact(SourceRejectionFamily::TransparentSpend))
        }
        TransactionError::DuplicateSproutNullifier(_) => {
            Some(exact(SourceRejectionFamily::SproutNullifier))
        }
        TransactionError::DuplicateSaplingNullifier(_) => {
            Some(exact(SourceRejectionFamily::SaplingNullifier))
        }
        TransactionError::DuplicateOrchardNullifier(_) => {
            Some(exact(SourceRejectionFamily::OrchardNullifier))
        }
        TransactionError::DuplicateIronwoodNullifier(_) => {
            Some(exact(SourceRejectionFamily::IronwoodNullifier))
        }
        TransactionError::WrongConsensusBranchId | TransactionError::MissingConsensusBranchId => {
            Some(exact(SourceRejectionFamily::TransactionConsensusBranch))
        }
        TransactionError::WrongVersion
        | TransactionError::UnsupportedByNetworkUpgrade(_, _)
        | TransactionError::NoInputs
        | TransactionError::NoOutputs
        | TransactionError::BadBalance
        | TransactionError::BothVPubsNonZero
        | TransactionError::OrchardHasEnableCrossAddress
        | TransactionError::DisabledAddToSproutPool
        | TransactionError::NotEnoughOrchardFlags
        | TransactionError::NotEnoughIronwoodFlags
        | TransactionError::OrchardProofSize
        | TransactionError::IronwoodProofSize => {
            Some(exact(SourceRejectionFamily::TransactionStructure))
        }
        TransactionError::ValidateContextError(source) => classify_context_rejection(source),
        TransactionError::InternalDowncastError(_)
        | TransactionError::CoinbaseConstruction(_)
        | TransactionError::CoinbaseInMempool
        | TransactionError::ValidateMempoolLockTimeError(_)
        | TransactionError::Zip317(_)
        | TransactionError::TooManyShieldedActions { .. }
        | TransactionError::NonStandardScriptSigSize { .. }
        | TransactionError::NonStandardScriptSigNotPushOnly { .. }
        | TransactionError::NonStandardInputs
        | TransactionError::NonStandardSigops { .. }
        | TransactionError::Io(_)
        | TransactionError::TryFromSlice(_)
        | TransactionError::Amount(_)
        | TransactionError::Balance(_)
        | TransactionError::Other(_) => None,
    }
}

fn classify_source_script_rejection(error: &zebra_script::Error) -> Option<SourceRejection> {
    match error {
        zebra_script::Error::ScriptInvalid
        | zebra_script::Error::Unknown(libzcash_script::Error::Script(_)) => {
            Some(exact(SourceRejectionFamily::TransparentScript))
        }
        zebra_script::Error::TxIndex
        | zebra_script::Error::TxCoinbase
        | zebra_script::Error::Unknown(_)
        | zebra_script::Error::TxInvalid(_) => None,
        _ => None,
    }
}

fn classify_context_rejection(error: &ValidateContextError) -> Option<SourceRejection> {
    match error {
        ValidateContextError::OrphanedBlock { .. }
        | ValidateContextError::NonSequentialBlock { .. } => {
            Some(exact(SourceRejectionFamily::Contextual))
        }
        ValidateContextError::TimeTooEarly { .. } | ValidateContextError::TimeTooLate { .. } => {
            Some(exact(SourceRejectionFamily::HeaderTime))
        }
        ValidateContextError::InvalidDifficultyThreshold { .. } => {
            Some(exact(SourceRejectionFamily::HeaderDifficulty))
        }
        ValidateContextError::DuplicateTransparentSpend { .. }
        | ValidateContextError::MissingTransparentOutput { .. }
        | ValidateContextError::EarlyTransparentSpend { .. }
        | ValidateContextError::UnshieldedTransparentCoinbaseSpend { .. }
        | ValidateContextError::ImmatureTransparentCoinbaseSpend { .. } => {
            Some(exact(SourceRejectionFamily::TransparentSpend))
        }
        ValidateContextError::DuplicateSproutNullifier { .. } => {
            Some(exact(SourceRejectionFamily::SproutNullifier))
        }
        ValidateContextError::DuplicateSaplingNullifier { .. } => {
            Some(exact(SourceRejectionFamily::SaplingNullifier))
        }
        ValidateContextError::DuplicateOrchardNullifier { .. } => {
            Some(exact(SourceRejectionFamily::OrchardNullifier))
        }
        ValidateContextError::DuplicateIronwoodNullifier { .. } => {
            Some(exact(SourceRejectionFamily::IronwoodNullifier))
        }
        ValidateContextError::NegativeRemainingTransactionValue { .. }
        | ValidateContextError::CalculateRemainingTransactionValue { .. }
        | ValidateContextError::CalculateTransactionValueBalances { .. }
        | ValidateContextError::CalculateBlockChainValueChange { .. }
        | ValidateContextError::AddValuePool { .. } => {
            Some(exact(SourceRejectionFamily::TransactionValue))
        }
        ValidateContextError::InvalidSubsidy { .. } => Some(exact(SourceRejectionFamily::Subsidy)),
        ValidateContextError::NoteCommitmentTreeError(_) => {
            Some(exact(SourceRejectionFamily::NoteCommitmentTree))
        }
        ValidateContextError::HistoryTreeError(_) => {
            Some(exact(SourceRejectionFamily::HistoryTree))
        }
        ValidateContextError::InvalidBlockCommitment(_) => {
            Some(exact(SourceRejectionFamily::BlockCommitment))
        }
        ValidateContextError::UnknownSproutAnchor { .. } => {
            Some(exact(SourceRejectionFamily::SproutAnchor))
        }
        ValidateContextError::UnknownSaplingAnchor { .. } => {
            Some(exact(SourceRejectionFamily::SaplingAnchor))
        }
        ValidateContextError::UnknownOrchardAnchor { .. } => {
            Some(exact(SourceRejectionFamily::OrchardAnchor))
        }
        ValidateContextError::UnknownIronwoodAnchor { .. } => {
            Some(exact(SourceRejectionFamily::IronwoodAnchor))
        }
        ValidateContextError::BlockPreviouslyInvalidated { .. }
        | ValidateContextError::AncestorRejected { .. } => None,
        _ => None,
    }
}

const fn exact(family: SourceRejectionFamily) -> SourceRejection {
    SourceRejection {
        family,
        precision: SourceRejectionPrecision::Exact,
    }
}

const fn batched(family: SourceRejectionFamily) -> SourceRejection {
    SourceRejection {
        family,
        precision: SourceRejectionPrecision::Batched,
    }
}

/// Parses a raw block through Zebra and requires exact canonical byte recovery.
pub fn parse_block(raw: &[u8]) -> Result<Arc<Block>, ReferenceError> {
    let block = Arc::new(Block::zcash_deserialize(raw)?);
    let mut canonical = Vec::with_capacity(raw.len());
    block
        .zcash_serialize(&mut canonical)
        .map_err(ReferenceError::Serialize)?;
    if canonical != raw {
        return Err(ReferenceError::NonCanonicalBytes);
    }
    Ok(block)
}

async fn collect_state_effects(
    seed: &SeedPrefix,
    candidate: Arc<Block>,
    read_state: &zebra_state::ReadStateService,
    committed_hash: Hash,
) -> Result<StateEffects, ReferenceError> {
    let mut blocks = seed
        .raw_blocks()
        .iter()
        .map(|raw| parse_block(raw))
        .collect::<Result<Vec<_>, _>>()?;
    blocks.push(candidate);

    // This only reads the live state which just accepted `candidate`; it never
    // invokes a checkpoint operation for the candidate.
    let post_commit_state = export_state_dto(&blocks, read_state).await?;
    if post_commit_state.parent.block_hash != committed_hash.0 {
        return Err(ReferenceError::UnexpectedStateResponse(
            "binding post-commit offline state to committed candidate",
        ));
    }
    let post_commit_state_json = canonical_state_json(&post_commit_state)?;

    Ok(StateEffects {
        committed_block_hash: committed_hash.0,
        tip_height: post_commit_state.parent.height,
        tip_hash: post_commit_state.parent.block_hash,
        value_pools: state_effect_value_pools(&post_commit_state)?,
        shielded_tree_roots: [
            Some(post_commit_state.sapling.note_tree.root),
            Some(post_commit_state.orchard.note_tree.root),
            Some(post_commit_state.ironwood.note_tree.root),
        ],
        post_commit_state,
        post_commit_state_json,
    })
}

fn state_effect_value_pools(state: &OfflineStateDto) -> Result<[u64; 6], ReferenceError> {
    let to_u64 = |value| {
        u64::try_from(value).map_err(|_| {
            ReferenceError::PostCommitState(
                "source state returned a negative nonnegative value pool".into(),
            )
        })
    };
    Ok([
        to_u64(state.chain_value_pools.transparent_zat)?,
        to_u64(state.chain_value_pools.sprout_zat)?,
        to_u64(state.chain_value_pools.sapling_zat)?,
        to_u64(state.chain_value_pools.orchard_zat)?,
        to_u64(state.chain_value_pools.ironwood_zat)?,
        to_u64(state.nsm.value_balance_zat)?,
    ])
}
#[derive(Deserialize, Serialize)]
struct StateHistoryCache {
    network_kind: NetworkKind,
    size: u32,
    peaks: BTreeMap<u32, Entry>,
    current_height: Height,
}

/// Builds the complete compact offline state from an already-observed Zebra tip.
///
/// Callers must pass exactly the ancestor chain ending in that tip. This helper
/// issues read requests only; it never chooses an admission route or commits a
/// block itself.
async fn export_state_dto(
    blocks: &[Arc<Block>],
    read_state: &zebra_state::ReadStateService,
) -> Result<OfflineStateDto, ReferenceError> {
    let tip = blocks
        .last()
        .ok_or(ReferenceError::UnexpectedStateResponse(
            "reading an empty exported chain",
        ))?;
    let tip_hash = tip.hash();
    let ReadResponse::TipPoolValues {
        tip_height,
        tip_hash: observed_tip_hash,
        value_balance,
    } = read_state
        .clone()
        .oneshot(ReadRequest::TipPoolValues)
        .await
        .map_err(ReferenceError::State)?
    else {
        return Err(ReferenceError::UnexpectedStateResponse(
            "reading seed pool values",
        ));
    };
    if observed_tip_hash != tip_hash {
        return Err(ReferenceError::UnexpectedStateResponse(
            "binding seed state tip",
        ));
    }
    let ReadResponse::ChainInfo(chain_info) = read_state
        .clone()
        .oneshot(ReadRequest::ChainInfo)
        .await
        .map_err(ReferenceError::State)?
    else {
        return Err(ReferenceError::UnexpectedStateResponse(
            "reading seed chain context",
        ));
    };
    if chain_info.tip_hash != tip_hash
        || chain_info.tip_height != tip_height
        || chain_info.chain_value_pools != value_balance
    {
        return Err(ReferenceError::UnexpectedStateResponse(
            "binding seed chain context",
        ));
    }

    let mut history = HistoryTree::default();
    let mut sapling_anchors = BTreeSet::new();
    let mut orchard_anchors = BTreeSet::new();
    let mut ironwood_anchors = BTreeSet::new();
    for block in blocks.iter().skip(1) {
        let (sapling, orchard, ironwood) = state_trees(read_state, block.hash()).await?;
        let sapling_root = sapling.root();
        let orchard_root = orchard.root();
        let ironwood_root = ironwood.root();
        sapling_anchors.insert(sapling_root.into());
        orchard_anchors.insert(orchard_root.into());
        ironwood_anchors.insert(ironwood_root.into());
        history
            .push(
                profile::network(),
                block.clone(),
                BlockCommitmentTreeRoots {
                    sapling: &sapling_root,
                    orchard: &orchard_root,
                    ironwood: &ironwood_root,
                },
            )
            .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?;
    }
    let (sapling_tree, orchard_tree, ironwood_tree) = state_trees(read_state, tip_hash).await?;
    let history = std::ops::Deref::deref(&history)
        .as_ref()
        .ok_or_else(|| ReferenceError::SeedSnapshot("NU7 seed has no history tree".into()))?;
    let history_cache = bincode::DefaultOptions::new()
        .serialize(&StateHistoryCache {
            network_kind: profile::network().kind(),
            size: history.size(),
            peaks: history.peaks().clone(),
            current_height: history.current_height(),
        })
        .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?;
    if chain_info.chain_history_root != Some(history.hash()) {
        return Err(ReferenceError::UnexpectedStateResponse(
            "binding seed chain history root",
        ));
    }

    let parent = parent_id(
        tip.as_ref(),
        tip_height.0,
        sapling_tree.root().into(),
        orchard_tree.root().into(),
        ironwood_tree.root().into(),
        Some(history.hash().into()),
    )?;
    let mut state = OfflineStateDto {
        parent,
        header_context: OfflineHeaderContextStateDto {
            parents: state_header_context(blocks, read_state).await?,
        },
        utxos: state_utxos(blocks, read_state).await?,
        sapling: sapling_pool_state(
            sapling_tree.as_ref(),
            sapling_anchors.into_iter().collect(),
            blocks
                .iter()
                .flat_map(|block| block.sapling_nullifiers().map(Into::into))
                .collect(),
            i64::from(value_balance.sapling_amount()),
        )?,
        orchard: orchard_pool_state(
            orchard_tree.as_ref(),
            orchard_anchors.into_iter().collect(),
            blocks
                .iter()
                .flat_map(|block| block.orchard_nullifiers().map(Into::into))
                .collect(),
            i64::from(value_balance.orchard_amount()),
        )?,
        ironwood: orchard_pool_state(
            ironwood_tree.as_ref(),
            ironwood_anchors.into_iter().collect(),
            blocks
                .iter()
                .flat_map(|block| block.ironwood_nullifiers().map(Into::into))
                .collect(),
            i64::from(value_balance.ironwood_amount()),
        )?,
        chain_value_pools: OfflineValuePoolsDto {
            transparent_zat: i64::from(value_balance.transparent_amount()),
            sprout_zat: i64::from(value_balance.sprout_amount()),
            sapling_zat: i64::from(value_balance.sapling_amount()),
            orchard_zat: i64::from(value_balance.orchard_amount()),
            ironwood_zat: i64::from(value_balance.ironwood_amount()),
            deferred_zat: i64::from(value_balance.deferred_amount()),
        },
        nsm: OfflineNsmStateDto {
            value_balance_zat: i64::from(value_balance.nsm_amount()),
            reissuance_deployment_height: profile::NSM_REISSUANCE_HEIGHT.0,
        },
        history: OfflineHistorySeedDto {
            format: OFFLINE_HISTORY_CACHE_FORMAT.to_owned(),
            cache: history_cache,
            size: history.size(),
            current_height: Some(history.current_height().0),
            root: Some(history.hash().into()),
        },
    };
    crate::projection::canonicalize_state(&mut state);
    Ok(state)
}

async fn export_seed_dto(
    seed: &SeedPrefix,
    read_state: &zebra_state::ReadStateService,
) -> Result<OfflineSeedDto, ReferenceError> {
    let blocks = seed
        .raw_blocks()
        .iter()
        .map(|raw| parse_block(raw))
        .collect::<Result<Vec<_>, _>>()?;
    let state = export_state_dto(&blocks, read_state).await?;
    let raw_snapshot = canonical_state_json(&state)?;
    let snapshot_digest: [u8; 32] = Sha256::digest(&raw_snapshot).into();
    let profile = profile::profile_binding();
    let mut seed_hasher = Sha256::new();
    seed_hasher.update(b"zpoon-offline-nu7-seed-id-v2");
    seed_hasher.update(
        u32::try_from(profile.profile_id.len())
            .map_err(|_| ReferenceError::SeedSnapshot("profile id length overflow".into()))?
            .to_le_bytes(),
    );
    seed_hasher.update(profile.profile_id.as_bytes());
    seed_hasher.update(profile.profile_digest);
    seed_hasher.update(snapshot_digest);
    Ok(OfflineSeedDto {
        profile,
        seed_id: seed_hasher.finalize().into(),
        provenance: OfflineSeedProvenanceDto {
            source: "zebra-state checkpoint bootstrap from canonical raw prefix".to_owned(),
            declared_trusted: true,
            authenticated: false,
            raw_snapshot_sha256: snapshot_digest,
        },
        raw_snapshot,
        state,
    })
}

fn canonical_state_json(state: &OfflineStateDto) -> Result<Vec<u8>, ReferenceError> {
    let raw = serde_json::to_vec(state)
        .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?;
    let decoded: OfflineStateDto = serde_json::from_slice(&raw)
        .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?;
    if decoded != *state {
        return Err(ReferenceError::SeedSnapshot(
            "offline snapshot roundtrip changed the exported state".into(),
        ));
    }
    Ok(raw)
}

async fn state_trees(
    read_state: &zebra_state::ReadStateService,
    hash: Hash,
) -> Result<
    (
        Arc<zebra_chain::sapling::tree::NoteCommitmentTree>,
        Arc<zebra_chain::orchard::tree::NoteCommitmentTree>,
        Arc<zebra_chain::orchard::tree::NoteCommitmentTree>,
    ),
    ReferenceError,
> {
    let (sapling, orchard, ironwood) = futures::try_join!(
        read_state
            .clone()
            .oneshot(ReadRequest::AnyChainSaplingTree(hash)),
        read_state
            .clone()
            .oneshot(ReadRequest::AnyChainOrchardTree(hash)),
        read_state
            .clone()
            .oneshot(ReadRequest::AnyChainIronwoodTree(hash)),
    )
    .map_err(ReferenceError::State)?;
    match (sapling, orchard, ironwood) {
        (
            ReadResponse::SaplingTree(Some(sapling)),
            ReadResponse::OrchardTree(Some(orchard)),
            ReadResponse::IronwoodTree(Some(ironwood)),
        ) => Ok((sapling, orchard, ironwood)),
        _ => Err(ReferenceError::UnexpectedStateResponse(
            "reading seed note trees",
        )),
    }
}

fn sapling_pool_state(
    tree: &zebra_chain::sapling::tree::NoteCommitmentTree,
    anchors: Vec<[u8; 32]>,
    nullifiers: Vec<[u8; 32]>,
    value_balance_zat: i64,
) -> Result<OfflinePoolStateDto, ReferenceError> {
    Ok(OfflinePoolStateDto {
        note_tree: OfflineNoteTreeSeedDto {
            format: OFFLINE_NOTE_TREE_FRONTIER_FORMAT.to_owned(),
            frontier: bincode::serialize(tree)
                .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?,
            leaf_count: tree.count(),
            root: tree.root().into(),
        },
        anchors,
        nullifiers,
        value_balance_zat,
    })
}

fn orchard_pool_state(
    tree: &zebra_chain::orchard::tree::NoteCommitmentTree,
    anchors: Vec<[u8; 32]>,
    nullifiers: Vec<[u8; 32]>,
    value_balance_zat: i64,
) -> Result<OfflinePoolStateDto, ReferenceError> {
    Ok(OfflinePoolStateDto {
        note_tree: OfflineNoteTreeSeedDto {
            format: OFFLINE_NOTE_TREE_FRONTIER_FORMAT.to_owned(),
            frontier: bincode::serialize(tree)
                .map_err(|error| ReferenceError::SeedSnapshot(error.to_string()))?,
            leaf_count: tree.count(),
            root: tree.root().into(),
        },
        anchors,
        nullifiers,
        value_balance_zat,
    })
}

fn parent_id(
    block: &Block,
    height: u32,
    sapling_root: [u8; 32],
    orchard_root: [u8; 32],
    ironwood_root: [u8; 32],
    history_root: Option<[u8; 32]>,
) -> Result<OfflineParentId, ReferenceError> {
    let header = header_bytes(block)?;
    Ok(OfflineParentId {
        block_hash: block.hash().bytes_in_serialized_order(),
        height,
        time: u32::from_le_bytes(header[100..104].try_into().map_err(|_| {
            ReferenceError::SeedSnapshot("offline parent header is shorter than its time field".into())
        })?),
        sapling_root,
        orchard_root,
        ironwood_root,
        history_root,
    })
}

async fn state_header_context(
    blocks: &[Arc<Block>],
    read_state: &zebra_state::ReadStateService,
) -> Result<Vec<OfflineParentHeaderDto>, ReferenceError> {
    let tip_height = blocks
        .last()
        .and_then(|block| block.coinbase_height())
        .ok_or_else(|| ReferenceError::SeedSnapshot("seed tip has no recoverable height".into()))?;
    let candidate_height = tip_height.next().map_err(|error| {
        ReferenceError::SeedSnapshot(format!("seed candidate height overflows: {error}"))
    })?;
    let difficulty_span =
        NetworkUpgrade::averaging_window_for_height(profile::network(), candidate_height)
            .checked_add(11)
            .ok_or_else(|| ReferenceError::SeedSnapshot("seed difficulty span overflows".into()))?;
    let required = usize::try_from(candidate_height.0)
        .map_err(|_| {
            ReferenceError::SeedSnapshot("seed candidate height does not fit usize".into())
        })?
        .min(difficulty_span);
    let mut parents = Vec::with_capacity(required);
    for block in blocks
        .iter()
        .rev()
        .filter(|block| block.coinbase_height().is_some())
        .take(required)
    {
        let header = header_bytes(block)?;
        let ReadResponse::BlockInfo(Some(info)) = read_state
            .clone()
            .oneshot(ReadRequest::BlockInfo(block.hash().into()))
            .await
            .map_err(ReferenceError::State)?
        else {
            return Err(ReferenceError::UnexpectedStateResponse(
                "reading seed header context",
            ));
        };
        parents.push(OfflineParentHeaderDto {
            height: block.coinbase_height().expect("filtered coinbase height").0,
            time: u32::from_le_bytes(
                header[100..104].try_into().map_err(|_| {
                    ReferenceError::SeedSnapshot("offline header time is truncated".into())
                })?,
            ),
            difficulty_bits: u32::from_le_bytes(header[104..108].try_into().map_err(|_| {
                ReferenceError::SeedSnapshot("offline header difficulty is truncated".into())
            })?),
            block_hash: block.hash().bytes_in_serialized_order(),
            previous_block_hash: block.header.previous_block_hash.bytes_in_serialized_order(),
            nsm_value_balance_zat: i64::from(info.value_pools().nsm_amount()),
        });
    }
    if parents.len() != required {
        return Err(ReferenceError::SeedSnapshot(format!(
            "seed has {} parent headers but offline requires {required}",
            parents.len()
        )));
    }
    Ok(parents)
}

async fn state_utxos(
    blocks: &[Arc<Block>],
    read_state: &zebra_state::ReadStateService,
) -> Result<Vec<OfflineSeedUtxoDto>, ReferenceError> {
    let mut utxos = Vec::new();
    for block in blocks {
        for transaction in &block.transactions {
            for (index, _) in transaction.outputs().iter().enumerate() {
                let outpoint =
                    zebra_chain::transparent::OutPoint::from_usize(transaction.hash(), index);
                let ReadResponse::UnspentBestChainUtxo(Some(utxo)) = read_state
                    .clone()
                    .oneshot(ReadRequest::UnspentBestChainUtxo(outpoint))
                    .await
                    .map_err(ReferenceError::State)?
                else {
                    continue;
                };
                utxos.push(OfflineSeedUtxoDto {
                    outpoint: OfflineOutPointDto {
                        txid: outpoint.hash.bytes_in_serialized_order(),
                        index: outpoint.index,
                    },
                    output: OfflineTransparentOutputDto {
                        value_zat: u64::try_from(utxo.output.value.zatoshis()).map_err(|_| {
                            ReferenceError::SeedSnapshot("negative state UTXO amount".into())
                        })?,
                        script_pubkey: utxo.output.lock_script.as_raw_bytes().to_vec(),
                    },
                    height: utxo.height.0,
                    from_coinbase: utxo.from_coinbase,
                });
            }
        }
    }
    Ok(utxos)
}

fn header_bytes(block: &Block) -> Result<Vec<u8>, ReferenceError> {
    let mut bytes = Vec::new();
    block
        .header
        .zcash_serialize(&mut bytes)
        .map_err(ReferenceError::Serialize)?;
    if bytes.len() < 108 {
        return Err(ReferenceError::SeedSnapshot(
            "offline header is shorter than fixed fields".into(),
        ));
    }
    Ok(bytes)
}
