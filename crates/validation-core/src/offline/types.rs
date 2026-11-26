//! Exact offline host-projection and cryptographic primitive DTOs.
//!
//! These values deliberately retain wire bytes next to their parsed projections. A projection
//! receipt records only that the pinned SDK accepted and canonically reserialized those bytes; it
//! is not a consensus-validity result.

use serde::{Deserialize, Serialize};

pub type Bytes = Vec<u8>;
pub type Hash32 = [u8; 32];

pub const OFFLINE_DTO_SCHEMA_VERSION: u32 = 3;
/// Pinned Zebra 7 fixed-integer bincode layout for Sapling, Orchard, and Ironwood frontiers.
pub const OFFLINE_NOTE_TREE_FRONTIER_FORMAT: &str = "zebra-7.1.0-note-tree-bincode-v1";
/// Pinned Zebra 7 bincode layout for the compact history MMR cache.
pub const OFFLINE_HISTORY_CACHE_FORMAT: &str = "zebra-7.1.0-history-cache-bincode-v1";

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineProfileBinding {
    pub profile_id: String,
    pub profile_digest: Hash32,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineProjectionReceipt {
    pub profile: OfflineProfileBinding,
    pub raw_sha256: Hash32,
    pub canonical_sha256: Hash32,
    pub raw_len: u32,
    pub canonical_len: u32,
    /// A host parsing/canonicalization boundary observation, never a consensus predicate.
    pub canonical_roundtrip: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflinePool {
    Transparent,
    Sapling,
    Orchard,
    Ironwood,
    Header,
    History,
    AuthData,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflineShieldedPool {
    Sapling,
    Orchard,
    Ironwood,
}

impl From<OfflineShieldedPool> for OfflinePool {
    fn from(pool: OfflineShieldedPool) -> Self {
        match pool {
            OfflineShieldedPool::Sapling => Self::Sapling,
            OfflineShieldedPool::Orchard => Self::Orchard,
            OfflineShieldedPool::Ironwood => Self::Ironwood,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineCoordinate {
    pub block_hash: Hash32,
    pub height: u32,
    pub transaction_index: Option<u32>,
    pub input_index: Option<u32>,
    pub pool: Option<OfflinePool>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineParentId {
    pub block_hash: Hash32,
    pub height: u32,
    pub time: u32,
    pub sapling_root: Hash32,
    pub orchard_root: Hash32,
    pub ironwood_root: Hash32,
    pub history_root: Option<Hash32>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePrimitiveBinding {
    pub profile: OfflineProfileBinding,
    pub seed_id: Hash32,
    pub parent: OfflineParentId,
    pub coordinate: OfflineCoordinate,
    pub raw_block_sha256: Hash32,
    pub raw_transaction_sha256: Option<Hash32>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineHeaderDto {
    pub raw_header: Bytes,
    pub version: u32,
    pub previous_block_hash: Hash32,
    pub merkle_root: Hash32,
    pub commitment_bytes: Hash32,
    pub time: u32,
    pub difficulty_bits: u32,
    pub nonce: Bytes,
    pub equihash_solution: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineOutPointDto {
    pub txid: Hash32,
    pub index: u32,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineTransparentInputDto {
    /// `None` identifies the null previous-output form. The full raw script is still retained.
    pub previous_output: Option<OfflineOutPointDto>,
    pub script_sig: Bytes,
    pub sequence: u32,
    pub coinbase_height: Option<u32>,
    pub coinbase_data: Option<Bytes>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineTransparentOutputDto {
    pub value_zat: u64,
    pub script_pubkey: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineTransparentBundleDto {
    pub inputs: Vec<OfflineTransparentInputDto>,
    pub outputs: Vec<OfflineTransparentOutputDto>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSaplingSpendDto {
    pub cv: Hash32,
    pub anchor: Hash32,
    pub nullifier: Hash32,
    pub rk: Hash32,
    pub proof: Bytes,
    pub spend_auth_signature: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSaplingOutputDto {
    pub cv: Hash32,
    pub cmu: Hash32,
    pub ephemeral_key: Hash32,
    pub enc_ciphertext: Bytes,
    pub out_ciphertext: Bytes,
    pub proof: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSaplingBundleDto {
    pub value_balance_zat: i64,
    pub spends: Vec<OfflineSaplingSpendDto>,
    pub outputs: Vec<OfflineSaplingOutputDto>,
    pub binding_signature: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineActionDto {
    pub cv: Hash32,
    pub nullifier: Hash32,
    pub rk: Hash32,
    pub cmx: Hash32,
    pub ephemeral_key: Hash32,
    pub enc_ciphertext: Bytes,
    pub out_ciphertext: Bytes,
    pub spend_auth_signature: Bytes,
}

/// Orchard and Ironwood use the same Action/proof wire shape but are distinct pools.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineActionBundleDto {
    pub flags: u8,
    pub value_balance_zat: i64,
    pub anchor: Hash32,
    pub actions: Vec<OfflineActionDto>,
    pub proof: Bytes,
    pub binding_signature: Bytes,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineTransactionDto {
    pub projection: OfflineProjectionReceipt,
    pub raw_transaction: Bytes,
    pub txid: Hash32,
    pub auth_digest: Option<Hash32>,
    pub version: u32,
    pub version_group_id: Option<u32>,
    pub consensus_branch_id: Option<u32>,
    pub lock_time: u32,
    pub expiry_height: Option<u32>,
    pub transparent: OfflineTransparentBundleDto,
    pub sapling: Option<OfflineSaplingBundleDto>,
    pub orchard: Option<OfflineActionBundleDto>,
    pub ironwood: Option<OfflineActionBundleDto>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineBlockDto {
    pub projection: OfflineProjectionReceipt,
    pub raw_block: Bytes,
    pub block_hash: Hash32,
    pub header: OfflineHeaderDto,
    pub transactions: Vec<OfflineTransactionDto>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSeedProvenanceDto {
    pub source: String,
    /// Declares the explicit bootstrap trust boundary; it is never inferred from a checkpoint.
    pub declared_trusted: bool,
    /// A provenance assertion only, not a native cryptographic-success or consensus field.
    pub authenticated: bool,
    pub raw_snapshot_sha256: Hash32,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSeedUtxoDto {
    pub outpoint: OfflineOutPointDto,
    pub output: OfflineTransparentOutputDto,
    pub height: u32,
    pub from_coinbase: bool,
}

/// A compact pinned-SDK note-tree frontier. `frontier` is the canonical bincode serialization of
/// Zebra's `NoteCommitmentTree`; it is decoded, re-rooted, and re-encoded by the native append
/// primitive. The initial trusted seed explicitly trusts this frontier.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineNoteTreeSeedDto {
    pub format: String,
    pub frontier: Bytes,
    pub leaf_count: u64,
    pub root: Hash32,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePoolStateDto {
    pub note_tree: OfflineNoteTreeSeedDto,
    pub anchors: Vec<Hash32>,
    pub nullifiers: Vec<Hash32>,
    pub value_balance_zat: i64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineValuePoolsDto {
    pub transparent_zat: i64,
    pub sprout_zat: i64,
    pub sapling_zat: i64,
    pub orchard_zat: i64,
    pub ironwood_zat: i64,
    pub deferred_zat: i64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineNsmStateDto {
    pub value_balance_zat: i64,
    pub reissuance_deployment_height: u32,
}

/// A compact pinned-SDK history cache. `cache` is canonical variable-integer bincode of the
/// Zebra `HistoryTreeParts` shape (network kind, size, peaks, current height), versioned by
/// `format`; `root` is recomputed after decoding rather than trusted as a verdict.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineHistorySeedDto {
    pub format: String,
    pub cache: Bytes,
    pub size: u32,
    pub current_height: Option<u32>,
    pub root: Option<Hash32>,
}

/// The authenticated, newest-first header history required by the fixed offline difficulty context.
/// It is state data, not a caller-supplied expected-target hint.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineParentHeaderDto {
    pub height: u32,
    pub time: u32,
    pub difficulty_bits: u32,
    pub block_hash: Hash32,
    pub previous_block_hash: Hash32,
    pub nsm_value_balance_zat: i64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineHeaderContextStateDto {
    pub parents: Vec<OfflineParentHeaderDto>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineStateDto {
    pub parent: OfflineParentId,
    pub header_context: OfflineHeaderContextStateDto,
    pub utxos: Vec<OfflineSeedUtxoDto>,
    pub sapling: OfflinePoolStateDto,
    pub orchard: OfflinePoolStateDto,
    pub ironwood: OfflinePoolStateDto,
    pub chain_value_pools: OfflineValuePoolsDto,
    pub nsm: OfflineNsmStateDto,
    pub history: OfflineHistorySeedDto,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineSeedDto {
    pub profile: OfflineProfileBinding,
    pub seed_id: Hash32,
    pub provenance: OfflineSeedProvenanceDto,
    pub raw_snapshot: Bytes,
    pub state: OfflineStateDto,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePreviousOutputDto {
    pub outpoint: OfflineOutPointDto,
    pub output: OfflineTransparentOutputDto,
    pub height: u32,
    pub from_coinbase: bool,
}

/// The UTXO context is supplied once per transaction and borrowed by every transparent job for it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineTransparentSpendContextDto {
    pub transaction_index: u32,
    pub previous_outputs: Vec<OfflinePreviousOutputDto>,
}

/// Immutable data held by the native backend for a block job set. It contains each original wire
/// object once; individual jobs address it only through their binding coordinates.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePrimitiveInput {
    pub block: OfflineBlockDto,
    pub seed: OfflineSeedDto,
    pub transparent_spends: Vec<OfflineTransparentSpendContextDto>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "kind", content = "data")]
#[serde(deny_unknown_fields)]
pub enum OfflinePrimitiveKind {
    HeaderHash,
    Equihash,
    TransactionDigests,
    TransactionMerkleRoot,
    TransparentScriptsAndSigops,
    SaplingBundle,
    ActionBundle { pool: OfflineShieldedPool },
    CoinbaseRecovery,
    NoteCommitmentAppend { pool: OfflineShieldedPool },
    HistoryAppend,
    AuthDataRoot,
    BlockCommitment,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePrimitiveRequest {
    pub binding: OfflinePrimitiveBinding,
    pub kind: OfflinePrimitiveKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflinePrimitiveStage {
    HeaderHash,
    Equihash,
    TransactionDigests,
    TransactionMerkleRoot,
    TransparentScripts,
    TransparentSigops,
    SaplingProofsAndSignatures,
    OrchardProofAndSignatures,
    IronwoodProofAndSignatures,
    CoinbaseRecovery,
    NoteCommitmentAppend,
    HistoryAppend,
    AuthDataRoot,
    BlockCommitment,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflineCoverage {
    pub stages: Vec<OfflinePrimitiveStage>,
    pub required: u32,
    pub completed: u32,
    pub pool: Option<OfflinePool>,
    pub transaction_index: Option<u32>,
    pub input_indices: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "kind", content = "data")]
#[serde(deny_unknown_fields)]
pub enum OfflinePrimitiveOutput {
    HeaderHash {
        hash: Hash32,
    },
    Equihash {
        solution_len: u32,
    },
    TransactionDigests {
        txid: Hash32,
        auth_digest: Option<Hash32>,
    },
    TransactionMerkleRoot {
        root: Hash32,
    },
    Transparent {
        legacy_sigops: u32,
        p2sh_sigops: u32,
    },
    Shielded {
        pool: OfflineShieldedPool,
        proof_count: u32,
        spend_auth_signature_count: u32,
        binding_signature_count: u32,
    },
    Coinbase {
        coinbase_input_count: u32,
        height: Option<u32>,
        script_sig: Option<Bytes>,
    },
    NoteCommitment {
        pool: OfflineShieldedPool,
        format: String,
        frontier: Bytes,
        leaf_count: u64,
        root: Hash32,
        appended: u32,
    },
    History {
        format: String,
        cache: Bytes,
        size: u32,
        current_height: u32,
        root: Hash32,
    },
    AuthData {
        root: Hash32,
    },
    BlockCommitment {
        commitment: Hash32,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePrimitiveResult {
    pub binding: OfflinePrimitiveBinding,
    pub coverage: OfflineCoverage,
    pub output: OfflinePrimitiveOutput,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflinePrimitiveErrorCode {
    Binding,
    Profile,
    Coordinates,
    RawDigest,
    Parse,
    RoundTrip,
    MissingBundle,
    WrongPool,
    PreviousOutput,
    Script,
    Sigops,
    /// Context, indexing, FFI, or infrastructure failure; never a consensus decision.
    Backend,
    Proof,
    Signature,
    /// An aggregate verifier checked every covered proof and signature but cannot attribute its
    /// rejection to one component without changing the exact batching contract.
    Cryptographic,
    Coinbase,
    Tree,
    History,
    Commitment,
    Unsupported,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OfflinePrimitiveError {
    pub stage: OfflinePrimitiveStage,
    pub code: OfflinePrimitiveErrorCode,
    pub detail: String,
}

impl OfflinePrimitiveError {
    pub fn new(
        stage: OfflinePrimitiveStage,
        code: OfflinePrimitiveErrorCode,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            stage,
            code,
            detail: detail.into(),
        }
    }
}
