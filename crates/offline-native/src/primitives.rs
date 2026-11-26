//! Input-bound offline cryptographic and commitment primitives.
//!
//! The native boundary accepts one parsed/canonical candidate block and typed jobs addressed into
//! it. It does not offer a transaction or block validity boolean: every successful result covers
//! one explicit cryptographic or commitment obligation, while all contextual decisions stay Lean.

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    convert::TryFrom,
    io::Cursor,
    sync::{Arc, LazyLock, OnceLock},
};

use bincode::Options;
use sha2::{Digest, Sha256};

use serde::{de::DeserializeOwned, Deserialize, Serialize};
use validation_core::offline::types::{
    Hash32, OfflineCoverage, OfflinePool, OfflinePrimitiveBinding, OfflinePrimitiveError, OfflinePrimitiveErrorCode,
    OfflinePrimitiveInput, OfflinePrimitiveKind, OfflinePrimitiveOutput, OfflinePrimitiveRequest, OfflinePrimitiveResult,
    OfflinePrimitiveStage, OfflineProfileBinding, OfflineShieldedPool, OfflineTransparentSpendContextDto,
    OFFLINE_HISTORY_CACHE_FORMAT, OFFLINE_NOTE_TREE_FRONTIER_FORMAT,
};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{
        merkle::{AuthDataRoot, Root as TransactionMerkleRoot},
        ChainHistoryBlockTxAuthCommitmentHash, ChainHistoryMmrRootHash, Height,
    },
    history_tree::NonEmptyHistoryTree,
    parameters::{NetworkKind, NetworkUpgrade},
    primitives::zcash_history::{BlockCommitmentTreeRoots, Entry},
    serialization::{BytesInDisplayOrder, ZcashDeserialize},
    transaction::{HashType, Transaction, TxVersion},
    transparent,
};
use zebra_script::{CachedFfiTransaction, Sigops};

use crate::projection::sha256;

const SOURCE_COINBASE_SPEND_DOMAIN_DETAIL: &str =
    "spent coinbase origin is outside Zebra transparent_coinbase_spend's non-panicking source domain";

/// Canonical candidate material prepared before the Lean kernel receives a request.
///
/// Construction parses and projects the original wire block exactly once, validates the trusted
/// seed and compact state encodings, and deliberately retains no transparent script contexts.
/// Only [`Self::bind_transparent_contexts`] can produce an executable primitive provider.
pub struct CanonicalOfflineInput {
    input: OfflinePrimitiveInput,
    block: Arc<zebra_chain::block::Block>,
    block_hash: Hash32,
    raw_block_sha256: Hash32,
    transaction_raw_sha256: Vec<Hash32>,
    seed_trees: VerifiedSeedTrees,
}

/// A canonical candidate with the Lean-certified transparent previous-output contexts bound.
///
/// This type has no constructor accepting unresolved contexts, so script and sighash primitives
/// cannot run before the kernel has produced and the native backend has independently bound them.
pub struct PreparedOfflineInput {
    input: OfflinePrimitiveInput,
    block: Arc<zebra_chain::block::Block>,
    block_hash: Hash32,
    raw_block_sha256: Hash32,
    transaction_raw_sha256: Vec<Hash32>,
    transparent_contexts: HashMap<u32, usize>,
    seed_trees: VerifiedSeedTrees,
    previous_outputs: Vec<OnceLock<Result<Arc<Vec<transparent::Output>>, OfflinePrimitiveError>>>,
    shielded_sighashes: Vec<OnceLock<Result<zebra_chain::transaction::SigHash, String>>>,
    sapling_append: OnceLock<Result<TreeAppendReceipt, OfflinePrimitiveError>>,
    orchard_append: OnceLock<Result<TreeAppendReceipt, OfflinePrimitiveError>>,
    ironwood_append: OnceLock<Result<TreeAppendReceipt, OfflinePrimitiveError>>,
    auth_data_root: OnceLock<AuthDataRoot>,
    block_commitment: OnceLock<Result<Hash32, OfflinePrimitiveError>>,
}

impl CanonicalOfflineInput {
    /// Projects exact raw bytes and validates every raw, seed, frontier, history, and parent
    /// binding required before a Lean prepare decision.
    pub fn from_raw(
        raw_block: Vec<u8>,
        seed: validation_core::offline::types::OfflineSeedDto,
    ) -> Result<Self, OfflinePrimitiveError> {
        validate_seed(&seed)?;
        let block = parse_raw_block(&raw_block).map_err(|detail| {
            primitive_error(
                OfflinePrimitiveStage::HeaderHash,
                OfflinePrimitiveErrorCode::Parse,
                detail,
            )
        })?;
        let projection = crate::projection::project_parsed_block(
            &raw_block,
            block.as_ref(),
            seed.profile.clone(),
        )
        .map_err(|error| {
            primitive_error(
                OfflinePrimitiveStage::HeaderHash,
                OfflinePrimitiveErrorCode::RoundTrip,
                error.to_string(),
            )
        })?;
        if !projection.projection.canonical_roundtrip {
            return Err(primitive_error(
                OfflinePrimitiveStage::HeaderHash,
                OfflinePrimitiveErrorCode::RoundTrip,
                "candidate projection is not bound to a canonical raw block roundtrip",
            ));
        }
        if block.hash().bytes_in_serialized_order() != projection.block_hash {
            return Err(primitive_error(
                OfflinePrimitiveStage::HeaderHash,
                OfflinePrimitiveErrorCode::RawDigest,
                "parsed block hash does not match the freshly projected block hash",
            ));
        }
        let transaction_raw_sha256 = projection
            .transactions
            .iter()
            .map(|transaction| transaction.projection.raw_sha256)
            .collect();
        let input = OfflinePrimitiveInput {
            block: projection,
            seed,
            transparent_spends: Vec::new(),
        };
        let seed_trees = validate_seed_state(&input)?;
        validate_header_context(&input, block.as_ref())?;
        validate_source_spend_domain(&input)?;
        Ok(Self {
            block_hash: input.block.block_hash,
            raw_block_sha256: input.block.projection.raw_sha256,
            input,
            block,
            transaction_raw_sha256,
            seed_trees,
        })
    }

    /// Returns the initial worker input, whose context vector is always empty.
    pub fn input(&self) -> &OfflinePrimitiveInput {
        &self.input
    }

    /// Returns the original canonical input without copying it.
    pub fn into_input(self) -> OfflinePrimitiveInput {
        self.input
    }

    /// Binds the exact contexts returned by Lean preparation without reparsing, reprojecting, or
    /// rehashing the original candidate.
    pub fn bind_transparent_contexts(
        mut self,
        transparent_spends: Vec<OfflineTransparentSpendContextDto>,
    ) -> Result<PreparedOfflineInput, OfflinePrimitiveError> {
        self.input.transparent_spends = transparent_spends;
        let transparent_contexts = validate_transparent_contexts(&self.input, self.block.as_ref())?;
        let transaction_count = self.block.transactions.len();
        Ok(PreparedOfflineInput {
            input: self.input,
            block: self.block,
            block_hash: self.block_hash,
            raw_block_sha256: self.raw_block_sha256,
            transaction_raw_sha256: self.transaction_raw_sha256,
            transparent_contexts,
            seed_trees: self.seed_trees,
            previous_outputs: (0..transaction_count).map(|_| OnceLock::new()).collect(),
            shielded_sighashes: (0..transaction_count).map(|_| OnceLock::new()).collect(),
            sapling_append: OnceLock::new(),
            orchard_append: OnceLock::new(),
            ironwood_append: OnceLock::new(),
            auth_data_root: OnceLock::new(),
            block_commitment: OnceLock::new(),
        })
    }
}

impl PreparedOfflineInput {
    /// Returns the complete primitive input, including only contexts certified by Lean preparation.
    pub fn input(&self) -> &OfflinePrimitiveInput {
        &self.input
    }

    /// Consumes this provider after all primitive evidence has been collected.
    pub fn into_input(self) -> OfflinePrimitiveInput {
        self.input
    }

    /// Execute one typed primitive. A successful result is evidence for exactly the returned
    /// stages; omitted work never becomes a success result.
    pub fn execute(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        self.check_binding(&request.binding, request.kind)?;
        match request.kind {
            OfflinePrimitiveKind::HeaderHash => self.header_hash(request),
            OfflinePrimitiveKind::Equihash => self.equihash(request),
            OfflinePrimitiveKind::TransactionDigests => self.transaction_digests(request),
            OfflinePrimitiveKind::TransactionMerkleRoot => self.transaction_merkle_root(request),
            OfflinePrimitiveKind::TransparentScriptsAndSigops => self.transparent(request),
            OfflinePrimitiveKind::SaplingBundle => self.sapling(request),
            OfflinePrimitiveKind::ActionBundle { pool } => self.action_bundle(request, pool),
            OfflinePrimitiveKind::CoinbaseRecovery => self.coinbase(request),
            OfflinePrimitiveKind::NoteCommitmentAppend { pool } => self.note_commitment(request, pool),
            OfflinePrimitiveKind::HistoryAppend => self.history(request),
            OfflinePrimitiveKind::AuthDataRoot => self.auth_data(request),
            OfflinePrimitiveKind::BlockCommitment => self.block_commitment(request),
        }
    }

    fn header_hash(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        Ok(result(
            request,
            coverage(OfflinePrimitiveStage::HeaderHash, 1, None, None, Vec::new()),
            OfflinePrimitiveOutput::HeaderHash {
                hash: self.block_hash,
            },
        ))
    }

    fn equihash(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        self.block
            .header
            .solution
            .check(self.block.header.as_ref())
            .map_err(|error| {
                primitive_error(
                    OfflinePrimitiveStage::Equihash,
                    OfflinePrimitiveErrorCode::Proof,
                    error.to_string(),
                )
            })?;
        let solution_len =
            u32::try_from(self.input.block.header.equihash_solution.len()).map_err(|_| {
                primitive_error(
                    OfflinePrimitiveStage::Equihash,
                    OfflinePrimitiveErrorCode::Parse,
                    "Equihash solution length does not fit u32",
                )
            })?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::Equihash,
                1,
                Some(OfflinePool::Header),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::Equihash { solution_len },
        ))
    }

    fn transaction_digests(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let (transaction_index, transaction) =
            self.transaction(request, OfflinePrimitiveStage::TransactionDigests)?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::TransactionDigests,
                1,
                None,
                Some(transaction_index),
                Vec::new(),
            ),
            OfflinePrimitiveOutput::TransactionDigests {
                txid: transaction.hash().bytes_in_serialized_order(),
                auth_digest: transaction.auth_digest().map(Into::into),
            },
        ))
    }

    fn transaction_merkle_root(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let transaction_count = u32::try_from(self.block.transactions.len()).map_err(|_| {
            primitive_error(
                OfflinePrimitiveStage::TransactionMerkleRoot,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction count does not fit u32",
            )
        })?;
        let required = transaction_count.checked_add(1).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::TransactionMerkleRoot,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction Merkle coverage overflowed",
            )
        })?;

        let root: Hash32 = self
            .block
            .transactions
            .iter()
            .collect::<TransactionMerkleRoot>()
            .into();
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::TransactionMerkleRoot,
                required,
                Some(OfflinePool::Header),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::TransactionMerkleRoot { root },
        ))
    }

    fn transparent(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let (transaction_index, transaction) =
            self.transaction(request, OfflinePrimitiveStage::TransparentScripts)?;
        let inputs = transaction.inputs();
        let input_count = u32::try_from(inputs.len()).map_err(|_| {
            primitive_error(
                OfflinePrimitiveStage::TransparentScripts,
                OfflinePrimitiveErrorCode::Coordinates,
                "transparent input count does not fit u32",
            )
        })?;

        let (legacy_sigops, p2sh_sigops, input_indices, script_count) = if transaction.is_coinbase()
        {
            self.require_empty_context(transaction_index, OfflinePrimitiveStage::TransparentScripts)?;
            let legacy = transaction.sigops().map_err(|error| {
                script_adapter_error(
                    OfflinePrimitiveStage::TransparentSigops,
                    ScriptAdapterFailure::Ffi(&error),
                    error.to_string(),
                )
            })?;
            (legacy, 0, Vec::new(), 0)
        } else {
            let previous_outputs = self.previous_outputs(transaction_index, transaction)?;
            let network_upgrade = self.network_upgrade(request.binding.coordinate.height);
            let cached = CachedFfiTransaction::new(
                Arc::clone(transaction),
                previous_outputs,
                network_upgrade,
            )
            .map_err(|error| {
                script_adapter_error(
                    OfflinePrimitiveStage::TransparentScripts,
                    ScriptAdapterFailure::Verifier(&error),
                    error.to_string(),
                )
            })?;
            let mut input_indices = Vec::with_capacity(inputs.len());
            for input_index in 0..inputs.len() {
                cached.is_valid(input_index).map_err(|error| {
                    script_adapter_error(
                        OfflinePrimitiveStage::TransparentScripts,
                        ScriptAdapterFailure::Verifier(&error),
                        format!("input {input_index}: {error}"),
                    )
                })?;
                input_indices.push(u32::try_from(input_index).map_err(|_| {
                    primitive_error(
                        OfflinePrimitiveStage::TransparentScripts,
                        OfflinePrimitiveErrorCode::Coordinates,
                        "transparent input index does not fit u32",
                    )
                })?);
            }
            let legacy = cached.sigops().map_err(|error| {
                script_adapter_error(
                    OfflinePrimitiveStage::TransparentSigops,
                    ScriptAdapterFailure::Ffi(&error),
                    error.to_string(),
                )
            })?;
            (legacy, cached.p2sh_sigops(), input_indices, input_count)
        };
        let required = script_count.checked_add(1).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::TransparentSigops,
                OfflinePrimitiveErrorCode::Coordinates,
                "transparent verification coverage overflowed",
            )
        })?;

        let output = OfflinePrimitiveOutput::Transparent {
            legacy_sigops,
            p2sh_sigops,
        };
        Ok(result(
            request,
            coverage_many(
                vec![
                    OfflinePrimitiveStage::TransparentScripts,
                    OfflinePrimitiveStage::TransparentSigops,
                ],
                required,
                Some(OfflinePool::Transparent),
                Some(transaction_index),
                input_indices,
            ),
            output,
        ))
    }

    fn sapling(&self, request: &OfflinePrimitiveRequest) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let (transaction_index, transaction) =
            self.transaction(request, OfflinePrimitiveStage::SaplingProofsAndSignatures)?;
        require_modern_transaction(transaction, OfflinePrimitiveStage::SaplingProofsAndSignatures)?;
        let bundle = transaction.sapling_bundle().ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                OfflinePrimitiveErrorCode::MissingBundle,
                "Sapling primitive requested for a transaction without a Sapling bundle",
            )
        })?;
        let sighash = self.sighash(
            transaction_index,
            transaction,
            request.binding.coordinate.height,
            OfflinePrimitiveStage::SaplingProofsAndSignatures,
        )?;
        let proof_count =
            u32::try_from(bundle.shielded_spends().len() + bundle.shielded_outputs().len())
                .map_err(|_| {
                    primitive_error(
                        OfflinePrimitiveStage::SaplingProofsAndSignatures,
                        OfflinePrimitiveErrorCode::Coordinates,
                        "Sapling proof count does not fit u32",
                    )
                })?;
        let spend_auth_signature_count =
            u32::try_from(bundle.shielded_spends().len()).map_err(|_| {
                primitive_error(
                    OfflinePrimitiveStage::SaplingProofsAndSignatures,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "Sapling spend signature count does not fit u32",
                )
            })?;
        let mut verifier = sapling_crypto::BatchValidator::new();
        if !verifier.check_bundle(bundle.clone(), sighash.0) {
            return Err(primitive_error(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
                "Sapling bundle failed structural, proof, or signature preparation",
            ));
        }
        let prover = zcash_proofs::prover::LocalTxProver::bundled();
        let (spend_vk, output_vk) = prover.verifying_keys();
        if !verifier.validate(&spend_vk, &output_vk, rand::rng()) {
            return Err(primitive_error(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                OfflinePrimitiveErrorCode::Cryptographic,
                "Sapling batch proof/signature verification failed",
            ));
        }
        let required = proof_count
            .checked_add(spend_auth_signature_count)
            .and_then(|count| count.checked_add(1))
            .ok_or_else(|| {
                primitive_error(
                    OfflinePrimitiveStage::SaplingProofsAndSignatures,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "Sapling verification coverage overflowed",
                )
            })?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::SaplingProofsAndSignatures,
                required,
                Some(OfflinePool::Sapling),
                Some(transaction_index),
                Vec::new(),
            ),
            OfflinePrimitiveOutput::Shielded {
                pool: OfflineShieldedPool::Sapling,
                proof_count,
                spend_auth_signature_count,
                binding_signature_count: 1,
            },
        ))
    }

    fn action_bundle(
        &self,
        request: &OfflinePrimitiveRequest,
        pool: OfflineShieldedPool,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let stage = match pool {
            OfflineShieldedPool::Sapling => {
                return Err(primitive_error(
                    OfflinePrimitiveStage::OrchardProofAndSignatures,
                    OfflinePrimitiveErrorCode::WrongPool,
                    "ActionBundle is only defined for Orchard or Ironwood",
                ));
            }
            OfflineShieldedPool::Orchard => OfflinePrimitiveStage::OrchardProofAndSignatures,
            OfflineShieldedPool::Ironwood => OfflinePrimitiveStage::IronwoodProofAndSignatures,
        };
        let (transaction_index, transaction) = self.transaction(request, stage)?;
        require_modern_transaction(transaction, stage)?;
        let bundle = match pool {
            OfflineShieldedPool::Orchard => transaction.orchard_bundle(),
            OfflineShieldedPool::Ironwood => transaction.ironwood_bundle(),
            OfflineShieldedPool::Sapling => None,
        }
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::MissingBundle,
                "shielded primitive requested for an absent bundle",
            )
        })?;
        let expected_proof_len = orchard::Proof::expected_proof_size(bundle.actions().len());
        if bundle.authorization().proof().as_ref().len() != expected_proof_len {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Proof,
                format!(
                    "non-canonical {pool:?} proof length: expected {expected_proof_len}, got {}",
                    bundle.authorization().proof().as_ref().len()
                ),
            ));
        }
        let sighash = self.sighash(
            transaction_index,
            transaction,
            request.binding.coordinate.height,
            stage,
        )?;
        let mut verifier = orchard::bundle::BatchValidator::new(nu7_orchard_verifying_key());
        verifier.add_bundle(bundle, sighash.0).map_err(|error| {
            primitive_error(stage, OfflinePrimitiveErrorCode::Proof, error.to_string())
        })?;
        if !verifier.validate(rand::rng()) {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Cryptographic,
                format!("{pool:?} batch proof/signature verification failed"),
            ));
        }
        let proof_count = 1u32;
        let spend_auth_signature_count = u32::try_from(bundle.actions().len()).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "Action signature count does not fit u32",
            )
        })?;
        let required = proof_count
            .checked_add(spend_auth_signature_count)
            .and_then(|count| count.checked_add(1))
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "Action verification coverage overflowed",
                )
            })?;
        Ok(result(
            request,
            coverage(
                stage,
                required,
                Some(pool.into()),
                Some(transaction_index),
                Vec::new(),
            ),
            OfflinePrimitiveOutput::Shielded {
                pool,
                proof_count,
                spend_auth_signature_count,
                binding_signature_count: 1,
            },
        ))
    }

    fn coinbase(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let (transaction_index, transaction) =
            self.transaction(request, OfflinePrimitiveStage::CoinbaseRecovery)?;
        if !transaction.is_coinbase() {
            return Err(primitive_error(
                OfflinePrimitiveStage::CoinbaseRecovery,
                OfflinePrimitiveErrorCode::Coinbase,
                "coinbase recovery requested for a non-coinbase transaction",
            ));
        }
        zebra_consensus::transaction::check::coinbase_outputs_are_decryptable(
            transaction,
            crate::profile::network(),
            zebra_chain::block::Height(request.binding.coordinate.height),
        )
        .map_err(|error| {
            primitive_error(
                OfflinePrimitiveStage::CoinbaseRecovery,
                OfflinePrimitiveErrorCode::Coinbase,
                error.to_string(),
            )
        })?;
        let inputs = transaction.inputs();
        let mut recovered = None;
        let mut coinbase_input_count = 0u32;
        for input in &inputs {
            if let transparent::Input::Coinbase { height, .. } = input {
                coinbase_input_count = coinbase_input_count.checked_add(1).ok_or_else(|| {
                    primitive_error(
                        OfflinePrimitiveStage::CoinbaseRecovery,
                        OfflinePrimitiveErrorCode::Coinbase,
                        "coinbase input count overflowed",
                    )
                })?;
                recovered = Some((
                    u32::from(*height),
                    input.coinbase_script().ok_or_else(|| {
                        primitive_error(
                            OfflinePrimitiveStage::CoinbaseRecovery,
                            OfflinePrimitiveErrorCode::Coinbase,
                            "could not recover canonical coinbase script",
                        )
                    })?,
                ));
            }
        }
        let (height, script_sig) = recovered.ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::CoinbaseRecovery,
                OfflinePrimitiveErrorCode::Coinbase,
                "coinbase transaction has no recoverable coinbase input",
            )
        })?;
        let recovered_outputs = transaction
            .sapling_outputs()
            .count()
            .checked_add(transaction.orchard_actions().count())
            .and_then(|count| count.checked_add(transaction.ironwood_actions().count()))
            .and_then(|count| count.checked_add(1))
            .and_then(|count| u32::try_from(count).ok())
            .ok_or_else(|| {
                primitive_error(
                    OfflinePrimitiveStage::CoinbaseRecovery,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "coinbase recovery coverage overflow",
                )
            })?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::CoinbaseRecovery,
                recovered_outputs,
                Some(OfflinePool::Transparent),
                Some(transaction_index),
                vec![0],
            ),
            OfflinePrimitiveOutput::Coinbase {
                coinbase_input_count,
                height: Some(height),
                script_sig: Some(script_sig),
            },
        ))
    }

    fn append_receipt(&self, pool: OfflineShieldedPool) -> Result<&TreeAppendReceipt, OfflinePrimitiveError> {
        let cached = match pool {
            OfflineShieldedPool::Sapling => self
                .sapling_append
                .get_or_init(|| append_sapling_tree(&self.seed_trees.sapling, &self.block)),
            OfflineShieldedPool::Orchard => self
                .orchard_append
                .get_or_init(|| append_orchard_tree(&self.seed_trees.orchard, &self.block, false)),
            OfflineShieldedPool::Ironwood => self
                .ironwood_append
                .get_or_init(|| append_orchard_tree(&self.seed_trees.ironwood, &self.block, true)),
        };
        cached.as_ref().map_err(Clone::clone)
    }

    fn note_commitment(
        &self,
        request: &OfflinePrimitiveRequest,
        pool: OfflineShieldedPool,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let receipt = self.append_receipt(pool)?;
        let required = receipt.appended.checked_add(1).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::NoteCommitmentAppend,
                OfflinePrimitiveErrorCode::Coordinates,
                "note commitment coverage overflowed",
            )
        })?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::NoteCommitmentAppend,
                required,
                Some(pool.into()),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::NoteCommitment {
                pool,
                format: OFFLINE_NOTE_TREE_FRONTIER_FORMAT.to_owned(),
                frontier: receipt.frontier.clone(),
                leaf_count: receipt.leaf_count,
                root: receipt.root,
                appended: receipt.appended,
            },
        ))
    }

    fn history(&self, request: &OfflinePrimitiveRequest) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        validate_compact_work(self.block.as_ref(), OfflinePrimitiveStage::HistoryAppend)?;
        let sapling = self.append_receipt(OfflineShieldedPool::Sapling)?;
        let orchard = self.append_receipt(OfflineShieldedPool::Orchard)?;
        let ironwood = self.append_receipt(OfflineShieldedPool::Ironwood)?;
        let roots = HistoryRoots::new(
            sapling.root,
            orchard.root,
            ironwood.root,
            OfflinePrimitiveStage::HistoryAppend,
        )?;
        let mut tree = self.seed_trees.history.clone();
        let cached_height = u32::from(tree.current_height());
        if cached_height != self.input.seed.state.parent.height {
            return Err(primitive_error(
                OfflinePrimitiveStage::HistoryAppend,
                OfflinePrimitiveErrorCode::History,
                "history cache height does not bind the seeded parent",
            ));
        }
        let candidate_height = self.block.coinbase_height().map(u32::from).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::HistoryAppend,
                OfflinePrimitiveErrorCode::History,
                "candidate block has no recoverable coinbase height",
            )
        })?;
        if candidate_height != request.binding.coordinate.height {
            return Err(primitive_error(
                OfflinePrimitiveStage::HistoryAppend,
                OfflinePrimitiveErrorCode::Coordinates,
                "candidate coinbase height does not bind the history job coordinate",
            ));
        }
        let expected_height = cached_height.checked_add(1).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::HistoryAppend,
                OfflinePrimitiveErrorCode::History,
                "history cache height overflowed",
            )
        })?;
        if candidate_height != expected_height {
            return Err(primitive_error(
                OfflinePrimitiveStage::HistoryAppend,
                OfflinePrimitiveErrorCode::History,
                "candidate height is not adjacent to compact history cache",
            ));
        }
        tree.push(self.block.clone(), roots.borrow())
            .map_err(|error| {
                primitive_error(
                    OfflinePrimitiveStage::HistoryAppend,
                    OfflinePrimitiveErrorCode::History,
                    error.to_string(),
                )
            })?;
        let root: Hash32 = tree.hash().into();
        let cache = encode_history_cache(&tree, OfflinePrimitiveStage::HistoryAppend)?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::HistoryAppend,
                1,
                Some(OfflinePool::History),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::History {
                format: OFFLINE_HISTORY_CACHE_FORMAT.to_owned(),
                cache,
                size: tree.size(),
                current_height: u32::from(tree.current_height()),
                root,
            },
        ))
    }

    fn auth_data(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let root: Hash32 = self.auth_data_root().into();
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::AuthDataRoot,
                1,
                Some(OfflinePool::AuthData),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::AuthData { root },
        ))
    }

    fn auth_data_root(&self) -> AuthDataRoot {
        *self
            .auth_data_root
            .get_or_init(|| self.block.auth_data_root())
    }

    fn block_commitment(
        &self,
        request: &OfflinePrimitiveRequest,
    ) -> Result<OfflinePrimitiveResult, OfflinePrimitiveError> {
        let commitment = self.cached_block_commitment()?;
        Ok(result(
            request,
            coverage(
                OfflinePrimitiveStage::BlockCommitment,
                1,
                Some(OfflinePool::Header),
                None,
                Vec::new(),
            ),
            OfflinePrimitiveOutput::BlockCommitment { commitment },
        ))
    }

    fn cached_block_commitment(&self) -> Result<Hash32, OfflinePrimitiveError> {
        self.block_commitment
            .get_or_init(|| {
                let history_root = self.input.seed.state.history.root.ok_or_else(|| {
                    primitive_error(
                        OfflinePrimitiveStage::BlockCommitment,
                        OfflinePrimitiveErrorCode::Commitment,
                        "NU7 block commitment requires the exact previous history root",
                    )
                })?;
                let history_root = ChainHistoryMmrRootHash::from(history_root);
                let auth_data_root = self.auth_data_root();
                Ok(ChainHistoryBlockTxAuthCommitmentHash::from_commitments(
                    &history_root,
                    &auth_data_root,
                )
                .into())
            })
            .as_ref()
            .map(|commitment| *commitment)
            .map_err(Clone::clone)
    }

    fn check_binding(
        &self,
        binding: &OfflinePrimitiveBinding,
        kind: OfflinePrimitiveKind,
    ) -> Result<(), OfflinePrimitiveError> {
        let stage = stage(kind);
        let profile = &binding.profile;
        if self.input.seed.profile != *profile || self.input.block.projection.profile != *profile {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Profile,
                "job, seed, and block profile bindings must be the configured offline profile",
            ));
        }

        if binding.seed_id != self.input.seed.seed_id {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Binding,
                "job seed identifier does not bind the supplied seed",
            ));
        }
        if binding.parent != self.input.seed.state.parent {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Binding,
                "job parent does not match the seeded parent state",
            ));
        }
        let expected_height = binding.parent.height.checked_add(1).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "candidate height overflows u32",
            )
        })?;
        if binding.coordinate.height != expected_height
            || binding.coordinate.block_hash != self.block_hash
            || binding.raw_block_sha256 != self.raw_block_sha256
        {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Binding,
                "job coordinate or raw block digest does not bind this candidate block",
            ));
        }

        match kind {
            OfflinePrimitiveKind::HeaderHash
            | OfflinePrimitiveKind::Equihash
            | OfflinePrimitiveKind::TransactionMerkleRoot
            | OfflinePrimitiveKind::BlockCommitment => {
                require_block_coordinate(binding, OfflinePool::Header, stage)?;
            }
            OfflinePrimitiveKind::AuthDataRoot => {
                require_block_coordinate(binding, OfflinePool::AuthData, stage)?
            }
            OfflinePrimitiveKind::HistoryAppend => {
                require_block_coordinate(binding, OfflinePool::History, stage)?
            }
            OfflinePrimitiveKind::NoteCommitmentAppend { pool } => {
                require_block_coordinate(binding, pool.into(), stage)?;
            }
            OfflinePrimitiveKind::TransactionDigests => {
                self.check_transaction_binding(binding, None, stage)?;
            }
            OfflinePrimitiveKind::TransparentScriptsAndSigops => {
                self.check_transaction_binding(binding, Some(OfflinePool::Transparent), stage)?;
            }
            OfflinePrimitiveKind::SaplingBundle => {
                self.check_transaction_binding(binding, Some(OfflinePool::Sapling), stage)?;
            }
            OfflinePrimitiveKind::ActionBundle { pool } => {
                self.check_transaction_binding(binding, Some(pool.into()), stage)?;
            }
            OfflinePrimitiveKind::CoinbaseRecovery => {
                self.check_transaction_binding(binding, Some(OfflinePool::Transparent), stage)?;
            }
        }
        Ok(())
    }

    fn check_transaction_binding(
        &self,
        binding: &OfflinePrimitiveBinding,
        expected_pool: Option<OfflinePool>,
        stage: OfflinePrimitiveStage,
    ) -> Result<(), OfflinePrimitiveError> {
        if binding.coordinate.pool != expected_pool || binding.coordinate.input_index.is_some() {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction job has an unexpected pool or input coordinate",
            ));
        }
        let transaction_index = binding.coordinate.transaction_index.ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction job is missing its transaction coordinate",
            )
        })?;
        let index = usize::try_from(transaction_index).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate does not fit usize",
            )
        })?;
        let raw_transaction_sha256 = self.transaction_raw_sha256.get(index).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate is outside the verified block projection",
            )
        })?;
        if binding.raw_transaction_sha256 != Some(*raw_transaction_sha256) {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::RawDigest,
                "job transaction digest does not bind the verified original transaction bytes",
            ));
        }
        Ok(())
    }

    fn transaction(
        &self,
        request: &OfflinePrimitiveRequest,
        stage: OfflinePrimitiveStage,
    ) -> Result<(u32, &Arc<Transaction>), OfflinePrimitiveError> {
        let transaction_index = request
            .binding
            .coordinate
            .transaction_index
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "transaction operation has no transaction coordinate",
                )
            })?;
        let index = usize::try_from(transaction_index).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate does not fit usize",
            )
        })?;
        let transaction = self.block.transactions.get(index).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate is outside parsed block",
            )
        })?;
        Ok((transaction_index, transaction))
    }

    fn network_upgrade(&self, height: u32) -> NetworkUpgrade {
        NetworkUpgrade::current(crate::network(), Height(height))
    }

    fn previous_outputs(
        &self,
        transaction_index: u32,
        transaction: &Transaction,
    ) -> Result<Arc<Vec<transparent::Output>>, OfflinePrimitiveError> {
        let index = usize::try_from(transaction_index).map_err(|_| {
            primitive_error(
                OfflinePrimitiveStage::TransparentScripts,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate does not fit usize",
            )
        })?;
        let cache = self.previous_outputs.get(index).ok_or_else(|| {
            primitive_error(
                OfflinePrimitiveStage::TransparentScripts,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate is outside the parsed block",
            )
        })?;
        cache
            .get_or_init(|| self.build_previous_outputs(transaction_index, transaction))
            .as_ref()
            .map(Arc::clone)
            .map_err(Clone::clone)
    }

    fn build_previous_outputs(
        &self,
        transaction_index: u32,
        transaction: &Transaction,
    ) -> Result<Arc<Vec<transparent::Output>>, OfflinePrimitiveError> {
        let stage = OfflinePrimitiveStage::TransparentScripts;
        if transaction.is_coinbase() {
            self.require_empty_context(transaction_index, stage)?;
            return Ok(Arc::new(Vec::new()));
        }
        let inputs = transaction.inputs();
        if inputs.is_empty() {
            return Ok(Arc::new(Vec::new()));
        }
        let context = self.transparent_context(transaction_index, stage)?;
        if inputs.len() != context.previous_outputs.len() {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "transparent input count does not match supplied previous outputs",
            ));
        }
        let mut outputs = Vec::with_capacity(context.previous_outputs.len());
        for (input, previous) in inputs.iter().zip(&context.previous_outputs) {
            let Some(outpoint) = input.outpoint() else {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "coinbase input appeared in a non-coinbase transparent script job",
                ));
            };
            if outpoint.hash.bytes_in_serialized_order() != previous.outpoint.txid
                || outpoint.index != previous.outpoint.index
            {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "previous-output context is not aligned to the original input outpoint",
                ));
            }
            let value =
                Amount::<NonNegative>::try_from(previous.output.value_zat).map_err(|error| {
                    primitive_error(
                        stage,
                        OfflinePrimitiveErrorCode::PreviousOutput,
                        error.to_string(),
                    )
                })?;
            outputs.push(transparent::Output::new(
                value,
                transparent::Script::new(&previous.output.script_pubkey),
            ));
        }
        Ok(Arc::new(outputs))
    }

    fn transparent_context(
        &self,
        transaction_index: u32,
        stage: OfflinePrimitiveStage,
    ) -> Result<&OfflineTransparentSpendContextDto, OfflinePrimitiveError> {
        let index = self
            .transparent_contexts
            .get(&transaction_index)
            .copied()
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "transaction has no supplied transparent previous-output context",
                )
            })?;
        self.input.transparent_spends.get(index).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "bound transparent context index is outside the prepared input",
            )
        })
    }

    fn require_empty_context(
        &self,
        transaction_index: u32,
        stage: OfflinePrimitiveStage,
    ) -> Result<(), OfflinePrimitiveError> {
        if self.transparent_contexts.contains_key(&transaction_index) {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "coinbase transaction must not receive a transparent previous-output context",
            ));
        }
        Ok(())
    }

    fn sighash(
        &self,
        transaction_index: u32,
        transaction: &Transaction,
        height: u32,
        stage: OfflinePrimitiveStage,
    ) -> Result<zebra_chain::transaction::SigHash, OfflinePrimitiveError> {
        if transaction.is_coinbase() {
            self.require_empty_context(transaction_index, stage)?;
        }
        let outputs = self.previous_outputs(transaction_index, transaction)?;
        let index = usize::try_from(transaction_index).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate does not fit usize",
            )
        })?;
        let cache = self.shielded_sighashes.get(index).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction coordinate is outside the parsed block",
            )
        })?;
        cache
            .get_or_init(|| {
                transaction
                    .sighash(self.network_upgrade(height), HashType::ALL, outputs, None)
                    .map_err(|error| error.to_string())
            })
            .as_ref()
            .map(|sighash| *sighash)
            .map_err(|detail| {
                script_adapter_error(stage, ScriptAdapterFailure::Context, detail.clone())
            })
    }
}

/// Native failures around a transparent verifier must not become a consensus verdict.
///
/// Only the two verified script-invalid forms are semantic: Zebra's direct
/// `ScriptInvalid` result and the FFI's typed script failure. Every index,
/// context, unknown-FFI, or sighash failure remains a backend result.
enum ScriptAdapterFailure<'a> {
    Verifier(&'a zebra_script::Error),
    Ffi(&'a libzcash_script::Error),
    Context,
}

fn classify_script_adapter_failure(failure: ScriptAdapterFailure<'_>) -> OfflinePrimitiveErrorCode {
    match failure {
        ScriptAdapterFailure::Verifier(zebra_script::Error::ScriptInvalid)
        | ScriptAdapterFailure::Verifier(zebra_script::Error::Unknown(
            libzcash_script::Error::Script(_),
        ))
        | ScriptAdapterFailure::Ffi(libzcash_script::Error::Script(_)) => {
            OfflinePrimitiveErrorCode::Script
        }
        ScriptAdapterFailure::Verifier(_)
        | ScriptAdapterFailure::Ffi(_)
        | ScriptAdapterFailure::Context => OfflinePrimitiveErrorCode::Backend,
    }
}

/// Classifies one actual Zebra script-verifier result without consulting diagnostic text.
///
/// This direct adapter boundary is public so native regressions can exercise the same typed
/// classification used by scripts, sigops, cache construction, and sighash paths.
pub fn classify_script_verifier_error(error: &zebra_script::Error) -> OfflinePrimitiveErrorCode {
    classify_script_adapter_failure(ScriptAdapterFailure::Verifier(error))
}

fn script_adapter_error(
    stage: OfflinePrimitiveStage,
    failure: ScriptAdapterFailure<'_>,
    detail: impl Into<String>,
) -> OfflinePrimitiveError {
    primitive_error(stage, classify_script_adapter_failure(failure), detail)
}

fn validate_compact_work(
    block: &zebra_chain::block::Block,
    stage: OfflinePrimitiveStage,
) -> Result<(), OfflinePrimitiveError> {
    if block.header.difficulty_threshold.to_work().is_some() {
        return Ok(());
    }
    Err(primitive_error(
        stage,
        OfflinePrimitiveErrorCode::Backend,
        "candidate compact difficulty has no representable Zebra work value",
    ))
}

fn parse_raw_block(raw: &[u8]) -> Result<Arc<zebra_chain::block::Block>, String> {
    Ok(Arc::new(
        zebra_chain::block::Block::zcash_deserialize(raw).map_err(|error| error.to_string())?,
    ))
}

fn require_modern_transaction(
    transaction: &Transaction,
    stage: OfflinePrimitiveStage,
) -> Result<(), OfflinePrimitiveError> {
    if matches!(transaction.tx_version(), TxVersion::V5 | TxVersion::V6) {
        Ok(())
    } else {
        Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Unsupported,
            "pre-NU5 transaction encodings have no offline modern shielded bundle",
        ))
    }
}

fn validate_seed(seed: &validation_core::offline::types::OfflineSeedDto) -> Result<(), OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::HeaderHash;
    if seed.profile != crate::profile::profile_binding() {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Profile,
            "seed must use the configured offline profile",
        ));
    }
    if seed.provenance.source.is_empty()
        || !seed.provenance.declared_trusted
        || seed.provenance.authenticated
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed provenance must be an explicit declared-trusted, unauthenticated bootstrap",
        ));
    }
    let snapshot_state: validation_core::offline::types::OfflineStateDto =
        serde_json::from_slice(&seed.raw_snapshot).map_err(|error| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Parse,
                format!("seed snapshot is not a strict offline state JSON document: {error}"),
            )
        })?;
    if snapshot_state != seed.state {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed snapshot state differs from the structured offline state",
        ));
    }
    let canonical_snapshot = serde_json::to_vec(&snapshot_state).map_err(|error| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Parse,
            format!("could not serialize canonical offline state snapshot: {error}"),
        )
    })?;
    if canonical_snapshot != seed.raw_snapshot {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::RoundTrip,
            "seed snapshot is not the canonical strict offline state JSON encoding",
        ));
    }
    let snapshot_digest = sha256(&canonical_snapshot);
    if seed.provenance.raw_snapshot_sha256 != snapshot_digest {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::RawDigest,
            "seed provenance digest does not bind canonical state snapshot bytes",
        ));
    }
    let derived_seed_id = derive_seed_id(&seed.profile, snapshot_digest, stage)?;
    if seed.seed_id != derived_seed_id {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed identifier does not bind profile and canonical state snapshot digest",
        ));
    }
    Ok(())
}

struct VerifiedSeedTrees {
    sapling: zebra_chain::sapling::tree::NoteCommitmentTree,
    orchard: zebra_chain::orchard::tree::NoteCommitmentTree,
    ironwood: zebra_chain::orchard::tree::NoteCommitmentTree,
    history: NonEmptyHistoryTree,
}

fn validate_seed_state(input: &OfflinePrimitiveInput) -> Result<VerifiedSeedTrees, OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::HeaderHash;
    let state = &input.seed.state;
    let sapling: zebra_chain::sapling::tree::NoteCommitmentTree =
        decode_note_frontier(&state.sapling, stage, "Sapling")?;
    let orchard: zebra_chain::orchard::tree::NoteCommitmentTree =
        decode_note_frontier(&state.orchard, stage, "Orchard")?;
    let ironwood: zebra_chain::orchard::tree::NoteCommitmentTree =
        decode_note_frontier(&state.ironwood, stage, "Ironwood")?;
    let history = decode_history_cache(&state.history, state.parent.height, stage)?;
    let history_root: Hash32 = history.hash().into();
    if state.parent.sapling_root != sapling.hash()
        || state.parent.orchard_root != orchard.hash()
        || state.parent.ironwood_root != ironwood.hash()
        || state.parent.history_root != Some(history_root)
        || state.parent.height != u32::from(history.current_height())
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed parent identity does not bind verified compact frontier and history state",
        ));
    }
    Ok(VerifiedSeedTrees {
        sapling,
        orchard,
        ironwood,
        history,
    })
}

fn validate_header_context(
    input: &OfflinePrimitiveInput,
    block: &zebra_chain::block::Block,
) -> Result<(), OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::HeaderHash;
    let context = &input.seed.state.header_context;
    let parent = &input.seed.state.parent;
    let candidate_height = parent.height.checked_add(1).ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Coordinates,
            "candidate height overflows u32",
        )
    })?;
    let span =
        NetworkUpgrade::averaging_window_for_height(crate::network(), Height(candidate_height))
            .checked_add(11)
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "configured difficulty context span overflows",
                )
            })?;
    let required = usize::try_from(candidate_height)
        .map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "candidate height does not fit usize",
            )
        })?
        .min(span);
    if context.parents.len() != required {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed header context does not have the exact configured profile length",
        ));
    }
    let newest = context.parents.first().ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "seed has no authenticated parent-header context",
        )
    })?;
    if newest.height != parent.height
        || newest.time != parent.time
        || newest.block_hash != parent.block_hash
        || newest.nsm_value_balance_zat != input.seed.state.nsm.value_balance_zat
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "newest authenticated header context does not bind the seeded parent and NSM state",
        ));
    }
    for pair in context.parents.windows(2) {
        let newer = &pair[0];
        let older = &pair[1];
        if newer.height.checked_sub(1) != Some(older.height)
            || newer.previous_block_hash != older.block_hash
        {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Binding,
                "parent-header context is not newest-first contiguous and linked",
            ));
        }
    }
    if block.header.previous_block_hash.bytes_in_serialized_order() != parent.block_hash {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Binding,
            "candidate raw header does not link to the bound parent",
        ));
    }
    Ok(())
}

fn validate_source_spend_domain(input: &OfflinePrimitiveInput) -> Result<(), OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::TransparentScripts;
    if !input.block.transactions.iter().any(|transaction| {
        transaction
            .transparent
            .inputs
            .iter()
            .any(|input| input.previous_output.is_some())
    }) {
        return Ok(());
    }
    let candidate_height = input
        .seed
        .state
        .parent
        .height
        .checked_add(1)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "candidate height overflows u32",
            )
        })?;
    let mut sources = HashMap::with_capacity(
        input
            .seed
            .state
            .utxos
            .len()
            .saturating_add(input.block.transactions.len()),
    );
    for source in &input.seed.state.utxos {
        sources.insert(
            (source.outpoint.txid, source.outpoint.index),
            (source.height, source.from_coinbase),
        );
    }
    for transaction in &input.block.transactions {
        for transparent_input in &transaction.transparent.inputs {
            let Some(outpoint) = &transparent_input.previous_output else {
                continue;
            };
            let Some((height, from_coinbase)) = sources.remove(&(outpoint.txid, outpoint.index))
            else {
                continue;
            };
            if from_coinbase
                && height
                    .checked_add(transparent::MIN_TRANSPARENT_COINBASE_MATURITY)
                    .is_none()
            {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Unsupported,
                    SOURCE_COINBASE_SPEND_DOMAIN_DETAIL,
                ));
            }
        }
        let from_coinbase = transaction.transparent.inputs.len() == 1
            && transaction.transparent.inputs[0].previous_output.is_none();
        for (output_index, _) in transaction.transparent.outputs.iter().enumerate() {
            let output_index = u32::try_from(output_index).map_err(|_| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "transparent output index does not fit u32",
                )
            })?;
            sources.insert(
                (transaction.txid, output_index),
                (candidate_height, from_coinbase),
            );
        }
    }
    Ok(())
}

fn derive_seed_id(
    profile: &OfflineProfileBinding,
    snapshot_digest: Hash32,
    stage: OfflinePrimitiveStage,
) -> Result<Hash32, OfflinePrimitiveError> {
    let profile_id_len = u32::try_from(profile.profile_id.len()).map_err(|_| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Profile,
            "profile identifier length does not fit u32",
        )
    })?;
    let mut hasher = Sha256::new();
    hasher.update(b"zpoon-offline-nu7-seed-id-v2");
    hasher.update(profile_id_len.to_le_bytes());
    hasher.update(profile.profile_id.as_bytes());
    hasher.update(profile.profile_digest);
    hasher.update(snapshot_digest);
    Ok(hasher.finalize().into())
}

enum ResolvedTransparentOutput<'a> {
    Seed(&'a validation_core::offline::types::OfflineSeedUtxoDto),
    Candidate {
        output: &'a validation_core::offline::types::OfflineTransparentOutputDto,
        height: u32,
        from_coinbase: bool,
    },
}

impl<'a> ResolvedTransparentOutput<'a> {
    fn matches(&self, previous: &validation_core::offline::types::OfflinePreviousOutputDto) -> bool {
        match self {
            Self::Seed(source) => {
                source.output == previous.output
                    && source.height == previous.height
                    && source.from_coinbase == previous.from_coinbase
            }
            Self::Candidate {
                output,
                height,
                from_coinbase,
            } => {
                **output == previous.output
                    && *height == previous.height
                    && *from_coinbase == previous.from_coinbase
            }
        }
    }
}

fn validate_transparent_contexts(
    input: &OfflinePrimitiveInput,
    block: &zebra_chain::block::Block,
) -> Result<HashMap<u32, usize>, OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::TransparentScripts;
    let candidate_height = input
        .seed
        .state
        .parent
        .height
        .checked_add(1)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "candidate height overflows u32",
            )
        })?;
    let mut contexts = HashMap::with_capacity(input.transparent_spends.len());
    for (context_position, context) in input.transparent_spends.iter().enumerate() {
        let index = usize::try_from(context.transaction_index).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transparent context index does not fit usize",
            )
        })?;
        if index >= input.block.transactions.len()
            || contexts
                .insert(context.transaction_index, context_position)
                .is_some()
        {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "transparent contexts must have unique in-range transaction indices",
            ));
        }
    }
    let mut sources = HashMap::with_capacity(
        input
            .seed
            .state
            .utxos
            .len()
            .saturating_add(input.block.transactions.len()),
    );
    for source in &input.seed.state.utxos {
        let key = (source.outpoint.txid, source.outpoint.index);
        if sources
            .insert(key, ResolvedTransparentOutput::Seed(source))
            .is_some()
        {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "seed UTXO set contains a duplicate outpoint",
            ));
        }
    }
    let mut transaction_ids = HashSet::with_capacity(input.block.transactions.len());
    for (index, (transaction, dto)) in block
        .transactions
        .iter()
        .zip(&input.block.transactions)
        .enumerate()
    {
        let transaction_index = u32::try_from(index).map_err(|_| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "transaction index does not fit u32",
            )
        })?;
        let txid = transaction.hash().bytes_in_serialized_order();
        if !transaction_ids.insert(txid) {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::PreviousOutput,
                "candidate block contains duplicate transaction identifiers",
            ));
        }
        let inputs = &dto.transparent.inputs;
        if transaction.is_coinbase() {
            if contexts.contains_key(&transaction_index) {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "coinbase transaction must not carry a transparent context",
                ));
            }
        } else if inputs.is_empty() {
            if contexts.contains_key(&transaction_index) {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "transaction without transparent inputs must not carry a context",
                ));
            }
        } else {
            let context_position = contexts.get(&transaction_index).copied().ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "transparent spending transaction has no context",
                )
            })?;
            let context = input
                .transparent_spends
                .get(context_position)
                .ok_or_else(|| {
                    primitive_error(
                        stage,
                        OfflinePrimitiveErrorCode::PreviousOutput,
                        "transparent context position is outside the prepared input",
                    )
                })?;
            if context.previous_outputs.len() != inputs.len() {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::PreviousOutput,
                    "transparent context arity does not match transaction inputs",
                ));
            }
            for (input, previous) in inputs.iter().zip(&context.previous_outputs) {
                let outpoint = input.previous_output.as_ref().ok_or_else(|| {
                    primitive_error(
                        stage,
                        OfflinePrimitiveErrorCode::PreviousOutput,
                        "non-coinbase transaction has a coinbase-form transparent input",
                    )
                })?;
                if previous.outpoint != *outpoint {
                    return Err(primitive_error(
                        stage,
                        OfflinePrimitiveErrorCode::PreviousOutput,
                        "transparent context outpoint is not aligned to the raw transaction input",
                    ));
                }
                let source = sources
                    .remove(&(outpoint.txid, outpoint.index))
                    .ok_or_else(|| {
                        primitive_error(
                            stage,
                            OfflinePrimitiveErrorCode::PreviousOutput,
                            "transparent input has no unconsumed deterministic source",
                        )
                    })?;
                if !source.matches(previous) {
                    return Err(primitive_error(
                        stage,
                        OfflinePrimitiveErrorCode::PreviousOutput,
                        "transparent context output/origin disagrees with deterministic source",
                    ));
                }
            }
        }
        for (output_index, output) in dto.transparent.outputs.iter().enumerate() {
            let output_index = u32::try_from(output_index).map_err(|_| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "transparent output index does not fit u32",
                )
            })?;
            // Zebra has no BIP30-style parent-vacancy rule here. In chain order, an output
            // owned by this candidate takes precedence over a colliding older snapshot point.
            sources.insert(
                (txid, output_index),
                ResolvedTransparentOutput::Candidate {
                    output,
                    height: candidate_height,
                    from_coinbase: transaction.is_coinbase(),
                },
            );
        }
    }
    Ok(contexts)
}

struct TreeAppendReceipt {
    frontier: Vec<u8>,
    leaf_count: u64,
    root: Hash32,
    appended: u32,
}

#[derive(Deserialize, Serialize)]
struct HistoryCache {
    network_kind: NetworkKind,
    size: u32,
    peaks: BTreeMap<u32, Entry>,
    current_height: Height,
}

struct HistoryRoots {
    sapling: zebra_chain::sapling::tree::Root,
    orchard: zebra_chain::orchard::tree::Root,
    ironwood: zebra_chain::orchard::tree::Root,
}

impl HistoryRoots {
    fn new(
        sapling: Hash32,
        orchard: Hash32,
        ironwood: Hash32,
        stage: OfflinePrimitiveStage,
    ) -> Result<Self, OfflinePrimitiveError> {
        Ok(Self {
            sapling: zebra_chain::sapling::tree::Root::try_from(sapling).map_err(|error| {
                primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
            })?,
            orchard: zebra_chain::orchard::tree::Root::try_from(orchard).map_err(|error| {
                primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
            })?,
            ironwood: zebra_chain::orchard::tree::Root::try_from(ironwood).map_err(|error| {
                primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
            })?,
        })
    }

    fn borrow(&self) -> BlockCommitmentTreeRoots<'_> {
        BlockCommitmentTreeRoots {
            sapling: &self.sapling,
            orchard: &self.orchard,
            ironwood: &self.ironwood,
        }
    }
}

fn append_sapling_tree(
    seed_tree: &zebra_chain::sapling::tree::NoteCommitmentTree,
    block: &zebra_chain::block::Block,
) -> Result<TreeAppendReceipt, OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::NoteCommitmentAppend;
    let mut tree = seed_tree.clone();
    let mut appended = 0u32;
    for commitment in block.sapling_note_commitments() {
        tree.append(commitment).map_err(|error| {
            primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
        })?;
        appended = appended.checked_add(1).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Coordinates,
                "Sapling commitment count overflowed",
            )
        })?;
    }
    receipt(tree, appended, stage)
}

fn append_orchard_tree(
    seed_tree: &zebra_chain::orchard::tree::NoteCommitmentTree,
    block: &zebra_chain::block::Block,
    ironwood: bool,
) -> Result<TreeAppendReceipt, OfflinePrimitiveError> {
    let stage = OfflinePrimitiveStage::NoteCommitmentAppend;
    let mut tree = seed_tree.clone();
    let mut appended = 0u32;
    if ironwood {
        for commitment in block.ironwood_note_commitments() {
            tree.append(commitment).map_err(|error| {
                primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
            })?;
            appended = appended.checked_add(1).ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "Ironwood commitment count overflowed",
                )
            })?;
        }
    } else {
        for commitment in block.orchard_note_commitments() {
            tree.append(commitment).map_err(|error| {
                primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string())
            })?;
            appended = appended.checked_add(1).ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Coordinates,
                    "Orchard commitment count overflowed",
                )
            })?;
        }
    }
    receipt(tree, appended, stage)
}

fn decode_note_frontier<T>(
    pool: &validation_core::offline::types::OfflinePoolStateDto,
    stage: OfflinePrimitiveStage,
    pool_name: &str,
) -> Result<T, OfflinePrimitiveError>
where
    T: DeserializeOwned + Serialize + NoteTree,
{
    if pool.note_tree.format != OFFLINE_NOTE_TREE_FRONTIER_FORMAT {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Tree,
            format!("unsupported {pool_name} note-tree frontier format"),
        ));
    }
    crate::frontier::validate(&pool.note_tree.frontier, T::valid_node)
        .map_err(|detail| primitive_error(stage, OfflinePrimitiveErrorCode::Tree, detail))?;
    let tree: T = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .deserialize(&pool.note_tree.frontier)
        .map_err(|error| primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string()))?;
    if encode_note_frontier(&tree, stage)? != pool.note_tree.frontier {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Tree,
            format!("{pool_name} note-tree frontier is not canonical"),
        ));
    }
    let root = match tree.cached_hash() {
        Some(cached) => {
            let actual = tree.recalculated_hash();
            if actual != cached {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::Tree,
                    format!("{pool_name} cached root does not match its frontier"),
                ));
            }
            actual
        }
        None => tree.hash(),
    };
    if tree.count() != pool.note_tree.leaf_count || root != pool.note_tree.root {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Tree,
            format!("{pool_name} note-tree frontier disagrees with its count or root"),
        ));
    }
    Ok(tree)
}

trait NoteTree {
    fn count(&self) -> u64;
    fn hash(&self) -> Hash32;
    fn cached_hash(&self) -> Option<Hash32>;
    fn recalculated_hash(&self) -> Hash32;
    fn valid_node(bytes: Hash32) -> bool;
}

impl NoteTree for zebra_chain::sapling::tree::NoteCommitmentTree {
    fn count(&self) -> u64 {
        zebra_chain::sapling::tree::NoteCommitmentTree::count(self)
    }

    fn hash(&self) -> Hash32 {
        zebra_chain::sapling::tree::NoteCommitmentTree::hash(self)
    }

    fn cached_hash(&self) -> Option<Hash32> {
        self.cached_root().map(Into::into)
    }

    fn recalculated_hash(&self) -> Hash32 {
        self.recalculate_root().into()
    }

    fn valid_node(bytes: Hash32) -> bool {
        bool::from(sapling_crypto::Node::from_bytes(bytes).is_some())
    }
}

impl NoteTree for zebra_chain::orchard::tree::NoteCommitmentTree {
    fn count(&self) -> u64 {
        zebra_chain::orchard::tree::NoteCommitmentTree::count(self)
    }

    fn hash(&self) -> Hash32 {
        zebra_chain::orchard::tree::NoteCommitmentTree::hash(self)
    }

    fn cached_hash(&self) -> Option<Hash32> {
        self.cached_root().map(Into::into)
    }

    fn recalculated_hash(&self) -> Hash32 {
        self.recalculate_root().into()
    }

    fn valid_node(bytes: Hash32) -> bool {
        zebra_chain::orchard::tree::Node::try_from(bytes).is_ok()
    }
}

fn receipt<T: NoteTree + Serialize>(
    tree: T,
    appended: u32,
    stage: OfflinePrimitiveStage,
) -> Result<TreeAppendReceipt, OfflinePrimitiveError> {
    let leaf_count = tree.count();
    let root = tree.hash();
    let frontier = encode_note_frontier(&tree, stage)?;
    Ok(TreeAppendReceipt {
        frontier,
        leaf_count,
        root,
        appended,
    })
}

// Zebra persists the pinned zcash_history 0.6.0 `Entry` as its fixed 326-byte V3 array.
const HISTORY_ENTRY_WIRE_SIZE: usize = 326;
// V3's first CompactSize height follows the fixed V1 commitment, time, target, root, and work data.
const HISTORY_ENTRY_V3_FIXED_METADATA_SIZE: usize = 144;

struct HistoryCacheEra {
    initialization_height: u32,
    resets_on_append: bool,
}

enum HistoryPeakKind {
    Leaf,
    Node { left: u32, right: u32 },
}

struct HistoryPeakMetadata {
    kind: HistoryPeakKind,
    start_height: u64,
    end_height: u64,
    leaf_count: u64,
}

fn decode_history_cache(
    seed: &validation_core::offline::types::OfflineHistorySeedDto,
    parent_height: u32,
    stage: OfflinePrimitiveStage,
) -> Result<NonEmptyHistoryTree, OfflinePrimitiveError> {
    if seed.format != OFFLINE_HISTORY_CACHE_FORMAT || seed.cache.is_empty() {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "missing or unsupported compact history cache",
        ));
    }
    let cache: HistoryCache = decode_bincode(&seed.cache, stage, OfflinePrimitiveErrorCode::History)?;
    if encode_bincode(&cache, stage, OfflinePrimitiveErrorCode::History)? != seed.cache {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache is not canonical",
        ));
    }
    if cache.network_kind != crate::network().kind()
        || cache.size != seed.size
        || Some(u32::from(cache.current_height)) != seed.current_height
        || u32::from(cache.current_height) != parent_height
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache metadata does not bind the supplied seed parent",
        ));
    }
    let era = validate_history_cache_era(&cache, parent_height, stage)?;
    validate_history_cache_layout(&cache, parent_height, &era, stage)?;

    // `NonEmptyHistoryTree::from_cache` validates the remaining serialized `Entry` fields. Its
    // documented panic preconditions (nonzero MMR size with the exact nonempty peak layout) were
    // checked above, including every peak's shape and height range.
    let tree = NonEmptyHistoryTree::from_cache(
        crate::network(),
        cache.size,
        cache.peaks,
        cache.current_height,
    )
    .map_err(|error| primitive_error(stage, OfflinePrimitiveErrorCode::History, error.to_string()))?;
    let expected_root = seed.root.ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "compact history cache has no declared root",
        )
    })?;
    let root: Hash32 = tree.hash().into();
    if root != expected_root {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache recomputed root does not bind the seed",
        ));
    }
    Ok(tree)
}

fn validate_history_cache_layout(
    cache: &HistoryCache,
    parent_height: u32,
    era: &HistoryCacheEra,
    stage: OfflinePrimitiveStage,
) -> Result<(), OfflinePrimitiveError> {
    let leaf_count =
        history_leaf_count_for_parent(parent_height, era.initialization_height, stage)?;
    let expected_size = checked_history_mmr_size(leaf_count).ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache current MMR size exceeds the pinned MMR index domain",
        )
    })?;
    if cache.size != expected_size {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache MMR size does not match its parent-era leaf count",
        ));
    }
    if cache.peaks.is_empty() {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache has no peaks for its nonempty MMR",
        ));
    }

    let mut peaks = cache.peaks.iter();
    let mut leaf_start = 0u64;
    let mut node_start = 0u64;
    let highest = 63u32 - leaf_count.leading_zeros();
    for height in (0..=highest).rev() {
        if leaf_count & (1u64 << height) == 0 {
            continue;
        }
        let peak_leaf_count = 1u64 << height;
        let peak_node_count = peak_leaf_count
            .checked_mul(2)
            .and_then(|count| count.checked_sub(1))
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak node count overflows wide arithmetic",
                )
            })?;
        let peak_position = node_start
            .checked_add(peak_node_count)
            .and_then(|end| end.checked_sub(1))
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak position overflows wide arithmetic",
                )
            })?;
        let expected_start_height = u64::from(era.initialization_height)
            .checked_add(leaf_start)
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak start height overflows wide arithmetic",
                )
            })?;
        let expected_end_height = expected_start_height
            .checked_add(peak_leaf_count)
            .and_then(|end| end.checked_sub(1))
            .ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak end height overflows wide arithmetic",
                )
            })?;
        let (position, entry) = peaks.next().ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache is missing an expected MMR peak",
            )
        })?;
        if u64::from(*position) != peak_position {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache peak positions do not match its parent-era leaf layout",
            ));
        }
        validate_history_peak_entry(
            entry,
            peak_position,
            peak_leaf_count,
            expected_start_height,
            expected_end_height,
            stage,
        )?;
        leaf_start = leaf_start.checked_add(peak_leaf_count).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache leaf layout overflows wide arithmetic",
            )
        })?;
        node_start = node_start.checked_add(peak_node_count).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache node layout overflows wide arithmetic",
            )
        })?;
    }
    if peaks.next().is_some() || leaf_start != leaf_count || node_start != u64::from(cache.size) {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peaks do not match its nonempty MMR size layout",
        ));
    }

    let next_leaf_count = if era.resets_on_append {
        1
    } else {
        leaf_count.checked_add(1).ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache next leaf count overflows wide arithmetic",
            )
        })?
    };
    checked_history_mmr_size(next_leaf_count).ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache cannot append within the pinned MMR index domain",
        )
    })?;
    Ok(())
}

fn history_leaf_count_for_parent(
    parent_height: u32,
    initialization_height: u32,
    stage: OfflinePrimitiveStage,
) -> Result<u64, OfflinePrimitiveError> {
    parent_height
        .checked_sub(initialization_height)
        .and_then(|distance| distance.checked_add(1))
        .map(u64::from)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache parent predates its upgrade reset height",
            )
        })
}

fn checked_history_mmr_size(leaf_count: u64) -> Option<u32> {
    if leaf_count == 0 {
        return None;
    }
    let node_count = leaf_count
        .checked_mul(2)?
        .checked_sub(u64::from(leaf_count.count_ones()))?;
    u32::try_from(node_count).ok()
}

fn validate_history_peak_entry(
    entry: &Entry,
    peak_position: u64,
    peak_leaf_count: u64,
    expected_start_height: u64,
    expected_end_height: u64,
    stage: OfflinePrimitiveStage,
) -> Result<(), OfflinePrimitiveError> {
    let metadata = decode_history_peak_metadata(entry, stage)?;
    if metadata.leaf_count != peak_leaf_count
        || metadata.start_height != expected_start_height
        || metadata.end_height != expected_end_height
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak height range does not match its MMR position",
        ));
    }

    match (metadata.kind, peak_leaf_count) {
        (HistoryPeakKind::Leaf, 1) => Ok(()),
        (HistoryPeakKind::Node { left, right }, count) if count > 1 => {
            let expected_left = peak_position.checked_sub(count).ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak child position underflows wide arithmetic",
                )
            })?;
            let expected_right = peak_position.checked_sub(1).ok_or_else(|| {
                primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak child position underflows wide arithmetic",
                )
            })?;
            if u64::from(left) == expected_left && u64::from(right) == expected_right {
                Ok(())
            } else {
                Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache peak node children do not match its MMR position",
                ))
            }
        }
        _ => Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak entry shape does not match its MMR position",
        )),
    }
}

fn decode_history_peak_metadata(
    entry: &Entry,
    stage: OfflinePrimitiveStage,
) -> Result<HistoryPeakMetadata, OfflinePrimitiveError> {
    let mut bytes = [0u8; HISTORY_ENTRY_WIRE_SIZE];
    let mut writer = Cursor::new(bytes.as_mut_slice());
    bincode::DefaultOptions::new()
        .serialize_into(&mut writer, entry)
        .map_err(|error| {
            primitive_error(stage, OfflinePrimitiveErrorCode::History, error.to_string())
        })?;
    if writer.position() != HISTORY_ENTRY_WIRE_SIZE as u64 {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache entry does not match the pinned V3 wire width",
        ));
    }

    let (kind, node_data_offset): (HistoryPeakKind, usize) = match bytes[0] {
        0 => (
            HistoryPeakKind::Node {
                left: history_entry_u32(&bytes, 1, stage)?,
                right: history_entry_u32(&bytes, 5, stage)?,
            },
            9,
        ),
        1 => (HistoryPeakKind::Leaf, 1),
        _ => {
            return Err(primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache peak entry has an invalid shape tag",
            ))
        }
    };
    let height_offset = node_data_offset
        .checked_add(HISTORY_ENTRY_V3_FIXED_METADATA_SIZE)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache peak metadata offset overflows",
            )
        })?;
    let (start_height, end_offset) = decode_history_compact_size(&bytes, height_offset, stage)?;
    let (end_height, _) = decode_history_compact_size(&bytes, end_offset, stage)?;
    let leaf_count = end_height
        .checked_sub(start_height)
        .and_then(|distance| distance.checked_add(1))
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::History,
                "history cache peak has an invalid height range",
            )
        })?;
    Ok(HistoryPeakMetadata {
        kind,
        start_height,
        end_height,
        leaf_count,
    })
}

fn history_entry_u32(
    bytes: &[u8; HISTORY_ENTRY_WIRE_SIZE],
    offset: usize,
    stage: OfflinePrimitiveStage,
) -> Result<u32, OfflinePrimitiveError> {
    let Some(raw) = bytes.get(offset..offset.saturating_add(4)) else {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak node link is truncated",
        ));
    };
    let Some(raw) = raw.try_into().ok() else {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak node link has an invalid width",
        ));
    };
    Ok(u32::from_le_bytes(raw))
}

fn decode_history_compact_size(
    bytes: &[u8; HISTORY_ENTRY_WIRE_SIZE],
    offset: usize,
    stage: OfflinePrimitiveStage,
) -> Result<(u64, usize), OfflinePrimitiveError> {
    let Some(remaining) = bytes.get(offset..) else {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak height is truncated",
        ));
    };
    let Some((&tag, rest)) = remaining.split_first() else {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache peak height is missing",
        ));
    };
    let (value, width) = match tag {
        0..=252 => (u64::from(tag), 1),
        253 => {
            let Some(raw) = rest.get(..2) else {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is truncated",
                ));
            };
            let value = u64::from(u16::from_le_bytes([raw[0], raw[1]]));
            if value < 253 {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is not canonical",
                ));
            }
            (value, 3)
        }
        254 => {
            let Some(raw) = rest.get(..4) else {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is truncated",
                ));
            };
            let value = u64::from(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]));
            if value <= u64::from(u16::MAX) {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is not canonical",
                ));
            }
            (value, 5)
        }
        255 => {
            let Some(raw) = rest.get(..8) else {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is truncated",
                ));
            };
            let value = u64::from_le_bytes([
                raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
            ]);
            if value <= u64::from(u32::MAX) {
                return Err(primitive_error(
                    stage,
                    OfflinePrimitiveErrorCode::History,
                    "history cache compact height is not canonical",
                ));
            }
            (value, 9)
        }
    };
    Ok((value, offset + width))
}

fn validate_history_cache_era(
    cache: &HistoryCache,
    parent_height: u32,
    stage: OfflinePrimitiveStage,
) -> Result<HistoryCacheEra, OfflinePrimitiveError> {
    let candidate_height = parent_height.checked_add(1).ok_or_else(|| {
        primitive_error(
            stage,
            OfflinePrimitiveErrorCode::History,
            "history cache parent height overflows its candidate height",
        )
    })?;
    let network = crate::network();
    let cache_upgrade = NetworkUpgrade::current(network, cache.current_height);
    let candidate_upgrade = NetworkUpgrade::current(network, Height(candidate_height));
    let nu7_activation = NetworkUpgrade::Nu7
        .activation_height(network)
        .map(u32::from)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Profile,
                "configured offline network has no NU7 activation height",
            )
        })?;
    let regular_nu7_cache =
        cache_upgrade == NetworkUpgrade::Nu7 && candidate_upgrade == NetworkUpgrade::Nu7;
    let activation_predecessor = candidate_height == nu7_activation
        && cache_upgrade == NetworkUpgrade::Nu6_3
        && candidate_upgrade == NetworkUpgrade::Nu7;
    // Valid pre-activation context must reach Lean's unsupported-candidate
    // boundary, rather than being mislabeled a malformed NU7 seed.
    let pre_activation_context = candidate_height < nu7_activation
        && cache_upgrade == NetworkUpgrade::Nu6_3
        && candidate_upgrade == NetworkUpgrade::Nu6_3;
    if !(regular_nu7_cache || activation_predecessor || pre_activation_context) {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Profile,
            "history cache era is outside the configured NU6.3/NU7 context domain",
        ));
    }

    // Zebra recreates a `NonEmptyHistoryTree` with `from_block` whenever the upgrade changes, so
    // the first leaf in a cached tree is its current upgrade's activation block.
    let initialization_height = cache_upgrade
        .activation_height(network)
        .map(u32::from)
        .ok_or_else(|| {
            primitive_error(
                stage,
                OfflinePrimitiveErrorCode::Profile,
                "history cache upgrade has no configured reset height",
            )
        })?;
    Ok(HistoryCacheEra {
        initialization_height,
        resets_on_append: activation_predecessor,
    })
}

fn encode_history_cache(
    tree: &NonEmptyHistoryTree,
    stage: OfflinePrimitiveStage,
) -> Result<Vec<u8>, OfflinePrimitiveError> {
    encode_bincode(
        &HistoryCache {
            network_kind: tree.network().kind(),
            size: tree.size(),
            peaks: tree.peaks().clone(),
            current_height: tree.current_height(),
        },
        stage,
        OfflinePrimitiveErrorCode::History,
    )
}

fn decode_bincode<T>(
    bytes: &[u8],
    stage: OfflinePrimitiveStage,
    code: OfflinePrimitiveErrorCode,
) -> Result<T, OfflinePrimitiveError>
where
    T: DeserializeOwned,
{
    bincode::DefaultOptions::new()
        .deserialize(bytes)
        .map_err(|error| primitive_error(stage, code, error.to_string()))
}

fn encode_bincode<T>(
    value: &T,
    stage: OfflinePrimitiveStage,
    code: OfflinePrimitiveErrorCode,
) -> Result<Vec<u8>, OfflinePrimitiveError>
where
    T: Serialize,
{
    bincode::DefaultOptions::new()
        .serialize(value)
        .map_err(|error| primitive_error(stage, code, error.to_string()))
}

fn encode_note_frontier<T: Serialize>(
    value: &T,
    stage: OfflinePrimitiveStage,
) -> Result<Vec<u8>, OfflinePrimitiveError> {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .serialize(value)
        .map_err(|error| primitive_error(stage, OfflinePrimitiveErrorCode::Tree, error.to_string()))
}

fn nu7_orchard_verifying_key() -> &'static orchard::circuit::VerifyingKey {
    static KEY: LazyLock<orchard::circuit::VerifyingKey> = LazyLock::new(|| {
        orchard::circuit::VerifyingKey::build(orchard::circuit::OrchardCircuitVersion::PostNu6_3)
    });
    &KEY
}

fn require_block_coordinate(
    binding: &OfflinePrimitiveBinding,
    pool: OfflinePool,
    stage: OfflinePrimitiveStage,
) -> Result<(), OfflinePrimitiveError> {
    if binding.coordinate.transaction_index.is_some()
        || binding.coordinate.input_index.is_some()
        || binding.coordinate.pool != Some(pool)
        || binding.raw_transaction_sha256.is_some()
    {
        return Err(primitive_error(
            stage,
            OfflinePrimitiveErrorCode::Coordinates,
            "block primitive has transaction data or the wrong pool coordinate",
        ));
    }
    Ok(())
}

fn stage(kind: OfflinePrimitiveKind) -> OfflinePrimitiveStage {
    match kind {
        OfflinePrimitiveKind::HeaderHash => OfflinePrimitiveStage::HeaderHash,
        OfflinePrimitiveKind::Equihash => OfflinePrimitiveStage::Equihash,
        OfflinePrimitiveKind::TransactionDigests => OfflinePrimitiveStage::TransactionDigests,
        OfflinePrimitiveKind::TransactionMerkleRoot => OfflinePrimitiveStage::TransactionMerkleRoot,
        OfflinePrimitiveKind::TransparentScriptsAndSigops => OfflinePrimitiveStage::TransparentScripts,
        OfflinePrimitiveKind::SaplingBundle => OfflinePrimitiveStage::SaplingProofsAndSignatures,
        OfflinePrimitiveKind::ActionBundle {
            pool: OfflineShieldedPool::Orchard,
        } => OfflinePrimitiveStage::OrchardProofAndSignatures,
        OfflinePrimitiveKind::ActionBundle {
            pool: OfflineShieldedPool::Ironwood,
        } => OfflinePrimitiveStage::IronwoodProofAndSignatures,
        OfflinePrimitiveKind::ActionBundle {
            pool: OfflineShieldedPool::Sapling,
        } => OfflinePrimitiveStage::OrchardProofAndSignatures,
        OfflinePrimitiveKind::CoinbaseRecovery => OfflinePrimitiveStage::CoinbaseRecovery,
        OfflinePrimitiveKind::NoteCommitmentAppend { .. } => OfflinePrimitiveStage::NoteCommitmentAppend,
        OfflinePrimitiveKind::HistoryAppend => OfflinePrimitiveStage::HistoryAppend,
        OfflinePrimitiveKind::AuthDataRoot => OfflinePrimitiveStage::AuthDataRoot,
        OfflinePrimitiveKind::BlockCommitment => OfflinePrimitiveStage::BlockCommitment,
    }
}

fn coverage(
    stage: OfflinePrimitiveStage,
    required: u32,
    pool: Option<OfflinePool>,
    transaction_index: Option<u32>,
    input_indices: Vec<u32>,
) -> OfflineCoverage {
    OfflineCoverage {
        stages: vec![stage],
        required,
        completed: required,
        pool,
        transaction_index,
        input_indices,
    }
}

fn coverage_many(
    stages: Vec<OfflinePrimitiveStage>,
    required: u32,
    pool: Option<OfflinePool>,
    transaction_index: Option<u32>,
    input_indices: Vec<u32>,
) -> OfflineCoverage {
    OfflineCoverage {
        stages,
        required,
        completed: required,
        pool,
        transaction_index,
        input_indices,
    }
}

fn result(
    request: &OfflinePrimitiveRequest,
    coverage: OfflineCoverage,
    output: OfflinePrimitiveOutput,
) -> OfflinePrimitiveResult {
    OfflinePrimitiveResult {
        binding: request.binding.clone(),
        coverage,
        output,
    }
}

fn primitive_error(
    stage: OfflinePrimitiveStage,
    code: OfflinePrimitiveErrorCode,
    detail: impl Into<String>,
) -> OfflinePrimitiveError {
    OfflinePrimitiveError::new(stage, code, detail)
}

#[cfg(test)]
mod history_cache_tests {
    use super::checked_history_mmr_size;

    #[test]
    fn history_mmr_size_rejects_next_append_overflow() {
        let maximum_leaf_count = 1u64 << 31;
        assert_eq!(checked_history_mmr_size(maximum_leaf_count), Some(u32::MAX));
        assert_eq!(checked_history_mmr_size(maximum_leaf_count + 1), None);
    }
}
