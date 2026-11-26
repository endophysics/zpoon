//! Genuine offline full-block fixture construction.
//!
//! The reusable prefix is deliberately marked as an unvalidated checkpoint
//! bootstrap. Every candidate block is independently assembled from canonical
//! transactions, solved with the real Equihash 200,9 solver, and later admitted
//! only through [`crate::reference::NativeReference`]'s full Commit path.

use std::{
    collections::BTreeMap,
    convert::Infallible,
    sync::{Arc, LazyLock, Mutex},
};

use chrono::{DateTime, TimeZone, Utc};
use incrementalmerkletree::{frontier::CommitmentTree, witness::IncrementalWitness};
use rand::{rngs::StdRng, SeedableRng};
use sapling_crypto::{
    note_encryption::{try_sapling_note_decryption, Zip212Enforcement},
    Node as SaplingNode,
};
use serde::Serialize;
use thiserror::Error;
use zcash_note_encryption::try_note_decryption;
use zcash_primitives::transaction::{
    builder::{BuildConfig, Builder, BundlePadding},
    fees::fixed::FeeRule,
    TxVersion,
};
use zcash_protocol::{consensus::BlockHeight, memo::MemoBytes, value::Zatoshis};
use zcash_script::script::{Code, FromChain};
use zcash_transparent::{
    address::TransparentAddress,
    builder::TransparentSigningSet,
    bundle::{OutPoint, TxOut},
    keys::{AccountPrivKey, NonHardenedChildIndex},
};
use zebra_chain::{
    amount::{Amount, NonNegative, MAX_MONEY},
    block::{
        Block, ChainHistoryBlockTxAuthCommitmentHash, ChainHistoryMmrRootHash, Hash, Header,
        Height, CHAIN_HISTORY_ACTIVATION_RESERVED,
    },
    history_tree::HistoryTree,
    parameters::{
        subsidy::{
            block_subsidy_with_parent_pools, miner_subsidy, nsm_fee_contribution,
            nsm_value_balance_change,
        },
        NetworkUpgrade,
    },
    primitives::zcash_history::BlockCommitmentTreeRoots,
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::Transaction,
    value_balance::ValueBalance,
    work::{difficulty::CompactDifficulty, equihash::Solution},
};
use zip32::AccountId;

use crate::{
    profile,
    reference::{parse_block, NativeReference, ReferenceError, SeedPrefix, SourceCandidateContext},
};

/// The qualification population to which a fixture belongs.
///
/// Named fixtures are retained target-specific full-Commit cases. Boundary
/// fixtures are independently retained contextual observations, generated
/// fixtures are consumer-selected dynamic cases, and setup fixtures are fixed
/// qualification prerequisites outside the generated budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixtureScope {
    NamedFixture,
    BoundaryMatrix,
    Generated,
    Continuation,
    Setup,
}

/// Source context selected before a genuine candidate is assembled.
///
/// The candidate height is never inferred from a fixture name. `time_offset`
/// is applied to Zebra's source-derived template time only after the exact
/// parent context has been bootstrapped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CandidateFixtureContext {
    pub candidate_height: u32,
    pub domain: u8,
    pub time_offset_seconds: i64,
}

impl CandidateFixtureContext {
    /// Uses Zebra's source-derived candidate time unchanged.
    pub const fn source_time(candidate_height: u32, domain: u8) -> Self {
        Self {
            candidate_height,
            domain,
            time_offset_seconds: 0,
        }
    }
}

/// A retained full-PoW contextual case and the exact offline clock input it needs.
///
/// `source_target_bits` is always read from Zebra's bootstrapped `ChainInfo`,
/// never selected by the fixture plan. The parent qualifier must send
/// `received_at` to offline and run the fixture through its ordinary native/source
/// full-Commit observation path.
#[derive(Clone, Debug)]
pub struct ContextualFixtureRow {
    /// The contextual rule family this row reaches.
    pub family: &'static str,
    /// The independently mined canonical candidate and its trusted prefix.
    pub fixture: FullBlockFixture,
    /// Exact `received_at` Unix seconds for the offline invocation.
    pub received_at: u64,
    /// The accepted row which proves the negative row's healthy baseline.
    pub healthy_baseline: Option<&'static str>,
    /// The source-derived compact target encoded in the candidate header.
    pub source_target_bits: u32,
}

/// Direct source arithmetic that is intentionally outside full-offline admission.
///
/// These rows cover profile constants whose Testnet activation heights require
/// hundreds of thousands of contiguous checkpoint ancestors. They are not
/// fixtures, never carry a `FullBlockFixture`, and must never be counted as
/// full-PoW or full-Commit observations.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ContextArithmeticOperation {
    MinimumDifficulty,
    TimeAccepted,
    Subsidy,
}
/// How the direct probe materializes its parent vector.
///
/// These plans are limited to pure arithmetic functions and do not establish
/// `ParentContextComplete` or any admission result.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ContextArithmeticParentPlan {
    Empty,
    NewestOnly,
    UniformMedian11,
}
/// Required comparison between the actual source and pure-Lean results.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ContextArithmeticRelation {
    EqualResults,
    SourceActivationAndLeanBoundary,
}

/// Actual source result retained for a direct arithmetic probe.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", tag = "kind")]
pub enum ContextArithmeticValue {
    Boolean {
        value: bool,
    },
    SubsidyAndNsm {
        block_subsidy_zat: u64,
        nsm_fee_contribution_zat: u64,
        nsm_after_zat: i64,
    },
}

/// A direct source arithmetic observation and its stated pure-Lean relation.
///
/// The parent qualification bridge sends the stated scalar arguments to
/// protected offline model functions over its bounded `WorkerSession`; it retains
/// the request, response, source result, and the relation specified by the
/// observation. For maximum-MTP rows, source activation and offline time acceptance
/// are complementary parts of that relation, not equal Boolean APIs.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ContextArithmeticObservation {
    /// Stable observation identifier.
    pub name: &'static str,
    /// The direct, non-admission operation being observed.
    pub operation: ContextArithmeticOperation,
    /// Pinned Zebra API that produced `source_value`.
    pub source_api: &'static str,
    /// Pure offline function the parent bridge must execute.
    pub lean_function: &'static str,
    /// Required relation between `source_value` and the pure-Lean result.
    pub relation: ContextArithmeticRelation,
    /// Candidate height supplied to both implementations.
    pub candidate_height: u32,
    /// Candidate header time supplied to both implementations.
    pub candidate_time: u32,
    /// Newest parent header time supplied to both implementations.
    pub previous_time: u32,
    /// Exact synthetic parent-vector shape required by the probe.
    pub parent_plan: ContextArithmeticParentPlan,
    /// Source rule threshold in seconds when this operation has one.
    pub source_threshold_seconds: Option<i64>,
    /// Required result from the stated pure Lean Boolean function, when applicable.
    pub expected_lean_boolean: Option<bool>,
    /// offline received-at time for `TimeAccepted`; zero when unused.
    pub received_at: u64,
    /// Parent NSM balance supplied to subsidy arithmetic.
    pub parent_nsm_value_balance_zat: u64,
    /// Total block miner fees supplied to subsidy arithmetic.
    pub miner_fees_zat: u64,
    /// Result returned by the actual pinned source API.
    pub source_value: ContextArithmeticValue,
}

/// Full-PoW contextual rows plus explicitly non-admission arithmetic probes.
#[derive(Clone, Debug)]
pub struct ContextualFixtureMatrix {
    /// Candidates to observe through full native/offline/source validation.
    pub full_pow_rows: Vec<ContextualFixtureRow>,
    /// Direct source/Lean arithmetic comparisons outside full admission.
    pub arithmetic_observations: Vec<ContextArithmeticObservation>,
}

impl ContextualFixtureMatrix {
    /// Iterates the retained candidates without exposing arithmetic probes as fixtures.
    pub fn fixtures(&self) -> impl ExactSizeIterator<Item = &FullBlockFixture> {
        self.full_pow_rows.iter().map(|row| &row.fixture)
    }
}

/// The expected result of the native qualification path.
///
/// This is intentionally distinct from source full-Commit expectation because
/// candidate 99 is a genuine pre-NU7 source block but outside offline's advertised
/// NU7 candidate domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixtureExpectation {
    /// Full semantic and contextual admission must succeed.
    Accept,
    /// The candidate must be rejected by the named real validation target.
    Reject(&'static str),
    /// The candidate is outside the offline selected profile or era.
    Unsupported(&'static str),
}

/// One complete raw candidate and its explicit state bootstrap.
#[derive(Clone, Debug)]
pub struct FullBlockFixture {
    /// Stable fixture identifier.
    pub name: &'static str,
    /// The immutable profile identifier used to construct this fixture.
    pub profile_id: &'static str,
    /// Qualification population. Setup cases are not generated-campaign
    /// accounting.
    pub scope: FixtureScope,
    /// Candidate context selected before building the raw block.
    pub context: CandidateFixtureContext,
    /// Prefix provenance and canonical raw ancestor blocks.
    pub seed: SeedPrefix,
    /// Canonical original candidate block bytes.
    pub raw_block: Vec<u8>,
    /// Expected outcome when sent through the native offline qualification path.
    pub expectation: FixtureExpectation,
    /// Expected result of a genuine Zebra full-Commit observation.
    pub source_expectation: FixtureExpectation,
}

impl FullBlockFixture {
    /// Exports the exact declared-trusted Zebra state snapshot represented by
    /// this fixture's raw prefix for Lean/native comparison.
    pub async fn export_seed(
        &self,
    ) -> Result<validation_core::offline::types::OfflineSeedDto, ReferenceError> {
        crate::NativeReference::new(self.seed.clone())
            .export_seed()
            .await
    }
}

/// The complete positive and targeted-invalid offline full-block fixture set.
#[derive(Clone, Debug)]
pub struct FixtureSuite {
    /// A solved NU7 block with a real transparent coinbase payout.
    pub transparent: FullBlockFixture,
    /// A solved NU7 block that spends a mature, prefix-originating P2SH UTXO
    /// using an authenticated 1-of-1 multisig redeem script.
    pub transparent_p2sh_spend: FullBlockFixture,
    /// A fully re-mined P2SH candidate with only its script signature altered.
    pub invalid_transparent_p2sh_script: FullBlockFixture,
    /// A solved NU7 V6 block containing genuine Sapling, Orchard, and Ironwood
    /// spends, proofs, and authorizing signatures.
    pub sapling_orchard_ironwood: FullBlockFixture,
    /// A solved NU7 V5 path with genuine Sapling and legacy-Orchard data, and
    /// no Ironwood bundle.
    pub sapling_orchard_v5: FullBlockFixture,
    /// A fully re-mined V5 candidate with only its Orchard proof altered.
    pub invalid_v5_orchard_proof: FullBlockFixture,
    /// A coinbase with zero-OVK recoverable Sapling and Ironwood outputs.
    pub shielded_coinbase_sapling_ironwood: FullBlockFixture,
    /// A re-mined shielded coinbase whose ciphertext no longer recovers under
    /// the required zero outgoing viewing key.
    pub invalid_shielded_coinbase_recovery: FullBlockFixture,
    /// A re-mined candidate with only the Sapling spend proof altered.
    pub invalid_sapling_spend_proof: FullBlockFixture,
    /// A re-mined candidate with only the Sapling spend authorization signature altered.
    pub invalid_sapling_spend_authorizing_signature: FullBlockFixture,
    /// A re-mined candidate with only the Orchard proof altered.
    pub invalid_orchard_proof: FullBlockFixture,
    /// A re-mined candidate with only the Orchard action authorization signature altered.
    pub invalid_orchard_spend_authorizing_signature: FullBlockFixture,
    /// A re-mined candidate with only the Ironwood proof altered.
    pub invalid_ironwood_proof: FullBlockFixture,
    /// A re-mined candidate with only the Ironwood action authorization signature altered.
    pub invalid_ironwood_spend_authorizing_signature: FullBlockFixture,
    /// A cryptographically genuine Sapling spend that names an unpersisted anchor.
    pub invalid_sapling_anchor: FullBlockFixture,
    /// A cryptographically genuine Orchard spend that names an unpersisted anchor.
    pub invalid_orchard_anchor: FullBlockFixture,
    /// A cryptographically genuine Ironwood spend that names an unpersisted anchor.
    pub invalid_ironwood_anchor: FullBlockFixture,
    /// Two genuine Sapling spends of the same prefix note in one candidate.
    pub duplicate_sapling_nullifier: FullBlockFixture,
    /// Two genuine Orchard spends of the same prefix note in one candidate.
    pub duplicate_orchard_nullifier: FullBlockFixture,
    /// Two genuine Ironwood spends of the same prefix note in one candidate.
    pub duplicate_ironwood_nullifier: FullBlockFixture,
    /// A difficulty-valid header whose Equihash solution was intentionally
    /// replaced with a proposal solution.
    pub invalid_equihash: FullBlockFixture,
    /// A fully re-mined block whose final Ironwood binding signature is altered.
    pub invalid_ironwood_binding_signature: FullBlockFixture,
    /// A fully re-mined block with only the chain-history/auth commitment altered.
    pub invalid_chain_history_commitment: FullBlockFixture,
    /// A genuine NU6.3 candidate which is deliberately outside offline's NU7
    /// candidate domain. Its source full-Commit still has to succeed.
    pub outside_nu7_99: FullBlockFixture,
    /// The first supported NU7 candidate, built from an actual height-99
    /// predecessor history cache.
    pub activation_100: FullBlockFixture,
}

/// Builds genuine, deterministic-in-shape raw fixtures using local upstream
/// proving parameters and the actual Equihash solver.
#[derive(Clone, Debug, Default)]
pub struct FixtureFactory;

/// Construction failures; no error is reclassified as a valid fixture.
#[derive(Debug, Error)]
pub enum FixtureError {
    /// Fixed profile initialization failed.
    #[error(transparent)]
    Profile(#[from] profile::ProfileError),
    /// Zebra could not parse or canonically serialize locally constructed data.
    #[error(transparent)]
    Reference(#[from] ReferenceError),
    /// A locally serialized transaction failed canonical SDK decoding.
    #[error("SDK transaction decoding failed: {0}")]
    Deserialize(#[from] zebra_chain::serialization::SerializationError),
    /// A transaction or block serialization failed.
    #[error("serialization failed: {0}")]
    Serialize(#[source] std::io::Error),
    /// The offline subsidy calculation rejected the local candidate height.
    #[error("subsidy construction failed: {0}")]
    Subsidy(String),
    /// The upstream transaction builder rejected a requested genuine component.
    #[error("transaction construction failed: {0}")]
    Transaction(String),
    /// A deterministic fixture key was not a valid spending key.
    #[error("deterministic fixture spending key is invalid")]
    InvalidFixtureKey,
    /// The real Equihash solver was cancelled before producing a solution.
    #[error("Equihash solver was cancelled")]
    SolverCancelled,
    /// No difficulty-valid nonce was available while making an invalid-Equihash
    /// control that still crosses the difficulty filter.
    #[error("difficulty nonce space exhausted")]
    DifficultyNonceExhausted,
    /// None of the binding-signature bytes could be changed while preserving a
    /// canonical transaction encoding.
    #[error("could not construct canonical corrupted Ironwood binding signature")]
    BindingSignatureMutation,
    /// An internal fixture construction invariant failed.
    #[error("fixture construction invariant failed: {0}")]
    Invariant(String),
}

#[derive(Clone)]
struct PreparedPrefix {
    seed: SeedPrefix,
    mature_p2sh_coinbase: Option<Arc<Transaction>>,
    shielded_funding: Option<ShieldedFunding>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum PrefixContents {
    Transparent,
    P2sh,
    NamedSuite,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum AncestorPlan {
    SourceTemplate,
    RegularNu7,
    CompactRounding,
    NegativeDamping,
    UpperTimespanClamp,
}

#[derive(Clone, Copy)]
enum ContextualCandidateTime {
    Source,
    SourcePlusThreeHours,
    MedianPlusOne,
    MedianEquality,
}

static TRANSPARENT_PREFIX_CACHE: LazyLock<Mutex<BTreeMap<u32, PreparedPrefix>>> =
    LazyLock::new(|| Mutex::new(BTreeMap::new()));

#[derive(Clone)]
struct ShieldedFunding {
    transaction: Arc<Transaction>,
    sapling_key: sapling_crypto::zip32::ExtendedSpendingKey,
    sapling_note: sapling_crypto::Note,
    sapling_path: sapling_crypto::MerklePath,
    sapling_anchor: sapling_crypto::Anchor,
    sapling_value: Zatoshis,
    orchard_key: orchard::keys::SpendingKey,
    orchard_note: orchard::Note,
    orchard_path: orchard::tree::MerklePath,
    orchard_anchor: orchard::Anchor,
    orchard_value: Zatoshis,
    ironwood_note: orchard::Note,
    ironwood_path: orchard::tree::MerklePath,
    ironwood_anchor: orchard::Anchor,
    ironwood_value: Zatoshis,
    total: Zatoshis,
}

#[derive(Clone, Copy)]
enum ShieldedPool {
    Sapling,
    Orchard,
    Ironwood,
}

#[derive(Clone, Copy)]
enum WitnessKind {
    Existing,
    Unpersisted,
}

#[derive(Clone, Copy)]
enum ModernMutation {
    SaplingProof,
    SaplingSpendAuthorization,
    OrchardProof,
    OrchardSpendAuthorization,
    IronwoodProof,
    IronwoodSpendAuthorization,
}

impl FixtureFactory {
    /// Builds one genuine transparent candidate at the requested height.
    ///
    /// The complete predecessor sequence is an explicit trusted checkpoint
    /// bootstrap, while the returned candidate is independently assembled,
    /// Equihash-mined, and intended for a later full-Commit observation.
    pub async fn build_transparent_with_context(
        name: &'static str,
        scope: FixtureScope,
        context: CandidateFixtureContext,
        expectation: FixtureExpectation,
        source_expectation: FixtureExpectation,
    ) -> Result<FullBlockFixture, FixtureError> {
        let parent_height = context.candidate_height.checked_sub(1).ok_or_else(|| {
            FixtureError::Invariant("a candidate fixture must have a parent height".into())
        })?;
        let prefix = build_transparent_prefix_to(Height(parent_height))?;
        let source_context = NativeReference::new(prefix.seed.clone())
            .source_candidate_context()
            .await?;
        if source_context.candidate_height.0 != context.candidate_height {
            return Err(FixtureError::Invariant(format!(
                "source candidate height {} differs from requested height {}",
                source_context.candidate_height.0, context.candidate_height
            )));
        }
        let time = source_context
            .time
            .checked_add_signed(chrono::Duration::seconds(context.time_offset_seconds))
            .ok_or_else(|| FixtureError::Invariant("candidate time offset overflowed".into()))?;
        let block = make_candidate(
            source_context.parent_hash,
            source_context.parent_history_root,
            source_context.expected_difficulty,
            vec![coinbase_transaction(
                source_context.candidate_height,
                context.domain,
                source_context.parent_pools,
            )?],
            time,
        )?;
        Ok(fixture_with_context(
            name,
            scope,
            context,
            prefix.seed,
            serialize_block(&block)?,
            expectation,
            source_expectation,
        ))
    }

    /// Builds a difficulty-filtered candidate with an invalid Equihash
    /// solution. The header otherwise remains genuine and its nonce is found
    /// by Zebra's real difficulty checker.
    pub async fn build_invalid_equihash_with_context(
        name: &'static str,
        scope: FixtureScope,
        context: CandidateFixtureContext,
    ) -> Result<FullBlockFixture, FixtureError> {
        let baseline = Self::build_transparent_with_context(
            name,
            scope,
            context,
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?;
        let raw_block = serialize_block(&invalid_equihash_control(&baseline.raw_block)?)?;
        Ok(fixture_with_context(
            name,
            scope,
            context,
            baseline.seed,
            raw_block,
            FixtureExpectation::Reject("equihash_solution_is_valid"),
            FixtureExpectation::Reject("equihash_solution_is_valid"),
        ))
    }

    /// Builds an invalid compact-target control while keeping a newly solved
    /// Equihash solution over the mutated header.
    ///
    /// `invalid_bits` is written through canonical block bytes and parsed back
    /// through Zebra; this never uses an unsafe SDK constructor. Callers must
    /// retain an independently observed accepted baseline for the same context.
    pub async fn build_invalid_compact_target_with_context(
        name: &'static str,
        scope: FixtureScope,
        context: CandidateFixtureContext,
        invalid_bits: u32,
    ) -> Result<FullBlockFixture, FixtureError> {
        let baseline = Self::build_transparent_with_context(
            name,
            scope,
            context,
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?;
        let raw_block = serialize_block(&invalid_compact_target_control(
            &baseline.raw_block,
            invalid_bits,
        )?)?;
        Ok(fixture_with_context(
            name,
            scope,
            context,
            baseline.seed,
            raw_block,
            FixtureExpectation::Reject("compact_target_validity"),
            FixtureExpectation::Reject("header_difficulty"),
        ))
    }

    /// Builds the next genuine transparent candidate only after the supplied
    /// predecessor itself completed Zebra full Commit.
    pub async fn build_transparent_continuation(
        predecessor: &FullBlockFixture,
        name: &'static str,
        domain: u8,
    ) -> Result<FullBlockFixture, FixtureError> {
        match NativeReference::new(predecessor.seed.clone())
            .validate_candidate(&predecessor.raw_block)
            .await?
        {
            crate::reference::CandidateOutcome::Accepted(_) => {}
            crate::reference::CandidateOutcome::Rejected { .. } => {
                return Err(FixtureError::Invariant(
                    "continuation predecessor was not source accepted".into(),
                ));
            }
        }
        let mut raw_blocks = predecessor.seed.raw_blocks().to_vec();
        raw_blocks.push(predecessor.raw_block.clone());
        let seed = SeedPrefix::unvalidated_checkpoint_bootstrap(raw_blocks);
        let source_context = NativeReference::new(seed.clone())
            .source_candidate_context()
            .await?;
        let context =
            CandidateFixtureContext::source_time(source_context.candidate_height.0, domain);
        let block = make_candidate(
            source_context.parent_hash,
            source_context.parent_history_root,
            source_context.expected_difficulty,
            vec![coinbase_transaction(
                source_context.candidate_height,
                domain,
                source_context.parent_pools,
            )?],
            source_context.time,
        )?;
        Ok(fixture_with_context(
            name,
            FixtureScope::Continuation,
            context,
            seed,
            serialize_block(&block)?,
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        ))
    }

    /// Builds the retained contextual qualification matrix.
    ///
    /// Every `full_pow_rows` candidate has a source-derived target, recomputed
    /// chain-history commitment, and newly solved Equihash header. The distinct
    /// arithmetic observations cover Testnet constants that cannot be represented
    /// by a retained contiguous raw-prefix fixture without hundreds of thousands
    /// of trusted checkpoint ancestors.
    pub async fn build_contextual_matrix() -> Result<ContextualFixtureMatrix, FixtureError> {
        let mut full_pow_rows = Vec::with_capacity(19);
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-nu63-99-outside-domain",
                "activation_outside_domain",
                ContextualHeaderPlan {
                    candidate_height: 99,
                    domain: 0x71,
                    ancestors: AncestorPlan::SourceTemplate,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Unsupported("outside_offline_domain"),
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-nu7-activation-100",
                "activation_nsm_initialization",
                ContextualHeaderPlan {
                    candidate_height: 100,
                    domain: 0x72,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-short-ordinary-mean-101",
                "difficulty_short_history",
                ContextualHeaderPlan {
                    candidate_height: 101,
                    domain: 0x73,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-first-ordinary-mean-103",
                "difficulty_first_ordinary_mean",
                ContextualHeaderPlan {
                    candidate_height: 103,
                    domain: 0x74,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        let full_ordinary = build_contextual_transparent_row(
            "context-full-ordinary-mean-113",
            "difficulty_full_ordinary_mean",
            ContextualHeaderPlan {
                candidate_height: 113,
                domain: 0x75,
                ancestors: AncestorPlan::RegularNu7,
                candidate_time: ContextualCandidateTime::Source,
            },
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
            None,
            false,
        )
        .await?;
        full_pow_rows.push(full_ordinary.clone());
        full_pow_rows.push(invalid_compact_target_row(
            &full_ordinary,
            "context-invalid-zero-compact-target-113",
            "invalid_compact_zero_with_genuine_equihash",
            "compact_target_zero",
            0,
        )?);
        full_pow_rows.push(invalid_compact_target_row(
            &full_ordinary,
            "context-invalid-negative-compact-target-113",
            "invalid_compact_negative_with_genuine_equihash",
            "compact_target_negative",
            0x1f80_0001,
        )?);
        full_pow_rows.push(invalid_compact_target_row(
            &full_ordinary,
            "context-invalid-overflow-compact-target-113",
            "invalid_compact_overflow_with_genuine_equihash",
            "compact_target_overflow",
            0x2300_0001,
        )?);
        full_pow_rows.push(invalid_compact_target_row(
            &full_ordinary,
            "context-invalid-unrepresentable-work-113",
            "unrepresentable_target_work_with_genuine_equihash",
            "compact_target_unrepresentable_work",
            0x0101_0000,
        )?);
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-compact-rounding-113",
                "difficulty_compact_rounding",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x76,
                    ancestors: AncestorPlan::CompactRounding,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-negative-damping-113",
                "difficulty_negative_damping_lower_clamp",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x77,
                    ancestors: AncestorPlan::NegativeDamping,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-upper-timespan-clamp-113",
                "difficulty_upper_timespan_clamp",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x78,
                    ancestors: AncestorPlan::UpperTimespanClamp,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-median-plus-one-113",
                "time_median_plus_one",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x79,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::MedianPlusOne,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-median-equality-113",
                "time_median_equality",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x7a,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::MedianEquality,
                },
                FixtureExpectation::Reject("header_time_median_equality"),
                FixtureExpectation::Reject("header_time"),
                Some("context-median-plus-one-113"),
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-received-at-baseline-113",
                "time_received_at_baseline",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x7b,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-received-at-plus-two-hours-one-113",
                "time_received_at_future_limit",
                ContextualHeaderPlan {
                    candidate_height: 113,
                    domain: 0x7c,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::SourcePlusThreeHours,
                },
                FixtureExpectation::Reject("received_at_future_limit"),
                FixtureExpectation::Reject("header_time"),
                Some("context-received-at-baseline-113"),
                true,
            )
            .await?,
        );
        full_pow_rows.push(build_fee_rounding_row().await?);
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-halving-before-660",
                "subsidy_halving_before_boundary",
                ContextualHeaderPlan {
                    candidate_height: 660,
                    domain: 0x7d,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );
        full_pow_rows.push(
            build_contextual_transparent_row(
                "context-halving-at-661",
                "subsidy_halving_boundary",
                ContextualHeaderPlan {
                    candidate_height: 661,
                    domain: 0x7e,
                    ancestors: AncestorPlan::RegularNu7,
                    candidate_time: ContextualCandidateTime::Source,
                },
                FixtureExpectation::Accept,
                FixtureExpectation::Accept,
                None,
                false,
            )
            .await?,
        );

        Ok(ContextualFixtureMatrix {
            full_pow_rows,
            arithmetic_observations: contextual_arithmetic_observations()?,
        })
    }

    /// Builds the full fixture set from the actual bootstrapped Zebra tip.
    ///
    /// The reusable prefix is trusted checkpoint input only. Its parent pools,
    /// candidate time, history root, and difficulty are then read from Zebra's
    /// source state before every separately solved candidate is assembled.
    pub async fn build() -> Result<FixtureSuite, FixtureError> {
        let outside_nu7_99 = Self::build_transparent_with_context(
            "nu63-candidate-99-outside-offline-domain",
            FixtureScope::BoundaryMatrix,
            CandidateFixtureContext::source_time(99, 0x09),
            FixtureExpectation::Unsupported("nu7_candidate_domain"),
            FixtureExpectation::Accept,
        )
        .await?;
        let activation_100 = Self::build_transparent_with_context(
            "nu7-activation-100-full-pow",
            FixtureScope::BoundaryMatrix,
            CandidateFixtureContext::source_time(100, 0x10),
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        )
        .await?;
        let prefix = build_prefix()?;
        let context = NativeReference::new(prefix.seed.clone())
            .source_candidate_context()
            .await?;
        if context.candidate_height != Height(101) {
            return Err(FixtureError::Invariant(format!(
                "offline prefix source tip produced candidate height {:?}, expected Height(101)",
                context.candidate_height
            )));
        }
        let mature_p2sh_coinbase = prefix
            .mature_p2sh_coinbase
            .as_deref()
            .ok_or_else(|| FixtureError::Invariant("mature P2SH prefix output missing".into()))?;
        let shielded_funding = prefix.shielded_funding.as_ref().ok_or_else(|| {
            FixtureError::Invariant("shielded prefix funding transaction missing".into())
        })?;
        let transparent_block = make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![coinbase_transaction(
                context.candidate_height,
                0x11,
                context.parent_pools,
            )?],
            context.time,
        )?;
        let transparent_raw = serialize_block(&transparent_block)?;

        let transparent_p2sh_block = make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x12, context.parent_pools)?,
                transparent_p2sh_spend_transaction(
                    mature_p2sh_coinbase,
                    context.candidate_height,
                    0x41,
                )?,
            ],
            context.time,
        )?;
        let transparent_p2sh_raw = serialize_block(&transparent_p2sh_block)?;
        let invalid_p2sh_script_raw = serialize_block(&invalid_p2sh_script_control(
            &transparent_p2sh_raw,
            context.parent_history_root,
        )?)?;

        let shielded_block = make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x22, context.parent_pools)?,
                shielded_spend_transaction(shielded_funding, context.candidate_height, 0x33)?,
            ],
            context.time,
        )?;
        let shielded_raw = serialize_block(&shielded_block)?;

        let shielded_v5_block = make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x23, context.parent_pools)?,
                shielded_v5_sapling_orchard_spend_transaction(
                    shielded_funding,
                    context.candidate_height,
                    0x34,
                )?,
            ],
            context.time,
        )?;
        let shielded_v5_raw = serialize_block(&shielded_v5_block)?;
        let invalid_v5_orchard_proof_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_v5_raw,
            context.parent_history_root,
            ModernMutation::OrchardProof,
        )?)?;

        let shielded_coinbase_block = make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![shielded_coinbase_transaction(
                context.candidate_height,
                0x44,
                context.parent_pools,
            )?],
            context.time,
        )?;
        let shielded_coinbase_raw = serialize_block(&shielded_coinbase_block)?;
        let invalid_shielded_coinbase_raw = serialize_block(&coinbase_recovery_control(
            &shielded_coinbase_raw,
            context.candidate_height,
            context.parent_history_root,
        )?)?;

        let invalid_sapling_proof_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::SaplingProof,
        )?)?;
        let invalid_sapling_signature_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::SaplingSpendAuthorization,
        )?)?;
        let invalid_orchard_proof_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::OrchardProof,
        )?)?;
        let invalid_orchard_signature_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::OrchardSpendAuthorization,
        )?)?;
        let invalid_ironwood_proof_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::IronwoodProof,
        )?)?;
        let invalid_ironwood_signature_raw = serialize_block(&invalid_modern_crypto_control(
            &shielded_raw,
            context.parent_history_root,
            ModernMutation::IronwoodSpendAuthorization,
        )?)?;

        let invalid_sapling_anchor_raw = serialize_block(&make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x51, context.parent_pools)?,
                shielded_single_pool_spend_transaction(
                    shielded_funding,
                    context.candidate_height,
                    0x52,
                    ShieldedPool::Sapling,
                    WitnessKind::Unpersisted,
                )?,
            ],
            context.time,
        )?)?;
        let invalid_orchard_anchor_raw = serialize_block(&make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x53, context.parent_pools)?,
                shielded_single_pool_spend_transaction(
                    shielded_funding,
                    context.candidate_height,
                    0x54,
                    ShieldedPool::Orchard,
                    WitnessKind::Unpersisted,
                )?,
            ],
            context.time,
        )?)?;
        let invalid_ironwood_anchor_raw = serialize_block(&make_candidate(
            context.parent_hash,
            context.parent_history_root,
            context.expected_difficulty,
            vec![
                coinbase_transaction(context.candidate_height, 0x55, context.parent_pools)?,
                shielded_single_pool_spend_transaction(
                    shielded_funding,
                    context.candidate_height,
                    0x56,
                    ShieldedPool::Ironwood,
                    WitnessKind::Unpersisted,
                )?,
            ],
            context.time,
        )?)?;

        let duplicate_sapling_nullifier_raw = serialize_block(&duplicate_nullifier_control(
            &context,
            shielded_funding,
            ShieldedPool::Sapling,
            0x61,
        )?)?;
        let duplicate_orchard_nullifier_raw = serialize_block(&duplicate_nullifier_control(
            &context,
            shielded_funding,
            ShieldedPool::Orchard,
            0x62,
        )?)?;
        let duplicate_ironwood_nullifier_raw = serialize_block(&duplicate_nullifier_control(
            &context,
            shielded_funding,
            ShieldedPool::Ironwood,
            0x63,
        )?)?;

        let invalid_equihash_raw = serialize_block(&invalid_equihash_control(&shielded_raw)?)?;
        let invalid_binding_raw = serialize_block(&invalid_ironwood_binding_control(
            &shielded_raw,
            context.parent_history_root,
        )?)?;
        let invalid_commitment_raw = serialize_block(&invalid_commitment_control(&shielded_raw)?)?;

        Ok(FixtureSuite {
            transparent: fixture(
                "nu7-transparent-coinbase-full-pow",
                prefix.seed.clone(),
                transparent_raw,
                FixtureExpectation::Accept,
            ),
            transparent_p2sh_spend: fixture(
                "nu7-transparent-p2sh-spend-full-pow",
                prefix.seed.clone(),
                transparent_p2sh_raw,
                FixtureExpectation::Accept,
            ),
            invalid_transparent_p2sh_script: fixture(
                "nu7-invalid-transparent-p2sh-script",
                prefix.seed.clone(),
                invalid_p2sh_script_raw,
                FixtureExpectation::Reject("transparent_p2sh_script"),
            ),
            sapling_orchard_ironwood: fixture(
                "nu7-sapling-orchard-ironwood-full-pow",
                prefix.seed.clone(),
                shielded_raw,
                FixtureExpectation::Accept,
            ),
            sapling_orchard_v5: fixture(
                "nu7-v5-sapling-orchard-full-pow",
                prefix.seed.clone(),
                shielded_v5_raw,
                FixtureExpectation::Accept,
            ),
            invalid_v5_orchard_proof: fixture(
                "nu7-v5-invalid-orchard-proof",
                prefix.seed.clone(),
                invalid_v5_orchard_proof_raw,
                FixtureExpectation::Reject("v5_orchard_proof"),
            ),
            shielded_coinbase_sapling_ironwood: fixture(
                "nu7-shielded-coinbase-sapling-ironwood-full-pow",
                prefix.seed.clone(),
                shielded_coinbase_raw,
                FixtureExpectation::Accept,
            ),
            invalid_shielded_coinbase_recovery: fixture(
                "nu7-invalid-shielded-coinbase-zero-ovk-recovery",
                prefix.seed.clone(),
                invalid_shielded_coinbase_raw,
                FixtureExpectation::Reject("coinbase_outputs_not_decryptable"),
            ),
            invalid_sapling_spend_proof: fixture(
                "nu7-invalid-sapling-spend-proof",
                prefix.seed.clone(),
                invalid_sapling_proof_raw,
                FixtureExpectation::Reject("sapling_spend_proof"),
            ),
            invalid_sapling_spend_authorizing_signature: fixture(
                "nu7-invalid-sapling-spend-authorizing-signature",
                prefix.seed.clone(),
                invalid_sapling_signature_raw,
                FixtureExpectation::Reject("sapling_spend_authorizing_signature"),
            ),
            invalid_orchard_proof: fixture(
                "nu7-invalid-orchard-proof",
                prefix.seed.clone(),
                invalid_orchard_proof_raw,
                FixtureExpectation::Reject("orchard_proof"),
            ),
            invalid_orchard_spend_authorizing_signature: fixture(
                "nu7-invalid-orchard-spend-authorizing-signature",
                prefix.seed.clone(),
                invalid_orchard_signature_raw,
                FixtureExpectation::Reject("orchard_spend_authorizing_signature"),
            ),
            invalid_ironwood_proof: fixture(
                "nu7-invalid-ironwood-proof",
                prefix.seed.clone(),
                invalid_ironwood_proof_raw,
                FixtureExpectation::Reject("ironwood_proof"),
            ),
            invalid_ironwood_spend_authorizing_signature: fixture(
                "nu7-invalid-ironwood-spend-authorizing-signature",
                prefix.seed.clone(),
                invalid_ironwood_signature_raw,
                FixtureExpectation::Reject("ironwood_spend_authorizing_signature"),
            ),
            invalid_sapling_anchor: fixture(
                "nu7-invalid-sapling-unpersisted-anchor",
                prefix.seed.clone(),
                invalid_sapling_anchor_raw,
                FixtureExpectation::Reject("unknown_sapling_anchor"),
            ),
            invalid_orchard_anchor: fixture(
                "nu7-invalid-orchard-unpersisted-anchor",
                prefix.seed.clone(),
                invalid_orchard_anchor_raw,
                FixtureExpectation::Reject("unknown_orchard_anchor"),
            ),
            invalid_ironwood_anchor: fixture(
                "nu7-invalid-ironwood-unpersisted-anchor",
                prefix.seed.clone(),
                invalid_ironwood_anchor_raw,
                FixtureExpectation::Reject("unknown_ironwood_anchor"),
            ),
            duplicate_sapling_nullifier: fixture(
                "nu7-duplicate-sapling-nullifier",
                prefix.seed.clone(),
                duplicate_sapling_nullifier_raw,
                FixtureExpectation::Reject("duplicate_sapling_nullifier"),
            ),
            duplicate_orchard_nullifier: fixture(
                "nu7-duplicate-orchard-nullifier",
                prefix.seed.clone(),
                duplicate_orchard_nullifier_raw,
                FixtureExpectation::Reject("duplicate_orchard_nullifier"),
            ),
            duplicate_ironwood_nullifier: fixture(
                "nu7-duplicate-ironwood-nullifier",
                prefix.seed.clone(),
                duplicate_ironwood_nullifier_raw,
                FixtureExpectation::Reject("duplicate_ironwood_nullifier"),
            ),
            invalid_equihash: fixture(
                "nu7-invalid-equihash-after-difficulty-filter",
                prefix.seed.clone(),
                invalid_equihash_raw,
                FixtureExpectation::Reject("equihash_solution_is_valid"),
            ),
            invalid_ironwood_binding_signature: fixture(
                "nu7-invalid-ironwood-binding-signature",
                prefix.seed.clone(),
                invalid_binding_raw,
                FixtureExpectation::Reject("ironwood_binding_signature"),
            ),
            invalid_chain_history_commitment: fixture(
                "nu7-invalid-chain-history-auth-commitment",
                prefix.seed,
                invalid_commitment_raw,
                FixtureExpectation::Reject("contextual_chain_history_commitment"),
            ),
            outside_nu7_99,
            activation_100,
        })
    }
}

fn fixture(
    name: &'static str,
    seed: SeedPrefix,
    raw_block: Vec<u8>,
    expectation: FixtureExpectation,
) -> FullBlockFixture {
    fixture_with_context(
        name,
        FixtureScope::NamedFixture,
        CandidateFixtureContext::source_time(101, 0),
        seed,
        raw_block,
        expectation,
        expectation,
    )
}

fn fixture_with_context(
    name: &'static str,
    scope: FixtureScope,
    context: CandidateFixtureContext,
    seed: SeedPrefix,
    raw_block: Vec<u8>,
    expectation: FixtureExpectation,
    source_expectation: FixtureExpectation,
) -> FullBlockFixture {
    FullBlockFixture {
        name,
        profile_id: profile::PROFILE_ID,
        scope,
        context,
        seed,
        raw_block,
        expectation,
        source_expectation,
    }
}

fn build_prefix() -> Result<PreparedPrefix, FixtureError> {
    build_prefix_with(
        profile::NU7_ACTIVATION_HEIGHT,
        PrefixContents::NamedSuite,
        AncestorPlan::SourceTemplate,
    )
}

/// Returns a cached ancestor-only prefix for repeated transparent fixture work.
///
/// This path never constructs the named suite's P2SH funding or shielded
/// output/prover setup. It is deliberately separate from [`build_prefix`], whose
/// original named-suite semantics still require both.
fn build_transparent_prefix_to(tip_height: Height) -> Result<PreparedPrefix, FixtureError> {
    {
        let cache = TRANSPARENT_PREFIX_CACHE
            .lock()
            .map_err(|_| FixtureError::Invariant("transparent prefix cache poisoned".into()))?;
        if let Some(prefix) = cache.get(&tip_height.0) {
            return Ok(prefix.clone());
        }
    }

    let prefix = build_prefix_with(
        tip_height,
        PrefixContents::Transparent,
        AncestorPlan::SourceTemplate,
    )?;
    let mut cache = TRANSPARENT_PREFIX_CACHE
        .lock()
        .map_err(|_| FixtureError::Invariant("transparent prefix cache poisoned".into()))?;
    if let Some(cached) = cache.get(&tip_height.0) {
        return Ok(cached.clone());
    }
    cache.insert(tip_height.0, prefix.clone());
    Ok(prefix)
}

/// Constructs a synthetic raw checkpoint-bootstrap sequence ending at `tip_height`.
///
/// Its ancestors are deliberately declared-trusted bootstrap input, not
/// source-admitted blocks. Every returned candidate is separately assembled
/// with a recomputed commitment, Equihash solved, and later sent through source
/// full Commit; checkpointing never claims acceptance for a candidate or an
/// ancestor.
fn build_prefix_with(
    tip_height: Height,
    contents: PrefixContents,
    plan: AncestorPlan,
) -> Result<PreparedPrefix, FixtureError> {
    let genesis_raw = zebra_test::vectors::BLOCK_TESTNET_GENESIS_BYTES.to_vec();
    let genesis = parse_block(&genesis_raw)?;
    let mut raw_blocks = vec![genesis_raw];
    let mut parent_hash = genesis.hash();
    let mut history_tree = HistoryTree::default();
    let mut mature_p2sh_coinbase = None;
    let mut shielded_funding = None;
    let mut sapling_tree = zebra_chain::sapling::tree::NoteCommitmentTree::default();
    let mut orchard_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
    let mut ironwood_tree = zebra_chain::orchard::tree::NoteCommitmentTree::default();
    // Contextual rows use an ordinary source template time, avoiding Testnet's
    // minimum difficulty when synthetic ancestors are years behind the source
    // clock. The legacy named suite retains its fixed source template.
    let template_anchor_seconds = if plan == AncestorPlan::SourceTemplate {
        0
    } else {
        Utc::now().timestamp()
    };

    for height in 1..=tip_height.0 {
        let height = Height(height);
        let coinbase = if height.0 == 1 && contents != PrefixContents::Transparent {
            let transaction =
                p2sh_coinbase_transaction(height, 0x41, ValueBalance::<NonNegative>::zero())?;
            mature_p2sh_coinbase = Some(transaction.clone());
            transaction
        } else {
            coinbase_transaction(height, height.0 as u8, ValueBalance::<NonNegative>::zero())?
        };
        let transactions =
            if contents == PrefixContents::NamedSuite && height == profile::NU7_ACTIVATION_HEIGHT {
                let funding = shielded_funding_transaction(
                    mature_p2sh_coinbase.as_ref().ok_or_else(|| {
                        FixtureError::Invariant("mature P2SH prefix output missing".into())
                    })?,
                    height,
                    0x33,
                )?;
                let transactions = vec![coinbase, funding.transaction.clone()];
                shielded_funding = Some(funding);
                transactions
            } else {
                vec![coinbase]
            };
        let block = block_with_header(
            parent_hash,
            history_tree
                .hash()
                .unwrap_or_else(|| CHAIN_HISTORY_ACTIVATION_RESERVED.into()),
            ancestor_difficulty(plan, height)?,
            transactions,
            ancestor_time(plan, tip_height, height, template_anchor_seconds)?,
        )?;
        parent_hash = block.hash();
        raw_blocks.push(serialize_block(&block)?);

        for commitment in block.sapling_note_commitments() {
            sapling_tree
                .append(commitment)
                .map_err(|error| FixtureError::Invariant(error.to_string()))?;
        }
        for commitment in block.orchard_note_commitments() {
            orchard_tree
                .append(commitment)
                .map_err(|error| FixtureError::Invariant(error.to_string()))?;
        }
        for commitment in block.ironwood_note_commitments() {
            ironwood_tree
                .append(commitment)
                .map_err(|error| FixtureError::Invariant(error.to_string()))?;
        }
        let sapling_root = sapling_tree.root();
        let orchard_root = orchard_tree.root();
        let ironwood_root = ironwood_tree.root();
        history_tree
            .push(
                profile::network(),
                Arc::new(block),
                BlockCommitmentTreeRoots {
                    sapling: &sapling_root,
                    orchard: &orchard_root,
                    ironwood: &ironwood_root,
                },
            )
            .map_err(|error| FixtureError::Invariant(error.to_string()))?;
    }

    Ok(PreparedPrefix {
        seed: SeedPrefix::unvalidated_checkpoint_bootstrap(raw_blocks),
        mature_p2sh_coinbase,
        shielded_funding,
    })
}

fn ancestor_difficulty(
    plan: AncestorPlan,
    height: Height,
) -> Result<CompactDifficulty, FixtureError> {
    let uses_lower_valid_target = (plan == AncestorPlan::CompactRounding && height == Height(11))
        || plan == AncestorPlan::UpperTimespanClamp;
    if uses_lower_valid_target {
        return CompactDifficulty::from_bytes_in_display_order(&0x203f_ffff_u32.to_be_bytes())
            .map_err(|error| FixtureError::Invariant(format!("contextual target: {error}")));
    }
    profile::target_difficulty().map_err(FixtureError::from)
}

fn ancestor_time(
    plan: AncestorPlan,
    tip_height: Height,
    height: Height,
    template_anchor_seconds: i64,
) -> Result<DateTime<Utc>, FixtureError> {
    let blocks_to_tip = i64::from(tip_height.0 - height.0 + 1);
    let seconds = match plan {
        // Preserve the named-suite template exactly as it existed before the
        // contextual matrix introduced wall-clock-relative ancestor plans.
        AncestorPlan::SourceTemplate => 1_700_000_000 + i64::from(height.0) * 75,
        AncestorPlan::RegularNu7 | AncestorPlan::CompactRounding => {
            template_anchor_seconds - blocks_to_tip * 25
        }
        AncestorPlan::NegativeDamping => {
            let tail_start = tip_height.0.saturating_sub(10);
            if height.0 >= tail_start {
                template_anchor_seconds - blocks_to_tip * 25
            } else {
                template_anchor_seconds + i64::from(tail_start - height.0 + 1) * 25
            }
        }
        AncestorPlan::UpperTimespanClamp => template_anchor_seconds - blocks_to_tip * 100,
    };
    Utc.timestamp_opt(seconds, 0).single().ok_or_else(|| {
        FixtureError::Invariant("contextual ancestor time is not representable".into())
    })
}

struct ContextualHeaderPlan {
    candidate_height: u32,
    domain: u8,
    ancestors: AncestorPlan,
    candidate_time: ContextualCandidateTime,
}

async fn build_contextual_transparent_row(
    name: &'static str,
    family: &'static str,
    header: ContextualHeaderPlan,
    expectation: FixtureExpectation,
    source_expectation: FixtureExpectation,
    healthy_baseline: Option<&'static str>,
    received_at_too_early: bool,
) -> Result<ContextualFixtureRow, FixtureError> {
    let ContextualHeaderPlan {
        candidate_height,
        domain,
        ancestors: plan,
        candidate_time,
    } = header;
    let parent_height = candidate_height.checked_sub(1).ok_or_else(|| {
        FixtureError::Invariant("a contextual candidate must have a parent height".into())
    })?;
    let prefix = build_prefix_with(Height(parent_height), PrefixContents::Transparent, plan)?;
    let source_context = NativeReference::new(prefix.seed.clone())
        .source_candidate_context()
        .await?;
    if source_context.candidate_height != Height(candidate_height) {
        return Err(FixtureError::Invariant(format!(
            "contextual source candidate height {} differs from requested height {candidate_height}",
            source_context.candidate_height.0
        )));
    }

    let candidate_time = match candidate_time {
        ContextualCandidateTime::Source => source_context.time,
        ContextualCandidateTime::SourcePlusThreeHours => source_context
            .time
            .checked_add_signed(chrono::Duration::hours(3))
            .ok_or_else(|| FixtureError::Invariant("future source time overflowed".into()))?,
        ContextualCandidateTime::MedianPlusOne => parent_median_time(&prefix.seed)?
            .checked_add_signed(chrono::Duration::seconds(1))
            .ok_or_else(|| {
                FixtureError::Invariant("median-time-past plus one overflowed".into())
            })?,
        ContextualCandidateTime::MedianEquality => parent_median_time(&prefix.seed)?,
    };
    let time_offset_seconds = candidate_time
        .signed_duration_since(source_context.time)
        .num_seconds();
    let context = CandidateFixtureContext {
        candidate_height,
        domain,
        time_offset_seconds,
    };
    let source_target_bits =
        u32::from_be_bytes(source_context.expected_difficulty.bytes_in_display_order());
    let block = make_candidate(
        source_context.parent_hash,
        source_context.parent_history_root,
        source_context.expected_difficulty,
        vec![coinbase_transaction(
            source_context.candidate_height,
            domain,
            source_context.parent_pools,
        )?],
        candidate_time,
    )?;
    let received_at = received_at_for(candidate_time, received_at_too_early)?;
    Ok(ContextualFixtureRow {
        family,
        fixture: fixture_with_context(
            name,
            FixtureScope::BoundaryMatrix,
            context,
            prefix.seed,
            serialize_block(&block)?,
            expectation,
            source_expectation,
        ),
        received_at,
        healthy_baseline,
        source_target_bits,
    })
}

fn invalid_compact_target_row(
    healthy_baseline: &ContextualFixtureRow,
    name: &'static str,
    family: &'static str,
    target: &'static str,
    invalid_bits: u32,
) -> Result<ContextualFixtureRow, FixtureError> {
    let raw_block = serialize_block(&invalid_compact_target_control(
        &healthy_baseline.fixture.raw_block,
        invalid_bits,
    )?)?;
    let mut fixture = healthy_baseline.fixture.clone();
    fixture.name = name;
    fixture.raw_block = raw_block;
    fixture.expectation = FixtureExpectation::Reject(target);
    fixture.source_expectation = FixtureExpectation::Reject("header_difficulty");
    Ok(ContextualFixtureRow {
        family,
        fixture,
        received_at: healthy_baseline.received_at,
        healthy_baseline: Some(healthy_baseline.fixture.name),
        source_target_bits: invalid_bits,
    })
}

async fn build_fee_rounding_row() -> Result<ContextualFixtureRow, FixtureError> {
    const FEES_ZAT: u64 = 19;
    let prefix = build_prefix_with(
        profile::NU7_ACTIVATION_HEIGHT,
        PrefixContents::P2sh,
        AncestorPlan::RegularNu7,
    )?;
    let mature_p2sh_coinbase = prefix.mature_p2sh_coinbase.as_deref().ok_or_else(|| {
        FixtureError::Invariant("NSM fee rounding prefix has no mature P2SH output".into())
    })?;
    let source_context = NativeReference::new(prefix.seed.clone())
        .source_candidate_context()
        .await?;
    if source_context.candidate_height != Height(101) {
        return Err(FixtureError::Invariant(format!(
            "NSM fee rounding source candidate height {}, expected 101",
            source_context.candidate_height.0
        )));
    }
    let source_target_bits =
        u32::from_be_bytes(source_context.expected_difficulty.bytes_in_display_order());
    let block = make_candidate(
        source_context.parent_hash,
        source_context.parent_history_root,
        source_context.expected_difficulty,
        vec![
            coinbase_transaction_with_miner_fees(
                source_context.candidate_height,
                0x7f,
                source_context.parent_pools,
                FEES_ZAT,
            )?,
            transparent_p2sh_spend_transaction_with_fee(
                mature_p2sh_coinbase,
                source_context.candidate_height,
                0x41,
                FEES_ZAT,
            )?,
        ],
        source_context.time,
    )?;
    Ok(ContextualFixtureRow {
        family: "subsidy_nsm_reissuance_fee_rounding",
        fixture: fixture_with_context(
            "context-nsm-fee-rounding-101",
            FixtureScope::BoundaryMatrix,
            CandidateFixtureContext::source_time(101, 0x7f),
            prefix.seed,
            serialize_block(&block)?,
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        ),
        received_at: received_at_for(source_context.time, false)?,
        healthy_baseline: None,
        source_target_bits,
    })
}

fn parent_median_time(seed: &SeedPrefix) -> Result<DateTime<Utc>, FixtureError> {
    let mut times = Vec::with_capacity(11);
    for raw in seed.raw_blocks().iter().rev() {
        let block = parse_block(raw)?;
        if block.coinbase_height().is_some() {
            times.push(block.header.time);
            if times.len() == 11 {
                break;
            }
        }
    }
    if times.is_empty() {
        return Err(FixtureError::Invariant(
            "contextual prefix has no parent timestamps".into(),
        ));
    }
    times.sort_unstable();
    Ok(times[times.len() / 2])
}

fn received_at_for(time: DateTime<Utc>, too_early: bool) -> Result<u64, FixtureError> {
    let received_at = u64::try_from(time.timestamp())
        .map_err(|_| FixtureError::Invariant("candidate timestamp predates Unix epoch".into()))?;
    if too_early {
        received_at.checked_sub(2 * 60 * 60 + 1).ok_or_else(|| {
            FixtureError::Invariant(
                "candidate timestamp cannot exercise received-at boundary".into(),
            )
        })
    } else {
        Ok(received_at)
    }
}

fn contextual_arithmetic_observations() -> Result<Vec<ContextArithmeticObservation>, FixtureError> {
    const PREVIOUS_TIME: u32 = 1_700_000_000;
    const MAXIMUM_MEDIAN_TIME_GAP: i64 = 90 * 60;
    let minimum_start = Height(299_188);
    let minimum_gap =
        NetworkUpgrade::minimum_difficulty_spacing_for_height(profile::network(), minimum_start)
            .ok_or_else(|| {
                FixtureError::Invariant(
                    "configured Testnet unexpectedly has no minimum-difficulty gap".into(),
                )
            })?
            .num_seconds();
    let equality_time = PREVIOUS_TIME
        .checked_add(u32::try_from(minimum_gap).map_err(|_| {
            FixtureError::Invariant("minimum-difficulty gap does not fit u32".into())
        })?)
        .ok_or_else(|| {
            FixtureError::Invariant("minimum-difficulty equality time overflowed".into())
        })?;
    let after_time = equality_time.checked_add(1).ok_or_else(|| {
        FixtureError::Invariant("minimum-difficulty after time overflowed".into())
    })?;

    let mut observations = vec![
        minimum_difficulty_observation(
            "arithmetic-min-difficulty-before-start",
            minimum_start.0 - 1,
            PREVIOUS_TIME,
            after_time,
        )?,
        minimum_difficulty_observation(
            "arithmetic-min-difficulty-gap-equality",
            minimum_start.0,
            PREVIOUS_TIME,
            equality_time,
        )?,
        minimum_difficulty_observation(
            "arithmetic-min-difficulty-gap-plus-one",
            minimum_start.0,
            PREVIOUS_TIME,
            after_time,
        )?,
        maximum_median_time_observation(
            "arithmetic-maximum-mtp-before-start",
            653_605,
            PREVIOUS_TIME,
            MAXIMUM_MEDIAN_TIME_GAP,
            MAXIMUM_MEDIAN_TIME_GAP,
            true,
        )?,
        maximum_median_time_observation(
            "arithmetic-maximum-mtp-at-start",
            653_606,
            PREVIOUS_TIME,
            MAXIMUM_MEDIAN_TIME_GAP,
            MAXIMUM_MEDIAN_TIME_GAP,
            true,
        )?,
        maximum_median_time_observation(
            "arithmetic-maximum-mtp-plus-one",
            653_606,
            PREVIOUS_TIME,
            MAXIMUM_MEDIAN_TIME_GAP,
            MAXIMUM_MEDIAN_TIME_GAP + 1,
            false,
        )?,
    ];

    observations.push(subsidy_and_nsm_observation(
        "arithmetic-nsm-init-reissue",
        100,
        0,
        0,
    )?);
    observations.push(subsidy_and_nsm_observation(
        "arithmetic-nsm-fee-rounding",
        101,
        profile::INITIAL_NSM_VALUE_BALANCE,
        19,
    )?);
    observations.push(subsidy_and_nsm_observation(
        "arithmetic-nsm-max-money-boundary",
        101,
        u64::try_from(MAX_MONEY)
            .map_err(|_| FixtureError::Invariant("configured MAX_MONEY does not fit u64".into()))?,
        19,
    )?);
    Ok(observations)
}

fn minimum_difficulty_observation(
    name: &'static str,
    candidate_height: u32,
    previous_time: u32,
    candidate_time: u32,
) -> Result<ContextArithmeticObservation, FixtureError> {
    let previous = Utc
        .timestamp_opt(i64::from(previous_time), 0)
        .single()
        .ok_or_else(|| {
            FixtureError::Invariant("minimum-difficulty parent time is invalid".into())
        })?;
    let candidate = Utc
        .timestamp_opt(i64::from(candidate_time), 0)
        .single()
        .ok_or_else(|| {
            FixtureError::Invariant("minimum-difficulty candidate time is invalid".into())
        })?;
    let height = Height(candidate_height);
    let source_threshold_seconds =
        NetworkUpgrade::minimum_difficulty_spacing_for_height(profile::network(), height)
            .map(|duration| duration.num_seconds());
    let source = NetworkUpgrade::is_testnet_min_difficulty_block(
        profile::network(),
        height,
        candidate,
        previous,
    );
    Ok(ContextArithmeticObservation {
        name,
        operation: ContextArithmeticOperation::MinimumDifficulty,
        source_api: "NetworkUpgrade::minimum_difficulty_spacing_for_height + NetworkUpgrade::is_testnet_min_difficulty_block",
        lean_function: "Zcash.offline.isMinimumDifficultyBlock",
        relation: ContextArithmeticRelation::EqualResults,
        candidate_height,
        candidate_time,
        previous_time,
        parent_plan: ContextArithmeticParentPlan::NewestOnly,
        source_threshold_seconds,
        expected_lean_boolean: Some(source),
        received_at: 0,
        parent_nsm_value_balance_zat: 0,
        miner_fees_zat: 0,
        source_value: ContextArithmeticValue::Boolean { value: source },
    })
}

fn maximum_median_time_observation(
    name: &'static str,
    candidate_height: u32,
    median_time: u32,
    maximum_gap: i64,
    candidate_time_offset: i64,
    expected_lean_boolean: bool,
) -> Result<ContextArithmeticObservation, FixtureError> {
    let candidate_time = median_time
        .checked_add(u32::try_from(candidate_time_offset).map_err(|_| {
            FixtureError::Invariant("maximum median-time offset does not fit u32".into())
        })?)
        .ok_or_else(|| FixtureError::Invariant("maximum median-time boundary overflowed".into()))?;
    Ok(ContextArithmeticObservation {
        name,
        operation: ContextArithmeticOperation::TimeAccepted,
        source_api: "Network::is_max_block_time_enforced",
        lean_function: "decide (Zcash.offline.TimeAccepted header headerContext)",
        relation: ContextArithmeticRelation::SourceActivationAndLeanBoundary,
        candidate_height,
        candidate_time,
        previous_time: median_time,
        parent_plan: ContextArithmeticParentPlan::UniformMedian11,
        source_threshold_seconds: Some(maximum_gap),
        expected_lean_boolean: Some(expected_lean_boolean),
        received_at: u64::from(candidate_time),
        parent_nsm_value_balance_zat: 0,
        miner_fees_zat: 0,
        source_value: ContextArithmeticValue::Boolean {
            value: profile::network().is_max_block_time_enforced(Height(candidate_height)),
        },
    })
}

fn subsidy_and_nsm_observation(
    name: &'static str,
    candidate_height: u32,
    parent_nsm_value_balance_zat: u64,
    miner_fees_zat: u64,
) -> Result<ContextArithmeticObservation, FixtureError> {
    let parent_nsm = Amount::<NonNegative>::try_from(parent_nsm_value_balance_zat)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let miner_fees = Amount::<NonNegative>::try_from(miner_fees_zat)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let mut parent_pools = ValueBalance::<NonNegative>::zero();
    parent_pools.set_nsm_amount(parent_nsm);
    let height = Height(candidate_height);
    let block_subsidy = block_subsidy_with_parent_pools(height, profile::network(), parent_pools)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let nsm_fee = nsm_fee_contribution(height, profile::network(), miner_fees);
    let nsm_change = nsm_value_balance_change(height, profile::network(), parent_pools, miner_fees)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let nsm_after = i64::try_from(parent_nsm_value_balance_zat)
        .map_err(|_| FixtureError::Subsidy("parent NSM exceeds i64".into()))?
        .checked_add(i64::from(nsm_change))
        .ok_or_else(|| FixtureError::Subsidy("NSM result overflows i64".into()))?;
    Ok(ContextArithmeticObservation {
        name,
        operation: ContextArithmeticOperation::Subsidy,
        source_api: "block_subsidy_with_parent_pools + nsm_fee_contribution + nsm_value_balance_change",
        lean_function: "Zcash.offline.expectedBlockSubsidy + Zcash.offline.expectedNsmAfter + Zcash.offline.nsmFeeContribution",
        relation: ContextArithmeticRelation::EqualResults,
        candidate_height,
        candidate_time: 0,
        previous_time: 0,
        parent_plan: ContextArithmeticParentPlan::Empty,
        source_threshold_seconds: None,
        expected_lean_boolean: None,
        received_at: 0,
        parent_nsm_value_balance_zat,
        miner_fees_zat,
        source_value: ContextArithmeticValue::SubsidyAndNsm {
            block_subsidy_zat: u64::from(block_subsidy),
            nsm_fee_contribution_zat: u64::from(nsm_fee),
            nsm_after_zat: nsm_after,
        },
    })
}

fn coinbase_transaction(
    height: Height,
    domain: u8,
    parent_pools: ValueBalance<NonNegative>,
) -> Result<Arc<Transaction>, FixtureError> {
    let reward = miner_reward(height, parent_pools)?;
    coinbase_transaction_to_values(
        height,
        domain,
        TransparentAddress::PublicKeyHash([domain; 20]),
        &[reward],
    )
}

fn coinbase_transaction_with_miner_fees(
    height: Height,
    domain: u8,
    parent_pools: ValueBalance<NonNegative>,
    miner_fees_zat: u64,
) -> Result<Arc<Transaction>, FixtureError> {
    let reward = miner_reward(height, parent_pools)?;
    let fees = Amount::<NonNegative>::try_from(miner_fees_zat)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let nsm_fee = nsm_fee_contribution(height, profile::network(), fees);
    let claimable_fees = miner_fees_zat
        .checked_sub(u64::from(nsm_fee))
        .ok_or_else(|| FixtureError::Subsidy("NSM fee contribution exceeds miner fees".into()))?;
    let total = u64::from(reward)
        .checked_add(claimable_fees)
        .ok_or_else(|| FixtureError::Subsidy("coinbase reward plus fees overflows".into()))?;
    let total =
        Zatoshis::from_u64(total).map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    coinbase_transaction_to_values(
        height,
        domain,
        TransparentAddress::PublicKeyHash([domain; 20]),
        &[total],
    )
}

fn p2sh_coinbase_transaction(
    height: Height,
    domain: u8,
    parent_pools: ValueBalance<NonNegative>,
) -> Result<Arc<Transaction>, FixtureError> {
    let (_, redeem_script) = p2sh_signing_set_and_redeem_script(domain)?;
    let reward = miner_reward(height, parent_pools)?;
    let first_value = Zatoshis::from_u64(u64::from(reward) / 2)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let second_value = Zatoshis::from_u64(u64::from(reward) - u64::from(first_value))
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    coinbase_transaction_to_values(
        height,
        domain,
        TransparentAddress::ScriptHash(zcash_transparent::util::hash160::hash(&redeem_script)),
        &[first_value, second_value],
    )
}

fn miner_reward(
    height: Height,
    parent_pools: ValueBalance<NonNegative>,
) -> Result<Zatoshis, FixtureError> {
    let subsidy = block_subsidy_with_parent_pools(height, profile::network(), parent_pools)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let reward = miner_subsidy(height, profile::network(), subsidy)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    Zatoshis::try_from(reward).map_err(|error| FixtureError::Subsidy(error.to_string()))
}

fn coinbase_transaction_to_values(
    height: Height,
    domain: u8,
    address: TransparentAddress,
    values: &[Zatoshis],
) -> Result<Arc<Transaction>, FixtureError> {
    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Coinbase { miner_data: None },
    );
    for value in values {
        builder
            .add_transparent_output(&address, *value)
            .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    }

    let transaction = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(Arc::new(Transaction::zcash_deserialize(raw.as_slice())?))
}

fn transparent_p2sh_spend_transaction(
    coinbase: &Transaction,
    height: Height,
    domain: u8,
) -> Result<Arc<Transaction>, FixtureError> {
    transparent_p2sh_spend_transaction_with_fee(coinbase, height, domain, 0)
}

fn transparent_p2sh_spend_transaction_with_fee(
    coinbase: &Transaction,
    height: Height,
    domain: u8,
    miner_fee_zat: u64,
) -> Result<Arc<Transaction>, FixtureError> {
    let (signing_set, redeem_script) = p2sh_signing_set_and_redeem_script(domain)?;
    let redeem_script = FromChain::parse(&Code(redeem_script))
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let output = coinbase
        .outputs()
        .into_iter()
        .next()
        .ok_or_else(|| FixtureError::Invariant("P2SH prefix coinbase has no output".into()))?;
    let amount = Zatoshis::try_from(output.value)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let spend_amount = u64::from(amount)
        .checked_sub(miner_fee_zat)
        .ok_or_else(|| FixtureError::Transaction("P2SH fee exceeds prefix output".into()))?;
    let spend_amount = Zatoshis::from_u64(spend_amount)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let fee = Zatoshis::from_u64(miner_fee_zat)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let previous_output = TxOut::new(
        amount,
        zcash_transparent::address::Script(Code(output.lock_script.as_raw_bytes().to_vec())),
    );

    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Standard {
            sapling_anchor: None,
            orchard_anchor: None,
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_transparent_p2sh_input(
            redeem_script,
            OutPoint::new(coinbase.hash().0, 0),
            previous_output,
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([domain; 20]),
            spend_amount,
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let transaction = builder
        .build(
            &signing_set,
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(fee),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(Arc::new(Transaction::zcash_deserialize(raw.as_slice())?))
}

fn p2sh_signing_set_and_redeem_script(
    domain: u8,
) -> Result<(TransparentSigningSet, Vec<u8>), FixtureError> {
    let account = AccountPrivKey::from_seed(profile::network(), &[domain; 32], AccountId::ZERO)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let secret_key = account
        .derive_external_secret_key(NonHardenedChildIndex::ZERO)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut signing_set = TransparentSigningSet::new();
    let public_key = signing_set.add_key(secret_key);
    let mut redeem_script = Vec::with_capacity(37);
    redeem_script.extend([0x51, 0x21]);
    redeem_script.extend(public_key.serialize());
    redeem_script.extend([0x51, 0xae]);
    Ok((signing_set, redeem_script))
}

fn shielded_funding_transaction(
    coinbase: &Transaction,
    height: Height,
    domain: u8,
) -> Result<ShieldedFunding, FixtureError> {
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
        .ok_or(FixtureError::InvalidFixtureKey)?;
    let (_, sapling_address) = sapling_key.default_address();
    let orchard_key = Option::<orchard::keys::SpendingKey>::from(
        orchard::keys::SpendingKey::from_bytes([domain; 32]),
    )
    .ok_or(FixtureError::InvalidFixtureKey)?;
    let orchard_fvk = orchard::keys::FullViewingKey::from(&orchard_key);
    let orchard_address = orchard_fvk.address_at(0u32, orchard::keys::Scope::External);
    let output = coinbase
        .outputs()
        .into_iter()
        .nth(1)
        .ok_or_else(|| FixtureError::Invariant("P2SH funding output missing".into()))?;
    let total = Zatoshis::try_from(output.value)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let third = Zatoshis::from_u64(u64::from(total) / 3)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let ironwood_value = Zatoshis::from_u64(u64::from(total) - 2 * u64::from(third))
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let (signing_set, redeem_script) = p2sh_signing_set_and_redeem_script(0x41)?;
    let redeem_script = FromChain::parse(&Code(redeem_script))
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(sapling_crypto::Anchor::empty_tree()),
            orchard_anchor: Some(orchard::Anchor::empty_tree()),
            ironwood_anchor: Some(orchard::Anchor::empty_tree()),
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_transparent_p2sh_input(
            redeem_script,
            OutPoint::new(coinbase.hash().0, 1),
            TxOut::new(
                total,
                zcash_transparent::address::Script(Code(
                    output.lock_script.as_raw_bytes().to_vec(),
                )),
            ),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_sapling_output::<Infallible>(None, sapling_address, third, MemoBytes::empty())
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_orchard_change_output::<Infallible>(
            orchard_fvk.clone(),
            None,
            orchard_address,
            third,
            MemoBytes::empty(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_ironwood_output::<Infallible>(
            None,
            orchard_address,
            ironwood_value,
            MemoBytes::empty(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let built = builder
        .build(
            &signing_set,
            &[],
            &[orchard::keys::SpendAuthorizingKey::from(&orchard_key)],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let sapling_dfvk = sapling_key.to_diversifiable_full_viewing_key();
    let sapling_ivk = sapling_crypto::note_encryption::PreparedIncomingViewingKey::new(
        &sapling_dfvk.fvk().vk.ivk(),
    );
    let sapling_bundle = built
        .transaction()
        .sapling_bundle()
        .ok_or_else(|| FixtureError::Invariant("local Sapling funding bundle absent".into()))?;
    let sapling_position = built.sapling_meta().output_index(0).ok_or_else(|| {
        FixtureError::Invariant("local Sapling funding output metadata absent".into())
    })?;
    let sapling_note = sapling_bundle
        .shielded_outputs()
        .get(sapling_position)
        .and_then(|output| {
            try_sapling_note_decryption(&sapling_ivk, output, Zip212Enforcement::On)
                .map(|(note, _, _)| note)
        })
        .ok_or_else(|| {
            FixtureError::Invariant("could not decrypt local Sapling funding note".into())
        })?;
    let sapling_witness = funding_witness(
        sapling_bundle
            .shielded_outputs()
            .iter()
            .map(|output| SaplingNode::from_cmu(output.cmu())),
        sapling_position,
    )?;
    let sapling_anchor = sapling_witness.root().into();
    let sapling_path = sapling_witness.path().ok_or_else(|| {
        FixtureError::Invariant("local Sapling funding authentication path absent".into())
    })?;

    let orchard_ivk = orchard::keys::PreparedIncomingViewingKey::new(
        &orchard_fvk.to_ivk(orchard::keys::Scope::External),
    );
    let orchard_bundle = built
        .transaction()
        .orchard_bundle()
        .ok_or_else(|| FixtureError::Invariant("local Orchard funding bundle absent".into()))?;
    let orchard_position = built.orchard_meta().output_action_index(0).ok_or_else(|| {
        FixtureError::Invariant("local Orchard funding output metadata absent".into())
    })?;
    let orchard_note = orchard_bundle
        .actions()
        .get(orchard_position)
        .and_then(|action| {
            let domain = orchard::note_encryption::OrchardDomain::for_action(action);
            try_note_decryption(&domain, &orchard_ivk, action).map(|(note, _, _)| note)
        })
        .ok_or_else(|| {
            FixtureError::Invariant("could not decrypt local Orchard funding note".into())
        })?;
    let orchard_witness = funding_witness(
        orchard_bundle
            .actions()
            .iter()
            .map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())),
        orchard_position,
    )?;
    let orchard_anchor = orchard_witness.root().into();
    let orchard_path = orchard_witness
        .path()
        .ok_or_else(|| {
            FixtureError::Invariant("local Orchard funding authentication path absent".into())
        })?
        .into();
    let ironwood_bundle = built
        .transaction()
        .ironwood_bundle()
        .ok_or_else(|| FixtureError::Invariant("local Ironwood funding bundle absent".into()))?;
    let ironwood_position = built
        .ironwood_meta()
        .output_action_index(0)
        .ok_or_else(|| {
            FixtureError::Invariant("local Ironwood funding output metadata absent".into())
        })?;
    let ironwood_note = ironwood_bundle
        .actions()
        .get(ironwood_position)
        .and_then(|action| {
            let domain = orchard::note_encryption::IronwoodDomain::for_action(action);
            try_note_decryption(&domain, &orchard_ivk, action).map(|(note, _, _)| note)
        })
        .ok_or_else(|| {
            FixtureError::Invariant("could not decrypt local Ironwood funding note".into())
        })?;
    let ironwood_witness = funding_witness(
        ironwood_bundle
            .actions()
            .iter()
            .map(|action| orchard::tree::MerkleHashOrchard::from_cmx(action.cmx())),
        ironwood_position,
    )?;
    let ironwood_anchor = ironwood_witness.root().into();
    let ironwood_path = ironwood_witness
        .path()
        .ok_or_else(|| {
            FixtureError::Invariant("local Ironwood funding authentication path absent".into())
        })?
        .into();

    let mut raw = Vec::new();
    built
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(ShieldedFunding {
        transaction: Arc::new(Transaction::zcash_deserialize(raw.as_slice())?),
        sapling_key,
        sapling_note,
        sapling_path,
        sapling_anchor,
        sapling_value: third,
        orchard_key,
        orchard_note,
        orchard_path,
        orchard_anchor,
        orchard_value: third,
        ironwood_note,
        ironwood_path,
        ironwood_anchor,
        ironwood_value,
        total,
    })
}

fn shielded_spend_transaction(
    funding: &ShieldedFunding,
    height: Height,
    domain: u8,
) -> Result<Arc<Transaction>, FixtureError> {
    let sapling_dfvk = funding.sapling_key.to_diversifiable_full_viewing_key();
    let orchard_fvk = orchard::keys::FullViewingKey::from(&funding.orchard_key);
    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(funding.sapling_anchor),
            orchard_anchor: Some(funding.orchard_anchor),
            ironwood_anchor: Some(funding.ironwood_anchor),
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_sapling_spend::<Infallible>(
            sapling_dfvk.fvk().clone(),
            funding.sapling_note.clone(),
            funding.sapling_path.clone(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_orchard_spend::<Infallible>(
            orchard_fvk.clone(),
            funding.orchard_note,
            funding.orchard_path.clone(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_ironwood_spend::<Infallible>(
            orchard_fvk,
            funding.ironwood_note,
            funding.ironwood_path.clone(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_transparent_output(
            &TransparentAddress::PublicKeyHash([domain; 20]),
            funding.total,
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let orchard_sak = orchard::keys::SpendAuthorizingKey::from(&funding.orchard_key);
    let transaction = builder
        .build(
            &TransparentSigningSet::new(),
            std::slice::from_ref(&funding.sapling_key),
            &[orchard_sak],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(Arc::new(Transaction::zcash_deserialize(raw.as_slice())?))
}

fn shielded_v5_sapling_orchard_spend_transaction(
    funding: &ShieldedFunding,
    height: Height,
    domain: u8,
) -> Result<Arc<Transaction>, FixtureError> {
    let sapling_dfvk = funding.sapling_key.to_diversifiable_full_viewing_key();
    let orchard_fvk = orchard::keys::FullViewingKey::from(&funding.orchard_key);
    let total =
        Zatoshis::from_u64(u64::from(funding.sapling_value) + u64::from(funding.orchard_value))
            .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(funding.sapling_anchor),
            orchard_anchor: Some(funding.orchard_anchor),
            ironwood_anchor: None,
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    builder
        .add_sapling_spend::<Infallible>(
            sapling_dfvk.fvk().clone(),
            funding.sapling_note.clone(),
            funding.sapling_path.clone(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_orchard_spend::<Infallible>(
            orchard_fvk,
            funding.orchard_note,
            funding.orchard_path.clone(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_transparent_output(&TransparentAddress::PublicKeyHash([domain; 20]), total)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .propose_version::<Infallible>(TxVersion::V5)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let orchard_sak = orchard::keys::SpendAuthorizingKey::from(&funding.orchard_key);
    let transaction = builder
        .build(
            &TransparentSigningSet::new(),
            std::slice::from_ref(&funding.sapling_key),
            &[orchard_sak],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    let transaction = Arc::new(Transaction::zcash_deserialize(raw.as_slice())?);
    if transaction.version() != 5
        || u32::from(transaction.consensus_branch_id())
            != u32::from(zcash_protocol::consensus::BranchId::Nu7)
        || transaction.sapling_bundle().is_none()
        || transaction.orchard_bundle().is_none()
        || transaction.ironwood_bundle().is_some()
    {
        return Err(FixtureError::Invariant(
            "locally constructed V5 fixture does not contain only Sapling and Orchard bundles"
                .into(),
        ));
    }
    Ok(transaction)
}

fn shielded_single_pool_spend_transaction(
    funding: &ShieldedFunding,
    height: Height,
    domain: u8,
    pool: ShieldedPool,
    witness_kind: WitnessKind,
) -> Result<Arc<Transaction>, FixtureError> {
    let sapling_unpersisted = if matches!(
        (pool, witness_kind),
        (ShieldedPool::Sapling, WitnessKind::Unpersisted)
    ) {
        Some(sapling_unpersisted_witness(&funding.sapling_note)?)
    } else {
        None
    };
    let orchard_unpersisted = if matches!(
        (pool, witness_kind),
        (ShieldedPool::Orchard, WitnessKind::Unpersisted)
    ) {
        Some(orchard_unpersisted_witness(&funding.orchard_note)?)
    } else {
        None
    };
    let ironwood_unpersisted = if matches!(
        (pool, witness_kind),
        (ShieldedPool::Ironwood, WitnessKind::Unpersisted)
    ) {
        Some(orchard_unpersisted_witness(&funding.ironwood_note)?)
    } else {
        None
    };
    let sapling_anchor = sapling_unpersisted
        .as_ref()
        .map(|(anchor, _)| *anchor)
        .unwrap_or(funding.sapling_anchor);
    let orchard_anchor = orchard_unpersisted
        .as_ref()
        .map(|(anchor, _)| *anchor)
        .unwrap_or(funding.orchard_anchor);
    let ironwood_anchor = ironwood_unpersisted
        .as_ref()
        .map(|(anchor, _)| *anchor)
        .unwrap_or(funding.ironwood_anchor);
    let sapling_dfvk = funding.sapling_key.to_diversifiable_full_viewing_key();
    let orchard_fvk = orchard::keys::FullViewingKey::from(&funding.orchard_key);
    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Standard {
            sapling_anchor: Some(sapling_anchor),
            orchard_anchor: Some(orchard_anchor),
            ironwood_anchor: Some(ironwood_anchor),
            orchard_padding: BundlePadding::UNPADDED,
            ironwood_padding: BundlePadding::UNPADDED,
        },
    );
    let value = match pool {
        ShieldedPool::Sapling => {
            let path = sapling_unpersisted
                .as_ref()
                .map(|(_, path)| path.clone())
                .unwrap_or_else(|| funding.sapling_path.clone());
            builder
                .add_sapling_spend::<Infallible>(
                    sapling_dfvk.fvk().clone(),
                    funding.sapling_note.clone(),
                    path,
                )
                .map_err(|error| FixtureError::Transaction(error.to_string()))?;
            funding.sapling_value
        }
        ShieldedPool::Orchard => {
            let path = orchard_unpersisted
                .as_ref()
                .map(|(_, path)| path.clone())
                .unwrap_or_else(|| funding.orchard_path.clone());
            builder
                .add_orchard_spend::<Infallible>(orchard_fvk.clone(), funding.orchard_note, path)
                .map_err(|error| FixtureError::Transaction(error.to_string()))?;
            funding.orchard_value
        }
        ShieldedPool::Ironwood => {
            let path = ironwood_unpersisted
                .as_ref()
                .map(|(_, path)| path.clone())
                .unwrap_or_else(|| funding.ironwood_path.clone());
            builder
                .add_ironwood_spend::<Infallible>(orchard_fvk, funding.ironwood_note, path)
                .map_err(|error| FixtureError::Transaction(error.to_string()))?;
            funding.ironwood_value
        }
    };
    builder
        .add_transparent_output(&TransparentAddress::PublicKeyHash([domain; 20]), value)
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let sapling_key = matches!(pool, ShieldedPool::Sapling).then(|| funding.sapling_key.clone());
    let orchard_sak = (!matches!(pool, ShieldedPool::Sapling))
        .then(|| orchard::keys::SpendAuthorizingKey::from(&funding.orchard_key));
    let transaction = builder
        .build(
            &TransparentSigningSet::new(),
            match &sapling_key {
                Some(key) => std::slice::from_ref(key),
                None => &[],
            },
            match &orchard_sak {
                Some(key) => std::slice::from_ref(key),
                None => &[],
            },
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(Arc::new(Transaction::zcash_deserialize(raw.as_slice())?))
}

fn funding_witness<H: incrementalmerkletree::Hashable + Clone>(
    mut commitments: impl Iterator<Item = H>,
    position: usize,
) -> Result<IncrementalWitness<H, 32>, FixtureError> {
    let mut tree = CommitmentTree::<H, 32>::empty();
    for _ in 0..=position {
        let node = commitments.next().ok_or_else(|| {
            FixtureError::Invariant("funding metadata points outside the commitment list".into())
        })?;
        tree.append(node)
            .map_err(|()| FixtureError::Invariant("funding commitment tree overflow".into()))?;
    }
    let mut witness = IncrementalWitness::from_tree(tree)
        .ok_or_else(|| FixtureError::Invariant("funding witness unavailable".into()))?;
    for node in commitments {
        witness
            .append(node)
            .map_err(|()| FixtureError::Invariant("funding witness overflow".into()))?;
    }
    Ok(witness)
}

fn sapling_unpersisted_witness(
    note: &sapling_crypto::Note,
) -> Result<(sapling_crypto::Anchor, sapling_crypto::MerklePath), FixtureError> {
    let node = SaplingNode::from_cmu(&note.cmu());
    let mut tree = CommitmentTree::<SaplingNode, 32>::empty();
    tree.append(node)
        .map_err(|()| FixtureError::Invariant("Sapling unpersisted tree overflow".into()))?;
    let mut witness = IncrementalWitness::from_tree(tree)
        .ok_or_else(|| FixtureError::Invariant("Sapling unpersisted witness unavailable".into()))?;
    witness
        .append(node)
        .map_err(|()| FixtureError::Invariant("Sapling unpersisted witness overflow".into()))?;
    let anchor = witness.root().into();
    let path = witness
        .path()
        .ok_or_else(|| FixtureError::Invariant("Sapling unpersisted path unavailable".into()))?;
    Ok((anchor, path))
}

fn orchard_unpersisted_witness(
    note: &orchard::Note,
) -> Result<(orchard::Anchor, orchard::tree::MerklePath), FixtureError> {
    let cmx: orchard::note::ExtractedNoteCommitment = note.commitment().into();
    let node = orchard::tree::MerkleHashOrchard::from_cmx(&cmx);
    let mut tree = CommitmentTree::<orchard::tree::MerkleHashOrchard, 32>::empty();
    tree.append(node)
        .map_err(|()| FixtureError::Invariant("Orchard unpersisted tree overflow".into()))?;
    let mut witness = IncrementalWitness::from_tree(tree)
        .ok_or_else(|| FixtureError::Invariant("Orchard unpersisted witness unavailable".into()))?;
    witness
        .append(node)
        .map_err(|()| FixtureError::Invariant("Orchard unpersisted witness overflow".into()))?;
    let anchor = witness.root().into();
    let path = witness
        .path()
        .ok_or_else(|| FixtureError::Invariant("Orchard unpersisted path unavailable".into()))?
        .into();
    Ok((anchor, path))
}

fn shielded_coinbase_transaction(
    height: Height,
    domain: u8,
    parent_pools: ValueBalance<NonNegative>,
) -> Result<Arc<Transaction>, FixtureError> {
    let reward = miner_reward(height, parent_pools)?;
    let sapling_value = Zatoshis::from_u64(u64::from(reward) / 2)
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let ironwood_value = Zatoshis::from_u64(u64::from(reward) - u64::from(sapling_value))
        .map_err(|error| FixtureError::Subsidy(error.to_string()))?;
    let sapling_key = sapling_crypto::zip32::ExtendedSpendingKey::master(&[domain; 32])
        .ok_or(FixtureError::InvalidFixtureKey)?;
    let (_, sapling_address) = sapling_key.default_address();
    let orchard_key = Option::<orchard::keys::SpendingKey>::from(
        orchard::keys::SpendingKey::from_bytes([domain; 32]),
    )
    .ok_or(FixtureError::InvalidFixtureKey)?;
    let orchard_fvk = orchard::keys::FullViewingKey::from(&orchard_key);
    let ironwood_address = orchard_fvk.address_at(0u32, orchard::keys::Scope::External);

    let mut builder = Builder::new(
        profile::network(),
        BlockHeight::from_u32(height.0),
        BuildConfig::Coinbase { miner_data: None },
    );
    builder
        .add_sapling_output::<Infallible>(
            Some(sapling_crypto::keys::OutgoingViewingKey([0; 32])),
            sapling_address,
            sapling_value,
            MemoBytes::empty(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    builder
        .add_ironwood_output::<Infallible>(
            Some(orchard::keys::OutgoingViewingKey::from([0; 32])),
            ironwood_address,
            ironwood_value,
            MemoBytes::empty(),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;

    let transaction = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([domain; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .map_err(|error| FixtureError::Transaction(error.to_string()))?;
    let mut raw = Vec::new();
    transaction
        .transaction()
        .write(&mut raw)
        .map_err(FixtureError::Serialize)?;
    let transaction = Arc::new(Transaction::zcash_deserialize(raw.as_slice())?);
    zebra_consensus::transaction::check::coinbase_outputs_are_decryptable(
        &transaction,
        profile::network(),
        height,
    )
    .map_err(|error| {
        FixtureError::Invariant(format!(
            "locally constructed shielded coinbase is not zero-OVK recoverable: {error}"
        ))
    })?;
    Ok(transaction)
}

fn make_candidate(
    parent_hash: Hash,
    parent_history_root: ChainHistoryMmrRootHash,
    difficulty_threshold: CompactDifficulty,
    transactions: Vec<Arc<Transaction>>,
    time: DateTime<Utc>,
) -> Result<Block, FixtureError> {
    let mut block = block_with_header(
        parent_hash,
        parent_history_root,
        difficulty_threshold,
        transactions,
        time,
    )?;
    mine_header(&mut block)?;
    Ok(block)
}

fn block_with_header(
    parent_hash: Hash,
    parent_history_root: ChainHistoryMmrRootHash,
    difficulty_threshold: CompactDifficulty,
    transactions: Vec<Arc<Transaction>>,
    time: DateTime<Utc>,
) -> Result<Block, FixtureError> {
    let mut block = Block {
        header: Arc::new(Header {
            version: 4,
            previous_block_hash: parent_hash,
            merkle_root: transactions
                .iter()
                .map(|transaction| transaction.hash())
                .collect(),
            commitment_bytes: [0; 32].into(),
            time,
            difficulty_threshold,
            nonce: [0; 32].into(),
            solution: Solution::for_proposal(),
        }),
        transactions,
    };
    let commitment = ChainHistoryBlockTxAuthCommitmentHash::from_commitments(
        &parent_history_root,
        &block.auth_data_root(),
    );
    let commitment_bytes: [u8; 32] = commitment.into();
    Arc::make_mut(&mut block.header).commitment_bytes = commitment_bytes.into();
    Ok(block)
}
fn invalid_p2sh_script_control(
    raw: &[u8],
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let mut block = (*parsed).clone();
    let spend = block
        .transactions
        .get(1)
        .ok_or_else(|| FixtureError::Invariant("P2SH fixture has no spend transaction".into()))?
        .as_ref()
        .clone();
    let mut inputs = spend.inputs();
    let Some(zebra_chain::transparent::Input::PrevOut { unlock_script, .. }) = inputs.first_mut()
    else {
        return Err(FixtureError::Invariant(
            "P2SH fixture spend has no transparent previous output".into(),
        ));
    };
    let mut script = unlock_script.as_raw_bytes().to_vec();
    let byte = script
        .get_mut(2)
        .ok_or_else(|| FixtureError::Invariant("P2SH signature script is too short".into()))?;
    *byte ^= 1;
    *unlock_script = zebra_chain::transparent::Script::new(&script);
    block.transactions[1] = Arc::new(spend.with_transparent_inputs(inputs));
    recommit_header(&mut block, parent_history_root);
    mine_header(&mut block)?;
    Ok(block)
}

fn duplicate_nullifier_control(
    context: &SourceCandidateContext,
    funding: &ShieldedFunding,
    pool: ShieldedPool,
    domain: u8,
) -> Result<Block, FixtureError> {
    make_candidate(
        context.parent_hash,
        context.parent_history_root,
        context.expected_difficulty,
        vec![
            coinbase_transaction(context.candidate_height, domain, context.parent_pools)?,
            shielded_single_pool_spend_transaction(
                funding,
                context.candidate_height,
                domain.wrapping_add(1),
                pool,
                WitnessKind::Existing,
            )?,
            shielded_single_pool_spend_transaction(
                funding,
                context.candidate_height,
                domain.wrapping_add(2),
                pool,
                WitnessKind::Existing,
            )?,
        ],
        context.time,
    )
}

fn coinbase_recovery_control(
    raw: &[u8],
    height: Height,
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let coinbase = parsed.transactions.first().ok_or_else(|| {
        FixtureError::Invariant("shielded coinbase fixture has no transaction".into())
    })?;
    let out_ciphertext = coinbase
        .sapling_bundle()
        .and_then(|bundle| bundle.shielded_outputs().first())
        .map(|output| output.out_ciphertext().to_vec())
        .ok_or_else(|| FixtureError::Invariant("shielded coinbase has no Sapling output".into()))?;
    let block = mutate_unique_transaction_field(
        raw,
        0,
        &out_ciphertext,
        parent_history_root,
        "shielded coinbase Sapling out ciphertext",
    )?;
    let transaction = block
        .transactions
        .first()
        .ok_or_else(|| FixtureError::Invariant("mutated shielded coinbase missing".into()))?;
    if zebra_consensus::transaction::check::coinbase_outputs_are_decryptable(
        transaction,
        profile::network(),
        height,
    )
    .is_ok()
    {
        return Err(FixtureError::Invariant(
            "mutated shielded coinbase remained zero-OVK decryptable".into(),
        ));
    }
    Ok(block)
}

fn invalid_modern_crypto_control(
    raw: &[u8],
    parent_history_root: ChainHistoryMmrRootHash,
    mutation: ModernMutation,
) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(1)
        .ok_or_else(|| FixtureError::Invariant("modern fixture has no spend transaction".into()))?;
    let (field, label) = match mutation {
        ModernMutation::SaplingProof => (
            transaction
                .sapling_bundle()
                .and_then(|bundle| bundle.shielded_spends().first())
                .map(|spend| spend.zkproof().to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant("modern fixture has no Sapling proof".into())
                })?,
            "Sapling spend proof",
        ),
        ModernMutation::SaplingSpendAuthorization => (
            transaction
                .sapling_bundle()
                .and_then(|bundle| bundle.shielded_spends().first())
                .map(|spend| <[u8; 64]>::from(*spend.spend_auth_sig()).to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant(
                        "modern fixture has no Sapling authorizing signature".into(),
                    )
                })?,
            "Sapling spend authorizing signature",
        ),
        ModernMutation::OrchardProof => (
            transaction
                .orchard_bundle()
                .map(|bundle| bundle.authorization().proof().as_ref().to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant("modern fixture has no Orchard proof".into())
                })?,
            "Orchard proof",
        ),
        ModernMutation::OrchardSpendAuthorization => (
            transaction
                .orchard_bundle()
                .map(|bundle| bundle.actions().first())
                .map(|action| <[u8; 64]>::from(action.authorization()).to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant(
                        "modern fixture has no Orchard authorizing signature".into(),
                    )
                })?,
            "Orchard action authorizing signature",
        ),
        ModernMutation::IronwoodProof => (
            transaction
                .ironwood_bundle()
                .map(|bundle| bundle.authorization().proof().as_ref().to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant("modern fixture has no Ironwood proof".into())
                })?,
            "Ironwood proof",
        ),
        ModernMutation::IronwoodSpendAuthorization => (
            transaction
                .ironwood_bundle()
                .map(|bundle| bundle.actions().first())
                .map(|action| <[u8; 64]>::from(action.authorization()).to_vec())
                .ok_or_else(|| {
                    FixtureError::Invariant(
                        "modern fixture has no Ironwood authorizing signature".into(),
                    )
                })?,
            "Ironwood action authorizing signature",
        ),
    };
    mutate_unique_transaction_field(raw, 1, &field, parent_history_root, label)
}

fn mutate_unique_transaction_field(
    raw: &[u8],
    transaction_index: usize,
    field: &[u8],
    parent_history_root: ChainHistoryMmrRootHash,
    label: &str,
) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let transaction = parsed
        .transactions
        .get(transaction_index)
        .ok_or_else(|| FixtureError::Invariant(format!("{label} transaction missing")))?;
    let transaction_bytes = serialize_transaction(transaction)?;
    let transaction_offset = unique_subslice_offset(raw, &transaction_bytes, "transaction")?;
    let field_offset = unique_subslice_offset(&transaction_bytes, field, label)?;

    let mut mutated = raw.to_vec();
    for field_index in 0..field.len() {
        let index = transaction_offset + field_offset + field_index;
        mutated[index] ^= 1;
        if let Ok(parsed) = parse_block(&mutated) {
            let mut block = (*parsed).clone();
            recommit_header(&mut block, parent_history_root);
            mine_header(&mut block)?;
            return Ok(block);
        }
        mutated[index] ^= 1;
    }

    Err(FixtureError::Invariant(format!(
        "no canonical one-byte mutation was available for {label}"
    )))
}

fn unique_subslice_offset(
    haystack: &[u8],
    needle: &[u8],
    label: &str,
) -> Result<usize, FixtureError> {
    if needle.is_empty() {
        return Err(FixtureError::Invariant(format!("{label} field is empty")));
    }

    let mut offset = None;
    for (candidate_offset, candidate) in haystack.windows(needle.len()).enumerate() {
        if candidate == needle && offset.replace(candidate_offset).is_some() {
            return Err(FixtureError::Invariant(format!(
                "{label} bytes are not unique in their serialized transaction"
            )));
        }
    }
    offset.ok_or_else(|| FixtureError::Invariant(format!("{label} bytes not found")))
}

fn serialize_transaction(transaction: &Transaction) -> Result<Vec<u8>, FixtureError> {
    let mut raw = Vec::new();
    transaction
        .zcash_serialize(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(raw)
}

fn mine_header(block: &mut Block) -> Result<(), FixtureError> {
    let solved_headers =
        Solution::solve(*block.header, || Ok(())).map_err(|_| FixtureError::SolverCancelled)?;
    let solved_header = solved_headers
        .into_iter()
        .next()
        .ok_or_else(|| FixtureError::Invariant("Equihash returned no solutions".into()))?;
    block.header = Arc::new(solved_header);
    Ok(())
}

fn invalid_compact_target_control(raw: &[u8], invalid_bits: u32) -> Result<Block, FixtureError> {
    const DIFFICULTY_OFFSET: usize = 4 + 32 + 32 + 32 + 4;
    let mut mutated = raw.to_vec();
    let target = mutated
        .get_mut(DIFFICULTY_OFFSET..DIFFICULTY_OFFSET + 4)
        .ok_or_else(|| FixtureError::Invariant("candidate header has no compact target".into()))?;
    target.copy_from_slice(&invalid_bits.to_le_bytes());
    let parsed = parse_block(&mutated)?;
    let mut block = (*parsed).clone();
    let header = Arc::make_mut(&mut block.header);
    let mut serialized = Vec::new();
    header
        .zcash_serialize(&mut serialized)
        .map_err(FixtureError::Serialize)?;
    let input = &serialized[..Solution::INPUT_LENGTH];
    let mut next_nonce = Some(0_u64);
    loop {
        // The upstream combined miner filters compact targets. These controls
        // deliberately violate that filter, but still need genuine Equihash.
        let solutions = equihash::tromp::solve_200_9(input, || {
            let nonce = next_nonce?;
            next_nonce = nonce.checked_add(1);
            header.nonce[..8].copy_from_slice(&nonce.to_le_bytes());
            Some(*header.nonce)
        });
        if solutions.is_empty() {
            return Err(FixtureError::DifficultyNonceExhausted);
        }
        for solution in solutions {
            header.solution = Solution::from_bytes(&solution).map_err(|error| {
                FixtureError::Invariant(format!("Equihash solver encoding: {error}"))
            })?;
            if header.solution.check(header).is_ok() {
                return Ok(block);
            }
        }
    }
}

fn invalid_equihash_control(raw: &[u8]) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let mut block = (*parsed).clone();
    let height = block
        .coinbase_height()
        .ok_or_else(|| FixtureError::Invariant("positive fixture has no coinbase height".into()))?;
    let header = Arc::make_mut(&mut block.header);
    header.solution = Solution::for_proposal();

    for nonce in 0..=u64::MAX {
        header.nonce[..8].copy_from_slice(&nonce.to_le_bytes());
        let hash = header.hash();
        if zebra_consensus::block::check::difficulty_is_valid(
            header,
            profile::network(),
            &height,
            &hash,
        )
        .is_ok()
        {
            return Ok(block);
        }
    }

    Err(FixtureError::DifficultyNonceExhausted)
}

fn invalid_ironwood_binding_control(
    raw: &[u8],
    parent_history_root: ChainHistoryMmrRootHash,
) -> Result<Block, FixtureError> {
    let mut mutated = raw.to_vec();
    let start = mutated
        .len()
        .checked_sub(64)
        .ok_or(FixtureError::BindingSignatureMutation)?;

    // V6 encodes the Ironwood binding signature last. Select the first one-byte
    // alteration Zebra still accepts as canonical, then recompute only the
    // header's auth commitment and real PoW. The signature itself stays invalid.
    for index in start..mutated.len() {
        mutated[index] ^= 1;
        if let Ok(parsed) = parse_block(&mutated) {
            let mut block = (*parsed).clone();
            recommit_header(&mut block, parent_history_root);
            mine_header(&mut block)?;
            return Ok(block);
        }
        mutated[index] ^= 1;
    }

    Err(FixtureError::BindingSignatureMutation)
}

fn invalid_commitment_control(raw: &[u8]) -> Result<Block, FixtureError> {
    let parsed = parse_block(raw)?;
    let mut block = (*parsed).clone();
    let header = Arc::make_mut(&mut block.header);
    header.commitment_bytes[0] ^= 1;
    header.solution = Solution::for_proposal();
    mine_header(&mut block)?;
    Ok(block)
}

fn recommit_header(block: &mut Block, parent_history_root: ChainHistoryMmrRootHash) {
    let merkle_root = block
        .transactions
        .iter()
        .map(|transaction| transaction.hash())
        .collect();
    let commitment = ChainHistoryBlockTxAuthCommitmentHash::from_commitments(
        &parent_history_root,
        &block.auth_data_root(),
    );
    let commitment_bytes: [u8; 32] = commitment.into();
    let header = Arc::make_mut(&mut block.header);
    header.merkle_root = merkle_root;
    header.commitment_bytes = commitment_bytes.into();
    header.solution = Solution::for_proposal();
}

fn serialize_block(block: &Block) -> Result<Vec<u8>, FixtureError> {
    let mut raw = Vec::new();
    block
        .zcash_serialize(&mut raw)
        .map_err(FixtureError::Serialize)?;
    Ok(raw)
}
