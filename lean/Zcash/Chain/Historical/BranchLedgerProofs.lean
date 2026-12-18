module

public import Zcash.Chain.Historical.BranchHistoryProofs
public import Zcash.Chain.Historical.BranchJournal
public import Zcash.Chain.Historical.PoolCompositionProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical.PoolLedger

/-- The accounting and MMR interpretations belong to the actual retained cut.
The monetary law includes the stored seed credit and permitted underclaims;
it does not assert that earlier unclaims funded the seed. -/
theorem BranchHistory.ledgerEpoch {sha hash sinsemilla pedersen path}
    (history : BranchHistory sha hash sinsemilla pedersen path) :
    AcceptedHistory path.state ∧
      CheckedHistory.HistoryOf hash (occurrences path) path.state ∧
      SourceMonetaryHistory path.state ∧
      CertifiedParent sha hash ((occurrences path).map recordedBlock) path.state :=
  history.mixed.poolHistory

/-- At each edge the checked, original-byte observation supplies the actual
prepared step and all pool installation rules, including the independent
Orchard and Ironwood coordinates. Receipt shape is not authorization truth. -/
theorem Observed.ledgerStep {sha hash sinsemilla pedersen e}
    (observation : Observed sha hash sinsemilla pedersen e)
    (parent : AcceptedHistory e.before) :
    SourceMixedPoolComposition sha hash e.before e.source.raw e.source.receivedAt e.result ∧
      SourceLedgerDelta e.before e.result.commitments.projection.block
        e.result.prepared.feeTotal e.after :=
  observation.note.observation.poolComposition parent

/-- Both reserve recurrences use the same checked fee total. The logical law
is restricted to an active successor; its predecessor projection must not be
mistaken for a second stored seed. -/
theorem Observed.reserveStep {sha hash sinsemilla pedersen e}
    (observation : Observed sha hash sinsemilla pedersen e)
    (parent : AcceptedHistory e.before) :
    e.after.nsmValueBalance - e.before.nsmValueBalance =
      sourceNsmFeeContribution e.before.profile.consensus (e.before.height + 1) e.result.prepared.feeTotal -
        sourceAdditionalBlockSubsidy e.before.profile.consensus (e.before.height + 1)
          e.before.nsmValueBalance +
        (storedNsmSeedCredit e.before.profile.consensus (e.before.height + 1) -
          storedNsmSeedCredit e.before.profile.consensus e.before.height) ∧
    (sourceNsmActive e.before.profile.consensus (e.before.height + 1) = true →
      e.after.logicalNsmValueBalance - e.before.logicalNsmValueBalance =
        sourceNsmFeeContribution e.before.profile.consensus (e.before.height + 1) e.result.prepared.feeTotal -
          sourceAdditionalBlockSubsidy e.before.profile.consensus (e.before.height + 1)
            e.before.nsmValueBalance) := by
  have step := (observation.ledgerStep parent).1.accepted
  exact ⟨step.stored_nsm_delta, step.logical_nsm_delta⟩

/-- Full journal equivalence preserves the issued ledger, the stored and
logical reserve, the full history epoch, and the original-byte prefix.
In particular the predecessor's logical seed is read from the restored
profile, height and stored reserve, rather than inserted again. -/
theorem ConsensusEq.ledgerEpoch {a b : State} (same : ConsensusEq a b) :
    trackedLedgerValue a = trackedLedgerValue b ∧
    a.nsmValueBalance = b.nsmValueBalance ∧
    a.logicalNsmValueBalance = b.logicalNsmValueBalance ∧
    a.history = b.history ∧ a.prefix.toList = b.prefix.toList := by
  rcases same with ⟨profile, height, _, _, _, _, sprout, sapling, orchard, ironwood,
    history, transparent, deferred, reserve, ancestry⟩
  rcases sprout with ⟨_, _, _, sprout⟩
  rcases sapling with ⟨_, _, _, _, sapling⟩
  rcases orchard with ⟨_, _, _, _, orchard⟩
  rcases ironwood with ⟨_, _, _, _, ironwood⟩
  refine ⟨?_, reserve, ?_, history, ancestry⟩
  · simp only [trackedLedgerValue, transparent, sprout, sapling, orchard, ironwood, deferred]
  · simp only [State.logicalNsmValueBalance, profile, height, reserve]

/-- The activation predecessor has a logical seed in addition to the stored
value. This equation does not modify storage or presuppose a zero reserve. -/
theorem logicalReservePredecessor (state : State) {parameters activation}
    (scheduled : state.profile.consensus.nu7 = some parameters)
    (activationScheduled : state.profile.consensus.activations.nu7 = some activation)
    (predecessor : state.height = activation - 1) :
    state.logicalNsmValueBalance = state.nsmValueBalance + parameters.initialNsmValueBalance := by
  simp [State.logicalNsmValueBalance, scheduled, activationScheduled,
    Zcash.Accounting.Historical.nsmLogicalReserve, predecessor]

/-- At activation the stored value is read without a second logical seed. -/
theorem logicalReserveActivation (state : State) {parameters activation}
    (scheduled : state.profile.consensus.nu7 = some parameters)
    (activationScheduled : state.profile.consensus.activations.nu7 = some activation)
    (positive : 1 ≤ activation) (atActivation : state.height = activation) :
    state.logicalNsmValueBalance = state.nsmValueBalance := by
  have different : activation ≠ activation - 1 := by omega
  simp [State.logicalNsmValueBalance, scheduled, activationScheduled,
    Zcash.Accounting.Historical.nsmLogicalReserve, atActivation, different]

/-- At the source-checked reset, the old history is used in the commitment,
the new epoch begins with one leaf, and Orchard and Ironwood obey their own
pool installation laws rather than being reset as a consequence of the MMR. -/
theorem Observed.epochPoolEffects {sha hash sinsemilla pedersen e}
    (observation : Observed sha hash sinsemilla pedersen e)
    (parent : AcceptedHistory e.before) :
    ∃ completion,
      SourceCompletionEffects e.result.prepared completion e.after ∧
      SourceOrchardEffects e.result.prepared completion e.after ∧
      SourceIronwoodEffects e.result.prepared completion e.after ∧
      SourceOrchardEpochCommitmentBeforeReset e.result.prepared completion e.after := by
  obtain ⟨completion, _, rules⟩ := (observation.ledgerStep parent).1.accepted.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, orchard, _, _, _, _, epoch, ironwood, _⟩ := rules
  exact ⟨completion, effects, orchard, ironwood, epoch⟩

/-- A forward suffix consists of observations of the actual edges in order,
not caller-supplied alleged post-states. All four interpretations are fixed. -/
inductive Forward (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) : Path → List Edge → Path → Prop where
  | here : Forward sha hash sinsemilla pedersen base [] base
  | next : Forward sha hash sinsemilla pedersen base earlier parent →
      Observed sha hash sinsemilla pedersen ⟨issued, source, parent.state, result⟩ →
      Forward sha hash sinsemilla pedersen base
        (earlier ++ [⟨issued, source, parent.state, result⟩])
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem Forward.suffix {sha hash sinsemilla pedersen base edges tip}
    (forward : Forward sha hash sinsemilla pedersen base edges tip) : Suffix base edges tip := by
  induction forward with
  | here => exact .here
  | next _ _ ih => exact .next ih

theorem Forward.history {sha hash sinsemilla pedersen base edges tip}
    (forward : Forward sha hash sinsemilla pedersen base edges tip)
    (history : BranchHistory sha hash sinsemilla pedersen base) :
    BranchHistory sha hash sinsemilla pedersen tip := by
  induction forward with
  | here => exact history
  | next _ observation ih => exact .step ih observation

/-- Forward reconstruction inherits the cut's exact history and accounting,
including after an epoch reset; no other pool is implicitly reset. -/
theorem Forward.ledgerEpoch {sha hash sinsemilla pedersen base edges tip}
    (forward : Forward sha hash sinsemilla pedersen base edges tip)
    (history : BranchHistory sha hash sinsemilla pedersen base) :
    CheckedHistory.HistoryOf hash (occurrences tip) tip.state ∧ SourceMonetaryHistory tip.state := by
  have result := (forward.history history).ledgerEpoch
  exact ⟨result.2.1, result.2.2.1⟩

/-- An independent authorization layer. The base is a genuinely sourced
genesis and every extension carries the existing full original-byte native
meaning, not merely a receipt shape or a mixed execution observation. -/
inductive FullSource (primitives : HistoricalPrimitives) : Path → Prop where
  | genesis (raw : ByteArray) (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      GenesisOrigin profile block state → FaithfulBlockProjection primitives raw block →
      SourceHeaderPrimitive primitives (genesisNativeContext raw profile block) receipt →
      FullSource primitives ⟨state, []⟩
  | step {parent : Path} {issued : Nat} {source : Input} {result : MixedBlockValidation.Accepted} :
      FullSource primitives parent →
      SourceRawBlockTransition primitives source.raw parent.state result.commitments.projection.block
        source.receivedAt result.receipts result.after →
      FullSource primitives ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

theorem FullSource.accepted {primitives path} (history : FullSource primitives path) :
    SourceAcceptedHistory primitives path.state := by
  induction history with
  | genesis raw profile block receipt state origin projection header =>
      exact .genesis raw profile block receipt state origin projection header
  | @step parent issued source result _ transition ih =>
      exact .step source.raw parent.state result.commitments.projection.block source.receivedAt
        result.receipts result.after ih transition

/-- Full authorization is conditional on the separate source/native premises;
the branch execution certificate is retained alongside them. -/
theorem BranchHistory.fullSource {sha hash sinsemilla pedersen path primitives}
    (history : BranchHistory sha hash sinsemilla pedersen path)
    (authorization : FullSource primitives path) :
    SourceAcceptedHistory primitives path.state ∧ SourceMonetaryHistory path.state :=
  ⟨authorization.accepted, history.ledgerEpoch.2.2.1⟩

end Zcash.Chain.Historical.Branch
