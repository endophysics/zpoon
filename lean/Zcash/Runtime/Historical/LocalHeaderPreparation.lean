module

public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.AdmissionProofs
import all Zcash.Network.Historical
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch
open WorkerReplay WorkerPreparation
open Zcash.Validation.Historical Zcash.Primitives Zcash.Upgrades.Historical

/-- The original evidence needed before the first contextual header check.
Later transaction, PoW, authorization and completion rules are not premises. -/
structure HeaderPrefix (parent : State) (input : Input) (era : Era)
    (commitments : MixedBlockCommitments.Result) : Prop where
  original : MixedBlockCommitments.Source Sha256.hash Blake2b256.hash (cursor input) commitments
  root : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  shape : SourceBlockShape commitments.projection.block
  shieldedBudget : era = .nu7 → SourceNu7ShieldedBudget commitments.projection.block.transactions
  geometry : ParentGeometry parent (policy parent.profile.consensus (parent.height + 1) era)

theorem header_policy_of_source {parent : State} {era : Era}
    (valid : Zcash.Network.Historical.validDeployment parent.profile = true)
    (scheduled : sourceEraAt parent.profile.consensus (parent.height + 1) = some era)
    (supported : era ≠ .unsupportedNu7) :
    let selected := policy parent.profile.consensus (parent.height + 1) era
    selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ = .selected selected ∧
      MixedBlockValidation.selectNextPolicy parent = .ok selected ∧
      MixedBlockValidation.nu8Preflight parent = false := by
  have atHeight : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era) := by
    rw [selectAt_next, eraAt_matches_source, scheduled]
    cases era <;> first | rfl | exact (supported rfl).elim
  refine ⟨atHeight, ?_, ?_⟩
  · simp only [MixedBlockValidation.selectNextPolicy, selectPolicy, Zcash.Network.Historical.checkDeployment,
      dite_eq_left valid, MixedBlockValidation.candidate, atHeight]
  · cases h : MixedBlockValidation.nu8Preflight parent with
    | false => rfl
    | true => rw [MixedBlockValidation.nu8Preflight_selectAt parent h] at atHeight; cases atHeight

private theorem HeaderPrefix.prepareFromResult {parent input era commitments reason}
    (reached : HeaderPrefix parent input era commitments)
    (atHeight : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era))
    (next : MixedBlockValidation.selectNextPolicy parent =
      .ok (policy parent.profile.consensus (parent.height + 1) era))
    (early : MixedBlockValidation.nu8Preflight parent = false)
    (header : headerChecks parent commitments.projection.block input.receivedAt = .error reason) :
    MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error (.prepare reason) := by
  have shape := reached.shape
  rw [SourceBlockShape, ← source_no_duplicates_iff, source_no_duplicates_matches] at shape
  have transactions : commitments.projection.block.transactions.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr shape.2.1
  have shielded : (era != .nu7) = true ∨ checkNu7ShieldedBudget commitments.projection.block.transactions = true := by
    by_cases inEra : era = .nu7
    · exact .inr ((checkNu7ShieldedBudget_iff_source _).mpr (reached.shieldedBudget inEra))
    · exact .inl (by cases era <;> first | decide | exact (inEra rfl).elim)
  have ordinary : prepareBlock parent commitments.projection.block input.receivedAt = .error reason := by
    simp [prepareBlock, atHeight, require, shape.1, transactions, shape.2.2.1, shape.2.2.2, shielded,
      header, bind, Except.bind]
  simp [MixedBlockValidation.prepareFromResult, early, reached.root, next, reached.geometry.check, ordinary,
    bind, Except.bind, Except.mapError]

/-- Realize the exact original digest schedule, then retain the header failure
when the staged preparation enters the same pure guards. -/
theorem HeaderPrefix.prepareAt {p b c x era commitments reason s}
    (reached : HeaderPrefix c.active.state x era commitments)
    (atHeight : selectAt c.active.state.profile.consensus ⟨⟨c.active.state.height⟩, c.active.state.height + 1⟩ =
      .selected (policy c.active.state.profile.consensus (c.active.state.height + 1) era))
    (next : MixedBlockValidation.selectNextPolicy c.active.state =
      .ok (policy c.active.state.profile.consensus (c.active.state.height + 1) era))
    (early : MixedBlockValidation.nu8Preflight c.active.state = false)
    (header : headerChecks c.active.state commitments.projection.block x.receivedAt = .error reason)
    (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash)
    (localDigests : LocalDigests p b) :
    (prepareM b c x).run s = .ok (.ok (.error (.prepare reason))) s := by
  have small := rawSize_eq reached.original ▸ reached.shape.1
  have decoded := decode_of_source reached.original reached.shape.2.1 small
  obtain ⟨plan, _, wire, framed, _, assembly⟩ := reached.original.projection
  have planned := MixedBlockProjection.planExact_complete wire framed
  have bound := plan_envelope Blake2b256.hash wire framed small
  have viewLength := reached.original.projection.occurrence_lengths
  rw [congrArg MixedBlockProjection.Projection.view assembly] at viewLength
  have nonempty : 0 < plan.view.transactions.length := viewLength.symm ▸ List.length_pos_iff.mpr reached.shape.2.1
  have bounded := block_occurrence_bound wire small
  have count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
    simp [MixedBlockCommitments.checkCount, Nat.ne_of_gt nonempty, Nat.not_lt_of_ge bounded]
  have staged := (MixedBlockCommitments.Staged.decodeExactM_truthful Sha256.hash Blake2b256.hash _ _ b.job
    planned count bound.resource (Sha256.Batch.ideal_truthful Sha256.hash)
    (Blake2b256.Batch.ideal_truthful Blake2b256.hash) commitments).mpr decoded
  have failed := reached.prepareFromResult atHeight next early header
  obtain ⟨t, ran, same⟩ := (WorkerPreparation.decode p b x).2 s (· = s) (localDigests.deliver rfl)
  subst t
  change MixedBlockCommitments.Staged.decodeExactM (m := Id) (Sha256.Batch.ideal Sha256.hash)
    (Blake2b256.Batch.ideal Blake2b256.hash) b.job (cursor x) = .ok commitments at staged
  change MixedBlockCommitments.Staged.decodeExactM b.sha b.blake b.job (cursor x) s = .ok (.ok
      (MixedBlockCommitments.Staged.decodeExactM (m := Id) (Sha256.Batch.ideal p.sha)
        (Blake2b256.Batch.ideal p.blake) b.job (cursor x))) s at ran
  rw [sha, blake, staged] at ran
  unfold cursor at ran
  simp only [prepareM, MixedBlockValidation.prepareExactM, early, Bool.false_eq_true, ↓reduceIte]
  change EST.bind _ _ s = _
  simp only [EST.bind, ran, ExceptT.bindCont, failed]
  rfl

theorem selected_header_refusal_at {providers b c x reason s}
    (full : providers.actionMode = .fullLocal)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.error reason)) s) :
    (selectedChecker providers b c x).run s = .ok (.ok (.error (.prepare reason))) s := by
  have dispatched : (providers.actionMode != .native || providers.localSapling.isSome) = true := by
    rw [full]; rfl
  simp only [selectedChecker, dispatched, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [EST.bind, prepared, ExceptT.bindCont]
  rfl

end Zcash.Runtime.Historical.BranchProbe.LocalSource
