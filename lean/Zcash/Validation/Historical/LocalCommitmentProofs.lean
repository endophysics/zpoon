module

public import Zcash.Validation.Historical.LocalCommitment
public import Zcash.Validation.Historical.Proofs
public import Zcash.Commitments.HistoryAuthorization.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalCommitment

open Zcash.Types (Hash32)
open Zcash.Primitives.Historical
open Zcash.Commitments.Historical (History)
open Zcash.Primitives.Blake2b256 (hash)

/-- The selected job comes from the ordered scope, and the original claim
    equals the independent ZIP-244 relation on that scope's two roots. -/
structure InputSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop where
  bound : Bound scope job
  commitment : ∃ parent combined, scope.prepared.before.history = some parent ∧
    Zcash.Commitments.HistoryAuthorization.Spec hash parent.root scope.commitments.authorizationRoot combined ∧
    scope.prepared.block.commitment = combined

structure Source (scope : MixedBlockValidation.Prepared) (job : Job) (w : Witness) : Prop where
  bound : Bound scope job
  job_eq : w.job = job
  commitment : ∃ parent, scope.prepared.before.history = some parent ∧
    Zcash.Commitments.HistoryAuthorization.Spec hash parent.root scope.commitments.authorizationRoot w.combined ∧
    scope.prepared.block.commitment = w.combined

private theorem check_iff {parent authorization claim combined : Hash32} :
    check parent authorization claim = .ok combined ↔
      Zcash.Commitments.HistoryAuthorization.Spec hash parent authorization combined ∧ claim = combined := by
  change (if claim = Zcash.Commitments.HistoryAuthorization.combine hash parent authorization
      then Except.ok _ else Except.error _) = Except.ok combined ↔
    combined = Zcash.Commitments.HistoryAuthorization.combine hash parent authorization ∧ claim = combined
  split
  · rename_i same
    simp [same, eq_comm]
  · rename_i different
    simp only [reduceCtorEq, false_iff, not_and]
    intro spec claimEq
    exact different (claimEq.trans spec)

attribute [local simp] bind pure Except.bind Except.pure throw MonadExceptOf.throw

/-- The result retains the same parent from before installation, whether or
    not the independent history append policy resets the epoch. -/
theorem produce_sound {scope job w} (ok : produce scope job = .ok w) : Source scope job w := by
  by_cases bound : Bound scope job
  · cases h : scope.prepared.before.history with
    | none => simp [produce, bound, h] at ok
    | some parent =>
      cases result : check parent.root scope.commitments.authorizationRoot scope.prepared.block.commitment with
      | error error => simp [produce, bound, h, result] at ok
      | ok combined =>
        have same : (⟨job, combined⟩ : Witness) = w := by
          simpa [produce, bound, h, result] using ok
        subst w
        exact ⟨bound, rfl, parent, h, check_iff.mp result⟩
  · simp [produce, bound] at ok

theorem produce_complete {scope job} (source : InputSource scope job) :
    ∃ w, produce scope job = .ok w := by
  obtain ⟨parent, combined, history, proof, claim⟩ := source.commitment
  exact ⟨⟨job, combined⟩, by simp [produce, source.bound, history, check_iff.mpr ⟨proof, claim⟩]⟩

theorem Witness.receipt_combined (w : Witness) : w.receipt.blockCommitment = some w.combined := rfl

theorem Source.receipt_shape {scope job w} (source : Source scope job w) :
    successfulReceiptFor scope.prepared job w.receipt = true := by
  have kind : job.kind = .historyAuthCommitment := congrArg Job.kind source.bound.2.1
  simp [successfulReceiptFor, noTreeResult, zeroCryptoCounts, Witness.receipt, source.job_eq, kind]

theorem Source.header {scope job w} (source : Source scope job w) :
    MixedBlockValidation.HeaderSource hash ⟨scope, some w.combined⟩ := by
  obtain ⟨parent, history, spec, claim⟩ := source.commitment
  simpa [MixedBlockValidation.HeaderSource, source.bound.1] using
    (show ∃ p : History, scope.prepared.before.history = some p ∧
      Zcash.Commitments.HistoryAuthorization.Spec hash p.root scope.commitments.authorizationRoot w.combined ∧
      scope.prepared.block.commitment = w.combined from ⟨parent, history, spec, claim⟩)

/-- The normal finisher's header check reads exactly the locally produced
    commitment, not some successful receipt with a different value. -/
theorem Source.checkHeader_readback {scope job w} (source : Source scope job w) :
    MixedBlockValidation.checkHeader hash scope = .ok ⟨scope, some w.combined⟩ := by
  obtain ⟨parent, history, spec, claim⟩ := source.commitment
  have same : w.combined = Zcash.Commitments.HistoryAuthorization.combine hash parent.root
      scope.commitments.authorizationRoot := spec
  simp [MixedBlockValidation.checkHeader, source.bound.1, history, claim, same]

/-- Re-express producer success on the actual original block and retained
    parent. The independent authorization tree includes all ordered leaves. -/
theorem Source.original {sha before raw time scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time scope)
    (source : Source scope job w) :
    ∃ parent, before.history = some parent ∧ job.history = some parent ∧
      Zcash.Commitments.AuthorizationMerkle.TreeSpec hash scope.commitments.projection.authorizationLeaves
        scope.commitments.authorizationRoot ∧
      Zcash.Commitments.HistoryAuthorization.Spec hash parent.root scope.commitments.authorizationRoot w.combined ∧
      scope.commitments.projection.block.commitment = w.combined := by
  obtain ⟨parent, history, spec, claim⟩ := source.commitment
  refine ⟨parent, ?_, ?_, prepared.commitments.authorizationTree, spec, ?_⟩
  · rw [← prepared.binding.1]; exact history
  · rw [source.bound.2.1]; exact history
  · rw [← prepared.binding.2.1]; exact claim

theorem expected_mem {sha before raw time scope}
    (prepared : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time scope)
    (mode : scope.selected.headerRoot = .historyAndAuthorization) :
    expected scope ∈ scope.prepared.jobs := by
  have canonical := prepared.binding.2.2.2
  unfold CanonicalPlan at canonical
  rw [← buildJobs_matches_canonical_plan] at canonical
  change scope.prepared.jobs =
    buildJobs scope.prepared.before scope.prepared.block scope.prepared.effective scope.prepared.scriptContexts at canonical
  rw [canonical, prepared.effectivePolicy]
  simp [buildJobs, mode, expected]

theorem InputSource.of_prepared {sha before raw time scope parent combined}
    (prepared : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time scope)
    (mode : scope.selected.headerRoot = .historyAndAuthorization)
    (history : before.history = some parent)
    (combinedSpec : Zcash.Commitments.HistoryAuthorization.Spec hash parent.root
      scope.commitments.authorizationRoot combined)
    (claim : scope.commitments.projection.block.commitment = combined) :
    InputSource scope (expected scope) := by
  refine ⟨⟨mode, rfl, List.any_eq_true.mpr ⟨_, expected_mem prepared mode, by simp⟩⟩,
    parent, combined, ?_, combinedSpec, ?_⟩
  · simpa only [prepared.binding.1] using history
  · simpa only [prepared.binding.2.1] using claim

theorem Source.job_binding {sha before raw time scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time scope)
    (source : Source scope job w) :
    SourceNativeJobBinding (nextNativeContext raw before scope.commitments.projection.block scope.prepared.era) job := by
  rw [source.bound.2.1]
  simp [SourceNativeJobBinding, nextNativeContext, expected, baseJob, prepared.binding.1, prepared.binding.2.1]

/-- On the exact installed result, the folded value is the locally computed
    one; the independent history handoff still describes the actual successor. -/
theorem Source.installed_readback {mode sha before raw time result scope job w}
    (accepted : MixedBlockValidation.SourceWith mode sha hash before ⟨raw, 0, raw.size⟩ time result)
    (same : result.checked.scope = scope) (source : Source scope job w) :
    result.checked.combined = some w.combined ∧ result.completion.blockCommitment = some w.combined ∧
      SourceHistoryHandoff scope.prepared result.after := by
  subst scope
  obtain ⟨parent, history, proof, _⟩ := source.commitment
  have checked := accepted.2.1
  unfold MixedBlockValidation.HeaderSource at checked
  rw [source.bound.1] at checked
  obtain ⟨old, actual, eq, combined, spec, _⟩ := checked
  rw [history] at eq
  cases eq
  have value : actual = w.combined := spec.trans proof.symm
  have readback : result.checked.combined = some w.combined := by simpa only [value] using combined
  have folded := accepted.2.2.2.1
  rw [readback] at folded
  exact ⟨readback, by simpa using folded, accepted.2.2.2.2.2.2.2.2.1⟩

end Zcash.Validation.Historical.LocalCommitment
