module

public import Zcash.Runtime.Historical.LocalOriginalRows
public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Validation.Historical.LocalScriptFailure
public import Zcash.Validation.Historical.LocalCommitmentFailure
public import Zcash.Validation.Historical.LocalRecoveryFailure
public import Zcash.Validation.Historical.SourceFailureOrder
import all Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Validation.Historical.LocalStateExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresState

open Zcash.Primitives.Historical Zcash.Validation.Historical LocalState
open Zcash.Chain.Historical.Selection (classify)
open Zcash.Chain.Historical.Branch (RecoveryFailure)

/-- The state owner and the failed rule are indexed by the same selected
job. Scope, parent and original bytes are fixed by the preparation. -/
inductive AtSlot (p : Plan) (job : Job) : Zcash.Chain.Historical.Branch.Failure → Prop where
  | script {i cause} : p.mode.owner job.kind = .scripts → LocalScript.FailsAt p.scope job i cause →
      AtSlot p job (.finish (.scriptExecution (.script job.txIndex i cause)))
  | commitment : p.mode.owner job.kind = .commitment → LocalCommitment.Mismatch p.scope job →
      AtSlot p job (.prepare .headerCommitment)
  | sapling {i stop} : p.mode.owner job.kind = .saplingRecovery → LocalSaplingRecovery.FailsAt p.scope job i stop →
      (RecoveryFailure.sapling job i stop).contractFailure = false → AtSlot p job (.localRecovery (.sapling job i stop))
  | orchard {i stop} : p.mode.owner job.kind = .orchardRecovery → LocalOrchardRecovery.FailsAt p.scope job i stop →
      (RecoveryFailure.orchard job i stop).contractFailure = false → AtSlot p job (.localRecovery (.orchard job i stop))
  | ironwood {i stop} : p.mode.owner job.kind = .ironwoodRecovery → LocalIronwoodRecovery.FailsAt p.scope job i stop →
      (RecoveryFailure.ironwood job i stop).contractFailure = false → AtSlot p job (.localRecovery (.ironwood job i stop))

/-- Only the earlier selected slots must produce their source witnesses.
`LocalTrees.InputSource` is needed because the actual producer builds its
shared tree packet before traversing the per-job schedule. -/
def Failure (p : Plan) (error : Zcash.Chain.Historical.Branch.Failure) : Prop :=
  (p.mode.trees = true → LocalTrees.InputSource p.scope) ∧ ∃ job,
    ∀ trees, (if p.mode.trees then ∃ value, LocalTrees.produce p.scope = .ok value ∧ trees = some value
      else trees = none) →
      SourceFailureOrder.Reached (fun j => ∃ slot, Slot.Source p trees j slot) (AtSlot p) p.jobs job error

private theorem AtSlot.produce {p job error trees} (failure : AtSlot p job error) :
    ∃ reason, produceSlot p trees job = .error reason ∧ produceFailure reason = error := by
  cases failure with
  | @script i cause selected bad =>
    obtain ⟨r, same, ran⟩ := bad.produce
    exact ⟨.scripts job (.script job.txIndex cause r), by
      simp [produceSlot, selected, ran, bind, Except.bind, Functor.map, Except.map, Except.mapError],
      by simp [produceFailure, LocalState.Error.validation, LocalScript.Error.toHistorical, same]⟩
  | commitment selected bad =>
    exact ⟨.commitment job .mismatch, by
      simp [produceSlot, selected, LocalCommitment.produce_mismatch_iff.mpr bad,
        bind, Except.bind, Functor.map, Except.map, Except.mapError], rfl⟩
  | sapling selected bad _ =>
    exact ⟨.sapling job (.note _ _), by
      simp [produceSlot, selected, bad.produce, bind, Except.bind, Functor.map, Except.map, Except.mapError], rfl⟩
  | orchard selected bad _ =>
    exact ⟨.orchard job (.note _ _), by
      simp [produceSlot, selected, bad.produce, bind, Except.bind, Functor.map, Except.map, Except.mapError], rfl⟩
  | ironwood selected bad _ =>
    exact ⟨.ironwood job (.note _ _), by
      simp [produceSlot, selected, bad.produce, bind, Except.bind, Functor.map, Except.map, Except.mapError], rfl⟩

theorem Failure.atSlot {p error} (failure : Failure p error) : ∃ job, AtSlot p job error := by
  obtain ⟨source, job, reached⟩ := failure
  have reachedAt : ∃ trees, if p.mode.trees then ∃ value, LocalTrees.produce p.scope = .ok value ∧ trees = some value
      else trees = none := by
    cases selected : p.mode.trees with
    | false => exact ⟨none, by simp [selected]⟩
    | true =>
      obtain ⟨tree, made⟩ := LocalTrees.produce_complete (source selected)
      exact ⟨some tree, by simp only [selected, ↓reduceIte]; exact ⟨tree, made, rfl⟩⟩
  obtain ⟨trees, built⟩ := reachedAt
  obtain ⟨_, _, _, _, bad⟩ := reached trees built
  exact ⟨job, bad⟩

theorem Failure.classify {p error} (failure : Failure p error) : classify error = .rejected := by
  obtain ⟨_, bad⟩ := failure.atSlot
  cases bad with
  | script | commitment => rfl
  | sapling _ _ no | orchard _ _ no | ironwood _ _ no =>
    simpa only [Zcash.Chain.Historical.Selection.classify, no, Bool.false_eq_true, ↓reduceIte]

theorem Failure.produce {p error} (failure : Failure p error) :
    ∃ reason, p.produce = .error reason ∧ produceFailure reason = error := by
  obtain ⟨source, job, reached⟩ := failure
  have run trees (built : if p.mode.trees then ∃ value, LocalTrees.produce p.scope = .ok value ∧ trees = some value
      else trees = none) : ∃ reason, p.jobs.mapM (produceSlot p trees) = .error reason ∧ produceFailure reason = error := by
    obtain ⟨before, after, ordered, positive, bad⟩ := reached trees built
    obtain ⟨reason, failed, mapped⟩ := bad.produce (trees := trees)
    have prefixWorks : ∀ j, (∃ slot, Slot.Source p trees j slot) → ∃ slot, produceSlot p trees j = .ok slot := by
      intro j ready
      obtain ⟨slot, works⟩ := ready
      exact ⟨slot, works.produce⟩
    refine ⟨reason, SourceFailureOrder.mapM_error (site := job)
      (negative := fun j e => produceSlot p trees j = .error e)
      prefixWorks (fun _ _ h => h) ?_, mapped⟩
    exact ⟨before, after, ordered, positive, failed⟩
  cases selected : p.mode.trees with
  | false =>
    obtain ⟨reason, failed, mapped⟩ := run none (by simp [selected])
    exact ⟨reason, by simp [Plan.produce, selected, failed, bind, Except.bind, pure, Except.pure], mapped⟩
  | true =>
    obtain ⟨tree, made⟩ := LocalTrees.produce_complete (source selected)
    obtain ⟨reason, failed, mapped⟩ := run (some tree)
      (by simp only [selected, ↓reduceIte]; exact ⟨tree, made, rfl⟩)
    exact ⟨reason, by simp [Plan.produce, selected, made, failed, bind, Except.bind, Functor.map,
      Except.map, Except.mapError], mapped⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresState
