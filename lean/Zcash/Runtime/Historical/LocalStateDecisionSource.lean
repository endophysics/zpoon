module

public import Zcash.Validation.Historical.LocalStateVerdicts
public import Zcash.Runtime.Historical.LocalSourceHistory
public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.WorkerCompletionTreeSource
public import Zcash.Runtime.Historical.LocalSourceTrees
import all Zcash.Runtime.Historical.LocalSourceTrees
import Zcash.Runtime.Historical.WorkerCompletionTreeExtent
import all Zcash.Validation.Historical.LocalTreesProofs
import all Zcash.Validation.Historical.LocalStateExec
import all Zcash.Validation.Historical.LocalStateVerdicts
import Zcash.Validation.Historical.SourceFailureOrder

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.map Except.mapError
  throw throwThe MonadExceptOf.throw

/-- The selected primitive actually called on the original scheduled job.
A canonical shared tree has a row at every owned occurrence. -/
inductive SelectedFailure (p : Plan) : Error → Prop where
  | tree {e} : p.mode.trees = true → LocalTrees.produce p.scope = .error e → SelectedFailure p (.tree e)
  | sapling {job e} : job ∈ p.jobs → p.mode.owner job.kind = .saplingRecovery →
      LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job = .error e →
      SelectedFailure p (.sapling job e)
  | ironwood {job e} : job ∈ p.jobs → p.mode.owner job.kind = .ironwoodRecovery →
      LocalIronwoodRecovery.produce p.scope job = .error e → SelectedFailure p (.ironwood job e)
  | orchard {job e} : job ∈ p.jobs → p.mode.owner job.kind = .orchardRecovery →
      LocalOrchardRecovery.produce p.scope job = .error e → SelectedFailure p (.orchard job e)
  | header {job e} : job ∈ p.jobs → p.mode.owner job.kind = .header →
      LocalHeader.produce p.scope job = .error e → SelectedFailure p (.header job e)
  | scripts {job e} : job ∈ p.jobs → p.mode.owner job.kind = .scripts →
      LocalScript.produce p.scope job = .error e → SelectedFailure p (.scripts job e)
  | commitment {job e} : job ∈ p.jobs → p.mode.owner job.kind = .commitment →
      LocalCommitment.produce p.scope job = .error e → SelectedFailure p (.commitment job e)

private theorem selectedFailure_of_slot {p trees job error} (canonical : CanonicalPlan p.scope.prepared)
    (built : p.mode.trees = true → ∃ t, LocalTrees.produce p.scope = .ok t ∧ trees = some t)
    (listed : job ∈ p.jobs) (ran : produceSlot p trees job = .error error) : SelectedFailure p error := by
  unfold produceSlot at ran
  cases owned : p.mode.owner job.kind
  case native => simp [owned] at ran
  case tree =>
    obtain ⟨selected, kind⟩ := (Mode.treeOwner p.mode job.kind).mp owned
    obtain ⟨tree, made, rfl⟩ := built selected
    obtain ⟨row, found⟩ := tree_slot canonical made listed kind
    simp [owned, found] at ran
  case saplingRecovery =>
    cases computed : LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;>
      simp [owned, computed] at ran
    subst error
    exact .sapling listed owned computed
  case ironwoodRecovery =>
    cases computed : LocalIronwoodRecovery.produce p.scope job <;> simp [owned, computed] at ran
    subst error
    exact .ironwood listed owned computed
  case orchardRecovery =>
    cases computed : LocalOrchardRecovery.produce p.scope job <;> simp [owned, computed] at ran
    subst error
    exact .orchard listed owned computed
  case header =>
    cases computed : LocalHeader.produce p.scope job <;> simp [owned, computed] at ran
    subst error
    exact .header listed owned computed
  case scripts =>
    cases computed : LocalScript.produce p.scope job <;> simp [owned, computed] at ran
    subst error
    exact .scripts listed owned computed
  case commitment =>
    cases computed : LocalCommitment.produce p.scope job <;> simp [owned, computed] at ran
    subst error
    exact .commitment listed owned computed

theorem Plan.selectedFailure {p e} (canonical : CanonicalPlan p.scope.prepared)
    (ran : p.produce = .error e) : SelectedFailure p e := by
  have slots {trees : Option (LocalTrees.Result p.scope)}
      (built : p.mode.trees = true → ∃ t, LocalTrees.produce p.scope = .ok t ∧ trees = some t)
      (run : (do let calls ← p.jobs.mapM (produceSlot p trees); pure (Produced.mk trees calls)) = .error e) :
      SelectedFailure p e := by
    cases computed : p.jobs.mapM (produceSlot p trees) with
    | ok found => simp [computed] at run
    | error err =>
      have same : err = e := by simpa [computed] using run
      subst err
      obtain ⟨job, head, tail, placed, _, failed⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun _ => True) (negative := fun job error => produceSlot p trees job = .error error)
        (fun _ _ _ => trivial) (fun _ h => h) computed
      exact selectedFailure_of_slot canonical built (by rw [placed]; simp) failed
  unfold Plan.produce at ran
  cases enabled : p.mode.trees with
  | false => exact slots (trees := none) (by simp [enabled]) (by simpa [enabled] using ran)
  | true =>
    cases built : LocalTrees.produce p.scope with
    | ok tree =>
      exact slots (trees := some tree) (fun _ => ⟨tree, built, rfl⟩) (by simpa [enabled, built] using ran)
    | error reason =>
      have same : .tree reason = e := by simpa [enabled, built] using ran
      subst e
      exact .tree enabled built

end Zcash.Validation.Historical.LocalState

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Primitives
open Zcash.Pools.Sprout

/-- Representation of the two note append schedules, retained inactive
caches, and the selected history epoch. The completion record names the
represented trees only; neither an admissible transition nor a successful
tree computation or finalization is required. -/
def StateTreeGeometry (scope : MixedBlockValidation.Prepared) : Prop :=
  ∃ named : Completion,
    WorkerCompletion.SaplingSource (treeInterpreters Sha256.hash Blake2b256.hash)
      scope.prepared scope.commitments.projection named ∧
    WorkerCompletion.NoteSource (treeInterpreters Sha256.hash Blake2b256.hash)
      scope.prepared scope.commitments.projection named ∧
    InactiveActionTrees scope named ∧
    ∃ cache : State, HistorySource scope.prepared named cache

private theorem sproutWriter {scope : MixedBlockValidation.Prepared} {parent input}
    (prep : Preparation parent input scope) (prior : ∃ leaves, SproutConstruction.TreeInterprets
      parent.sprout.current leaves) (ready : MixedBlockValidation.SproutReady scope) :
    ∃ writer, MixedBlockValidation.sproutNativeCurrent ready.result = some writer := by
  cases rows : ready.result.rows with
  | cons row rest =>
    exact ⟨ready.result.current, by simp [MixedBlockValidation.sproutNativeCurrent, rows]⟩
  | nil =>
    have source := SproutConstruction.plan_sound prep.original ready.construction
    have empty : SproutSource.fromOriginal scope.commitments.projection = [] :=
      by simpa [rows] using source.rows_sources.symm
    have current := source.current
    rw [empty] at current
    obtain ⟨_, interpreted⟩ := prior
    obtain ⟨tree, read, _⟩ := NoteTree.interprets_iff.mp interpreted
    have readCurrent : SproutConstruction.readTree ready.result.current = .ok tree := by
      rw [current.unchanged_eq, prep.original.binding.1]
      exact read
    exact ⟨{ ready.result.current with frontier := NoteTree.encode tree },
      by simp [MixedBlockValidation.sproutNativeCurrent, rows, readCurrent, Except.toOption]⟩

theorem StateTreeGeometry.produce {scope parent input}
    (shape : StateTreeGeometry scope) (prep : Preparation parent input scope)
    (prior : ∃ leaves, SproutConstruction.TreeInterprets parent.sprout.current leaves)
    (ready : ∃ r, MixedBlockValidation.prepareSprout scope = .ok r) :
    ∃ tree, LocalTrees.produce scope = .ok tree := by
  obtain ⟨named, sapling, note, inactive, _, history⟩ := shape
  obtain ⟨sprout, chosen⟩ := ready
  have prepared : ConcreteSprout.prepare scope = .ok sprout := by
    cases checked : ConcreteSprout.prepare scope with
    | error e => simp [MixedBlockValidation.prepareSprout, checked, Except.mapError] at chosen
    | ok r => simpa [MixedBlockValidation.prepareSprout, checked, Except.mapError] using chosen
  obtain ⟨writer, written⟩ := sproutWriter prep prior sprout
  have fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared := by
    rw [prep.original.binding.1, prep.original.binding.2.1]
    exact prep.fold
  obtain ⟨actionBytes, saplingBytes⟩ :=
    WorkerCompletion.treeExtents prep.original.commitments.projection prep.original.binding.2.1 fold
  obtain ⟨inputs, inputsEq, actionsCompared⟩ := note.complete prep.original.admission.shape.1 actionBytes
  obtain ⟨_, _, saplingCompared⟩ := sapling.complete prep.original.admission.shape.1 saplingBytes
  have saplingEq : Zcash.Pools.Orchard.NoteTree.Plan.eval Pedersen.Protocol.compress
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok named.sapling := by
    simpa only [LocalTrees.compress_eq] using saplingCompared
  exact LocalTrees.produce_complete ⟨sprout, writer, named.sapling, inputs, named.orchard, named.ironwood,
    named.history, prepared, written, saplingEq, inputsEq,
    buildActions_of_source note inactive inputsEq actionsCompared, history.localTree⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
