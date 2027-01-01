module

public import Zcash.Runtime.Historical.WorkerCompletionScriptSource
public import Zcash.Validation.Historical.LocalStateSchedule
public import Zcash.Validation.Historical.LocalScriptProofs
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives Zcash.Primitives.Historical

private theorem quietScript {scope : MixedBlockValidation.Prepared} {r : Receipt}
    (other : r.job.kind ≠ .scripts) (empty : r.scriptExecution = none) :
    ScriptChecks Blake2b256.hash scope [r] ∧ ScriptLocal.combined.check [r] = true := by
  refine ⟨?_, ?_⟩
  · intro row mem
    cases List.mem_singleton.mp mem
    exact ⟨[], by simp [ScriptExecution.inspect, ScriptExecution.selected, other, empty], rfl⟩
  · simp [ScriptLocal.Profile.check, empty]

private theorem treeQuiet {scope : MixedBlockValidation.Prepared} {tree : LocalTrees.Result scope} {job row}
    (found : tree.receipt job = some row) : row.scriptExecution = none := by
  cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found <;> try (subst row; rfl)
  cases history : tree.history <;> simp [history] at found
  subst row
  rfl

private theorem ownedScript {p : Plan} {trees job slot value}
    (verdicts : p.mode.verdicts = true) (source : Slot.Source p trees job slot)
    (owned : slot.localResult = some value) (shape : SourceReceiptShape p.scope.prepared job value.receipt) :
    ScriptChecks Blake2b256.hash p.scope [value.receipt] ∧ ScriptLocal.combined.check [value.receipt] = true := by
  obtain ⟨_, made⟩ := source
  have other {owner : Owner} (picked : p.mode.owner job.kind = owner) (different : owner ≠ .scripts) :
      value.receipt.job.kind ≠ .scripts := by
    rw [shape.1.1]
    intro scripts
    simp only [scripts, Mode.owner, verdicts, ↓reduceIte] at picked
    exact different picked.symm
  cases picked : p.mode.owner job.kind <;> simp only [picked] at made
  · cases made.symm.trans owned
  · obtain ⟨tree, row, _, found, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no (treeQuiet found)
  · obtain ⟨w, _, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no rfl
  · obtain ⟨w, _, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no rfl
  · obtain ⟨w, _, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no rfl
  · obtain ⟨w, _, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no rfl
  · obtain ⟨w, produced, bound⟩ := made
    cases Option.some.inj (owned.symm.trans bound)
    have checked := LocalScript.produce_sound produced
    refine ⟨?_, checked.combined_check⟩
    intro row mem
    cases List.mem_singleton.mp mem
    obtain ⟨_, inventory, messages⟩ := checked.inspect
    exact ⟨_, inventory, messages⟩
  · obtain ⟨w, _, bound⟩ := made
    have no := other picked (by decide)
    cases Option.some.inj (owned.symm.trans bound)
    exact quietScript no rfl

private theorem alignedScripts {p : Plan} {trees jobs slots residual rows}
    (verdicts : p.mode.verdicts = true) (source : Slots p trees jobs slots)
    (weaving : Aligned slots residual rows) (shapes : ExactNativeReceiptShapes p.scope.prepared jobs rows)
    (clean : ∀ row ∈ residual, row.scriptExecution = none) :
    ∀ row ∈ rows, ScriptChecks Blake2b256.hash p.scope [row] ∧ ScriptLocal.combined.check [row] = true := by
  induction weaving generalizing jobs with
  | nil => simp
  | owned owned _ ih =>
    cases source with
    | cons slot rest =>
      intro row mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ownedScript verdicts slot owned shapes.1
      · exact ih rest shapes.2 clean row later
  | native external _ ih =>
    cases source with
    | cons slot rest =>
      intro row mem
      rcases List.mem_cons.mp mem with rfl | later
      · refine quietScript ?_ (clean row List.mem_cons_self)
        have nat := slot.native
        simp [Slot.native, external, Mode.external] at nat
        rw [shapes.1.1.1]
        intro scripts
        simp [scripts, Mode.owner, verdicts] at nat
      · exact ih rest shapes.2 (fun r present => clean r (List.mem_cons_of_mem _ present)) row later

/-- The selected Script source and profile check of the actual mixed vector.
The residual authorizer contributes no Script fields; only the producer's
original VM execution can furnish a Script row. -/
theorem materializedScripts {p : Plan} {out : Produced p} {rows packet}
    (verdicts : p.mode.verdicts = true)
    (produced : p.produce = .ok out) (woven : p.materialize out rows = .ok packet)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs rows)
    (localShape : ∀ {job slot result}, Slot.Source p out.trees job slot →
      slot.localResult = some result → SourceReceiptShape p.scope.prepared job result.receipt)
    (clean : ∀ row ∈ rows, row.scriptExecution = none) :
    ScriptChecks Blake2b256.hash p.scope packet.receipts ∧ ScriptLocal.combined.check packet.receipts = true := by
  obtain ⟨weaving, shapes⟩ := Plan.materialize_shapes produced woven shapes localShape
  have each := alignedScripts verdicts (Plan.produce_source produced).slots weaving shapes clean
  refine ⟨fun row mem => (each row mem).1 row (List.mem_singleton_self row), ?_⟩
  have enabled : ScriptLocal.combined.enabled = true := rfl
  simp only [ScriptLocal.Profile.check, enabled, Bool.not_true, Bool.false_or, List.all_eq_true]
  intro row mem
  simpa only [ScriptLocal.Profile.check, enabled, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil,
    Bool.and_true] using (each row mem).2

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
