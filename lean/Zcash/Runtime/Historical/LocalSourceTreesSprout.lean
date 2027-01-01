module

public import Zcash.Validation.Historical.SproutConstructionProofs
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical SproutConstruction
open Zcash.Pools.Sprout

attribute [local simp] bind pure Except.bind Except.pure Except.mapError throw throwThe MonadExceptOf.throw

/-- The append receipt has a writer even for an unchanged Sprout tree.
At that boundary the actual retained cache must be readable and agree with
its claimed count and root; no successful decoding is supplied. -/
def SproutWriterParent (scope : MixedBlockValidation.Prepared) (result : SproutConstruction.Result) : Prop :=
  result.rows = [] → ∃ tree : NoteTree.Tree,
    NoteTree.Codec.Readable scope.prepared.before.sprout.current.frontier tree ∧
    NoteTree.count tree = scope.prepared.before.sprout.current.leafCount ∧
    NoteTree.root tree = scope.prepared.before.sprout.current.root

theorem SproutWriterParent.of_interprets {scope result earlier}
    (parent : TreeInterprets scope.prepared.before.sprout.current earlier) : SproutWriterParent scope result := by
  obtain ⟨tree, readable, represents, root, count⟩ := parent
  exact fun _ => ⟨tree, readable, (NoteTree.represents_count represents).trans count.symm,
    (NoteTree.root_represents represents).trans root.symm⟩

/-- A source cache's readback follows from its format and stored metadata,
without supplying a successful byte reader. -/
theorem sproutReadback_of_source {value : TreeValue}
    (readable : NoteTree.Codec.Readable value.state.frontier value.tree)
    (count : NoteTree.count value.tree = value.state.leafCount)
    (root : NoteTree.root value.tree = value.state.root) : value.Readback :=
  ⟨NoteTree.Codec.read_iff.mpr readable, root, count⟩

/-- Derive the global tree independently of the per-transaction anchor trace.
The original occurrence manifest fixes both the count and the ordered leaves. -/
theorem sproutPlanSource_of_trace {sha blake state cursor time scope rows earlier}
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (count : scope.prepared.sproutCommitments =
      (semanticAllJoinSplits scope.prepared.block.transactions).length * 2)
    (parent : TreeInterprets scope.prepared.before.sprout.current earlier)
    (room : scope.prepared.before.sprout.current.leafCount +
      (SproutSource.leaves (SproutSource.fromOriginal scope.commitments.projection)).length ≤ NoteTree.capacity)
    (trace : TraceSource scope.prepared.before.sprout none ∅
      (SproutSource.fromOriginal scope.commitments.projection) rows) :
    ∃ result, result.rows = rows ∧ PlanSource scope result := by
  have fields := SproutSource.mixed_fieldsAgree original.commitments.projection
  rw [← original.binding.2.1] at fields
  have triples := SproutSource.triples_of_fieldsAgree fields
  have length := congrArg List.length triples
  simp only [List.length_map] at length
  have exactCount : scope.prepared.sproutCommitments =
      (SproutSource.leaves (SproutSource.fromOriginal scope.commitments.projection)).length := by
    rwa [SproutSource.leaves_length, length]
  obtain ⟨current, computed⟩ := appendCurrent_progress parent room
  exact ⟨⟨current, rows⟩, rfl, original.binding.2.1, triples, exactCount,
    appendCurrent_sound computed, trace⟩

private theorem current_execute {before after sources} (current : CurrentSource before sources after) :
    appendCurrent before sources = .ok after := by
  cases current with
  | unchanged => rfl
  | @extended source sources input output parent step =>
    have checked : readTree before = .ok input.tree := by
      rw [← parent]
      exact NoteTree.checked_iff.mpr ⟨NoteTree.Codec.read_iff.mp step.inputReadback.read,
        step.inputReadback.count, step.inputReadback.root⟩
    simp [appendCurrent, checked, step.append, step.encoded]

/-- The Sprout constructor consumes the original manifest and the related
chronological trace; neither successful preparation nor an externally
normalized cache is an input. -/
theorem sproutPlan_of_source {sha blake state cursor time scope result}
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (source : PlanSource scope result) : plan scope = .ok result := by
  have fields := SproutSource.mixed_fieldsAgree original.commitments.projection
  rw [← original.binding.2.1] at fields
  have count := source.count
  rw [SproutSource.leaves_length] at count
  rcases result with ⟨current, rows⟩
  simp [plan, construct, fields, count, current_execute source.current, source.trace.execute]

/-- This exposes both actual preparation paths. The returned ready object
and its writer refer to the same source Sprout transition. -/
theorem sproutReady_of_source {sha blake state cursor time scope result}
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (source : PlanSource scope result) (parent : SproutWriterParent scope result) :
    ∃ (ready : MixedBlockValidation.SproutReady scope) (writer : TreeState),
      ready.result = result ∧ ConcreteSprout.prepare scope = .ok ready ∧
      MixedBlockValidation.prepareSprout scope = .ok ready ∧
      MixedBlockValidation.sproutNativeCurrent ready.result = some writer := by
  have planned := sproutPlan_of_source original source
  let ready : MixedBlockValidation.SproutReady scope := ⟨result, planned⟩
  have prepared : ConcreteSprout.prepare scope = .ok ready := by
    unfold ConcreteSprout.prepare
    split
    · rename_i failed
      rw [planned] at failed
      contradiction
    · rename_i found written
      cases Except.ok.inj (written.symm.trans planned)
      rfl
  obtain ⟨writer, written⟩ : ∃ writer, MixedBlockValidation.sproutNativeCurrent result = some writer := by
    cases rows : result.rows with
    | cons row rest => exact ⟨result.current, by simp [MixedBlockValidation.sproutNativeCurrent, rows]⟩
    | nil =>
      have empty : SproutSource.fromOriginal scope.commitments.projection = [] := by
        simpa [rows] using source.rows_sources.symm
      have current := source.current
      rw [empty] at current
      obtain ⟨tree, readable, count, root⟩ := parent rows
      have read : readTree scope.prepared.before.sprout.current = .ok tree :=
        NoteTree.checked_iff.mpr ⟨readable, count, root⟩
      refine ⟨{ result.current with frontier := NoteTree.encode tree }, ?_⟩
      simp [MixedBlockValidation.sproutNativeCurrent, rows, current.unchanged_eq, read, Except.toOption]
  exact ⟨ready, writer, rfl, prepared, by simp [MixedBlockValidation.prepareSprout, prepared], written⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
