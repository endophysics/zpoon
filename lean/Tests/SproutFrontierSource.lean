module

import Zcash.Runtime.Historical.LocalSourceTreesSprout

namespace Zcash.Tests.SproutFrontierSource

open Zcash.Types (Hash32)
open Zcash.Pools.Sprout
open Zcash.Validation.Historical SproutConstruction
open SproutSource (Occurrence)

private def base : TreeValue := ⟨treeState NoteTree.empty, NoteTree.empty⟩

private def parent : SproutState :=
  ⟨base.state, (∅ : Std.TreeMap Hash32 TreeState).insert base.state.root base.state, ∅, 0⟩

private def joinSplit : Occurrence :=
  ⟨1, 0, .phgr ⟨⟨0, 1802⟩, 0, 0, base.state.root, (0, 0), (1, 2), 0, 0, (0, 0)⟩⟩

/-- One actual JoinSplit occurrence with two distinct commitments. Starting
only with the interpreted empty frontier, its retained anchor and available
room, obtain the operational trace and the exact ordered global successor. -/
example : ∃ output,
    FrontierSource parent [joinSplit] ⟨output.state, [⟨joinSplit, .parent, base, output⟩]⟩ ∧
    traceGo parent none ∅ [joinSplit] = .ok [⟨joinSplit, .parent, base, output⟩] ∧
    appendCurrent parent.current [joinSplit] = .ok output.state ∧
    output.state.leafCount = 2 ∧ TreeInterprets output.state [1, 2] := by
  have model : FrontierModel base [] := FrontierModel.of_tree _ NoteTree.empty_represents
  have readable : NoteTree.Codec.Readable base.state.frontier base.tree :=
    (NoteTree.Codec.encode_canonical _).readable
  have room : base.state.leafCount + joinSplit.leaves.length ≤ NoteTree.capacity := by decide
  obtain ⟨output, step⟩ := FrontierExtension.progress model readable room
  have selected : AnchorChoice parent ∅ joinSplit .parent base := .retained
    (by simp) (by change parent.anchors[base.state.root]? = some base.state; simp [parent]) rfl
  have source : FrontierSource parent [joinSplit] ⟨output.state, [⟨joinSplit, .parent, base, output⟩]⟩ :=
    ⟨.extended (input := base) (output := output) rfl step, .cons selected step .nil⟩
  have starting : TreeInterprets parent.current [] :=
    NoteTree.encode_interprets NoteTree.empty_represents
  have current := source.current.realize
  exact ⟨output, source, source.trace.realize.execute, current.execute,
    current.count, current.interprets starting⟩

end Zcash.Tests.SproutFrontierSource
