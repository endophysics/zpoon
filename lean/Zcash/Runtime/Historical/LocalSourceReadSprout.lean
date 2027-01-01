import Zcash.Runtime.Historical.LocalSourceTreesSprout

namespace Zcash.Validation.Historical.SproutConstruction

open Zcash.Types (Hash32)
open Zcash.Pools.Sprout
open SproutSource (Occurrence)

/-- Meaning of the incoming global and anchor caches. Successful local decoding
establishes their geometry, not which earlier commitments they represent. -/
structure ParentFrontiers (parent : SproutState) : Prop where
  current : ∃ leaves, TreeInterprets parent.current leaves
  anchor : ∀ (root : Hash32) (state : TreeState), parent.anchors[root]? = some state →
    ∃ leaves, TreeInterprets state leaves

private def Represented (value : TreeValue) : Prop := ∃ leaves, FrontierModel value leaves

private theorem represented_of_interprets {v : TreeValue} (checked : v.Readback)
    (history : ∃ leaves, TreeInterprets v.state leaves) : Represented v := by
  obtain ⟨leaves, tree, readable, represented, root, count⟩ := history
  have same := Except.ok.inj ((NoteTree.Codec.read_iff.mpr readable).symm.trans checked.read)
  cases same
  exact ⟨leaves, represented, root, count⟩

private theorem extension_readback {input leaves output} (step : TreeExtension input leaves output)
    (initial : Represented input) : FrontierExtension input leaves output ∧ Represented output := by
  obtain ⟨earlier, model⟩ := initial
  have final : FrontierModel output (earlier ++ leaves) := by
    have represented := FrontierModel.of_tree output.tree (step.represents earlier model.represents)
    exact ⟨represented.represents, by simpa only [step.encoded] using represented.root,
      by simpa only [step.encoded] using represented.count⟩
  refine ⟨⟨NoteTree.Codec.read_iff.mp step.inputReadback.read, ?_, earlier, model, final⟩, _, final⟩
  simpa only [step.encoded, treeState] using NoteTree.Codec.encode_canonical output.tree

private def SavedRepresented (saved : Intermediates) : Prop :=
  ∀ (root : Hash32) (idx : Nat) (v : TreeValue), saved[root]? = some (idx, v) → Represented v

private theorem active_represented {tx ordinal saved} (prior : SavedRepresented saved) :
    SavedRepresented (activeFor tx ordinal saved) := by
  unfold activeFor
  split
  · exact prior
  · intro root idx v found
    simp at found

private theorem trace_readback {parent tx saved sources rows} (observed : TraceSource parent tx saved sources rows)
    (prior : ParentFrontiers parent) (incoming : SavedRepresented saved) :
    FrontierTrace parent tx saved sources rows := by
  induction observed with
  | nil => exact .nil
  | @cons tx saved source sources input origin output rows selected computed rest ih =>
    have active := active_represented (tx := tx) (ordinal := source.txIndex) incoming
    have picked : AnchorChoice parent (activeFor tx source.txIndex saved) source origin input ∧ Represented input := by
      cases selected with
      | parent absent found root checked =>
        exact ⟨.retained absent found root, represented_of_interprets checked (prior.anchor _ _ found)⟩
      | intermediate found _ => exact ⟨.earlier found, active _ _ _ found⟩
    obtain ⟨step, new⟩ := extension_readback computed picked.2
    refine .cons picked.1 step (ih ?_)
    intro key idx v found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases Option.some.inj found
      exact new
    · exact active _ _ _ found

private theorem current_readback {before sources after} (seen : CurrentSource before sources after)
    (prior : ∃ leaves, TreeInterprets before leaves) : FrontierCurrent before sources after := by
  cases seen with
  | unchanged =>
    obtain ⟨_, current⟩ := prior
    exact .unchanged current
  | extended same step =>
    exact .extended same (extension_readback step
      (represented_of_interprets step.inputReadback (same.symm ▸ prior))).1

/-- The selected writer returns exactly the independent Sprout frontier/trace
transition, provided the actual retained caches have their ordered meaning. -/
theorem PlanSource.frontierReadback {scope result} (observed : PlanSource scope result)
    (prior : ParentFrontiers scope.prepared.before.sprout) :
    FrontierSource scope.prepared.before.sprout (SproutSource.fromOriginal scope.commitments.projection) result := by
  refine ⟨current_readback observed.current prior.current, trace_readback observed.trace prior ?_⟩
  intro root idx v found
  simp at found

end Zcash.Validation.Historical.SproutConstruction
