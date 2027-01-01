import Zcash.Runtime.Historical.LocalSourceChecked
import Zcash.Runtime.Historical.LocalSourceReadSprout

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Pools.Orchard.NoteTree (Tip Frontier Represents interval capacity)
open Zcash.Pools.Orchard.NoteTree in
private theorem tipUnique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {a b : Tip α h} {leaves : List α} (first : a.Represents merge unfilled leaves)
    (second : b.Represents merge unfilled leaves) : a = b := by
  induction h generalizing leaves with
  | zero => cases first; cases second; rfl
  | succ h ih =>
    cases a with
    | left l =>
      cases b with
      | left r => cases first with | left f => cases second with | left s => exact congrArg Tip.left (ih f s)
      | right _ r =>
        have n := first.length.symm.trans second.length
        have bound := l.position_lt
        simp only [Tip.position] at n
        omega
    | right _ l =>
      cases b with
      | left r =>
        have n := first.length.symm.trans second.length
        have bound := r.position_lt
        simp only [Tip.position] at n
        omega
      | right _ r =>
        have splitRight {sibling : α} {child : Tip α h}
            (rep : (Tip.right sibling child).Represents merge unfilled leaves) :
            sibling = interval merge unfilled h (leaves.take (capacity h)) ∧
              child.Represents merge unfilled (leaves.drop (capacity h)) := by
          cases rep with
          | right full tail => rw [List.take_left' full, List.drop_left' full]; exact ⟨rfl, tail⟩
        obtain ⟨eqA, tailA⟩ := splitRight first
        obtain ⟨eqB, tailB⟩ := splitRight second
        rw [eqA, eqB, ih tailA tailB]

private theorem frontierUnique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {a b : Frontier α h} {leaves : List α} (first : Represents merge unfilled a leaves)
    (second : Represents merge unfilled b leaves) : a = b := by
  cases a <;> cases b
  · rfl
  · change leaves = [] at first
    subst leaves
    have n := second.length
    simp [Zcash.Pools.Orchard.NoteTree.Frontier.count] at n
  · change leaves = [] at second
    subst leaves
    have n := first.length
    simp [Zcash.Pools.Orchard.NoteTree.Frontier.count] at n
  · exact congrArg some (tipUnique first second)

private theorem saplingUnique {leaves a b}
    (first : SaplingTreeValidation.TreeRepresents LocalTrees.pedersen leaves a)
    (second : SaplingTreeValidation.TreeRepresents LocalTrees.pedersen leaves b) : a = b := by
  obtain ⟨f, encoding, count, represents, root⟩ := first
  obtain ⟨g, encoding', count', represents', root'⟩ := second
  have same := frontierUnique represents represents'
  have bytes := (Zcash.Pools.Sapling.NoteTree.Codec.encode_of_format encoding).symm.trans
    (same ▸ Zcash.Pools.Sapling.NoteTree.Codec.encode_of_format encoding')
  cases a; cases b
  simp only [TreeState.mk.injEq]
  exact ⟨root.trans root'.symm, bytes, count.trans count'.symm⟩

private theorem noteUnique {leaves a b}
    (first : NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves a)
    (second : NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves b) : a = b := by
  obtain ⟨f, encoding, count, represents, root⟩ := first
  obtain ⟨g, encoding', count', represents', root'⟩ := second
  have same := frontierUnique represents represents'
  have bytes := (Zcash.Pools.Orchard.NoteTree.Codec.encode_of_format encoding).symm.trans
    (same ▸ Zcash.Pools.Orchard.NoteTree.Codec.encode_of_format encoding')
  cases a; cases b
  simp only [TreeState.mk.injEq]
  exact ⟨root.trans root'.symm, bytes, count.trans count'.symm⟩

/-- The selected parent's note caches represent earlier ordered streams.
The parent profile must also agree with the selected empty tree conventions. -/
structure NoteParent (parent : State) : Prop where
  saplingInitial : SaplingTreeValidation.InitialRootAgreement LocalTrees.pedersen parent.profile
  noteInitial : NoteTreeValidation.InitialRootAgreement LocalTrees.sinsemilla
  sapling : ∃ leaves, SaplingTreeValidation.TreeRepresents LocalTrees.pedersen leaves parent.sapling.current
  orchard : ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves parent.orchard.current
  ironwood : ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves parent.ironwood.current

theorem parentGeometry_of_localTrees {scope parent tree} (source : LocalTrees.Source scope tree)
    (before : scope.prepared.before = parent) (policy : scope.prepared.effective = scope.selected) :
    ParentGeometry parent scope.selected := by
  subst parent
  have pool (p) (active : NoteTreeValidation.Pool.active p scope.prepared = true)
      (ran : LocalTrees.ActionSource p scope (match p with | .orchard => tree.orchard | .ironwood => tree.ironwood)) :
      FrontierSource (NoteTreeValidation.Pool.parent p scope.prepared.before) := by
    simp only [LocalTrees.ActionSource, active, ↓reduceIte] at ran
    obtain ⟨input, origin, _⟩ := ran
    refine ⟨fun h => origin.parent.symm.trans (origin.activation h), input.frontier, ?_⟩
    rw [← origin.parent]
    exact ⟨origin.format, origin.count⟩
  rw [← policy]
  exact ⟨fun active => pool .orchard active source.orchard, fun active => pool .ironwood active source.ironwood⟩

/-- Convert the local tree producer's ordered appends into the source
relations on the actual completion; uniqueness is for a fixed leaf stream,
not injectivity of roots or tree compression. -/
theorem noteSource_of_localTrees {scope tree completion} (source : LocalTrees.Source scope tree)
    (sapling : completion.sapling = tree.sapling) (orchard : completion.orchard = tree.orchard)
    (ironwood : completion.ironwood = tree.ironwood) (parent : NoteParent scope.prepared.before) :
    WorkerCompletion.SaplingSource (treeInterpreters Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash)
      scope.prepared scope.commitments.projection completion ∧
    WorkerCompletion.NoteSource (treeInterpreters Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash)
      scope.prepared scope.commitments.projection completion ∧ InactiveActionTrees scope completion := by
  obtain ⟨old, prior⟩ := parent.sapling
  obtain ⟨input, origin, built⟩ := source.sapling.represents prior
  have each (pool) (value : TreeState) (seen : LocalTrees.ActionSource pool scope value)
      (prior : ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves
        (NoteTreeValidation.Pool.parent pool scope.prepared.before).current)
      (active : NoteTreeValidation.Pool.active pool scope.prepared = true) :
      ∃ sourceInput leaves, NoteTreeValidation.InputSource pool scope.prepared scope.commitments.projection sourceInput ∧
        NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves sourceInput.parent ∧
        ∀ v, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla (leaves ++ sourceInput.leaves) v → value = v := by
    obtain ⟨earlier, base⟩ := prior
    obtain ⟨sourceInput, readback, next⟩ := seen.represents active base
    exact ⟨sourceInput, earlier, readback, readback.parent.symm ▸ base, fun v h => noteUnique next h⟩
  refine ⟨⟨parent.saplingInitial, input, old, origin, origin.parent.symm ▸ prior,
      fun v h => sapling.trans (saplingUnique built h)⟩, ⟨parent.noteInitial, ?_, ?_⟩, ?_, ?_⟩
  · rw [orchard]
    exact each .orchard tree.orchard source.orchard parent.orchard
  · rw [ironwood]
    exact each .ironwood tree.ironwood source.ironwood parent.ironwood
  · intro inactive
    exact orchard.trans (by simpa only [LocalTrees.ActionSource, inactive, Bool.false_eq_true, ↓reduceIte,
      NoteTreeValidation.Pool.parent]
      using source.orchard)
  · intro inactive
    exact ironwood.trans (by simpa only [LocalTrees.ActionSource, inactive, Bool.false_eq_true, ↓reduceIte,
      NoteTreeValidation.Pool.parent]
      using source.ironwood)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
