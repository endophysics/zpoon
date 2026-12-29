module

import Zcash.Pools.Sprout.Statement.Path

namespace Zcash.Pools.Sprout.Statement.PathChecks

open Zcash.Types
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)
open Zcash.Pools.Orchard.NoteTree (capacity interval)

/-- The second position in a tree with at most two occupied leaves: its
bottom sibling is on the left, while all upper siblings are on the right. -/
private def secondPath (first : Hash32) : AuthenticationPath :=
  ⟨Vector.ofFn fun i => if i.val = 0 then first else NoteTree.emptySubtree i.val,
    ⟨1, by decide⟩⟩

private theorem secondSibling (first : Hash32) (i : Fin NoteTree.depth) :
    (secondPath first).siblings.get i = if i.val = 0 then first else NoteTree.emptySubtree i.val := by
  change (Vector.ofFn (n := NoteTree.depth)
    fun j => if j.val = 0 then first else NoteTree.emptySubtree j.val)[i.val]'i.isLt = _
  rw [Vector.getElem_ofFn]

private theorem fits (first : Hash32) (second : Option Hash32) (height : Nat) :
    (first :: second.toList).length ≤ 2 ^ (height + 1) := by
  have positive := Nat.two_pow_pos height
  cases second <;> simp [Nat.pow_succ] <;> omega

private theorem upperBit {height : Nat} (positive : 0 < height) : (1 : Nat).testBit height = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) positive))

private theorem pairInterval (first : Hash32) (second : Option Hash32) (height : Nat)
    (bound : height + 1 ≤ NoteTree.depth) :
    (secondPath first).nodeAt (second.getD NoteTree.uncommitted) (height + 1) bound =
      NoteTree.referenceInterval (height + 1) (first :: second.toList) := by
  induction height with
  | zero =>
    rw [(secondPath first).nodeAt_succ _ ⟨0, bound⟩]
    cases second <;> simp [AuthenticationPath.inputs, AuthenticationPath.nodeAt, secondSibling,
      show (secondPath first).position.val = 1 from rfl, NoteTree.referenceInterval, interval,
      capacity, NoteTree.compress_eq_model]
  | succ height ih =>
    have low : height + 1 ≤ NoteTree.depth := by omega
    have room := fits first second height
    have bit := upperBit (height := height + 1) (by omega)
    have step : NoteTree.referenceInterval (height + 1 + 1) (first :: second.toList) =
        NoteTree.compress (NoteTree.referenceInterval (height + 1) (first :: second.toList))
          (NoteTree.emptySubtree (height + 1)) := by
      rw [NoteTree.compress_eq_model]
      change NoteTree.modelCompress
        (NoteTree.referenceInterval (height + 1) ((first :: second.toList).take (2 ^ (height + 1))))
        (NoteTree.referenceInterval (height + 1) ((first :: second.toList).drop (2 ^ (height + 1)))) = _
      rw [List.take_of_length_le room, List.drop_eq_nil_of_le room]
      rfl
    rw [(secondPath first).nodeAt_succ _ ⟨height + 1, bound⟩, step]
    simp [AuthenticationPath.inputs, show (secondPath first).position.val = 1 from rfl,
      bit, secondSibling, ih low]

private theorem pairRoot (first : Hash32) (second : Option Hash32) :
    (secondPath first).root (second.getD NoteTree.uncommitted) =
      NoteTree.referenceRoot (first :: second.toList) :=
  ((secondPath first).nodeAt_depth _).symm.trans
    (pairInterval first second (NoteTree.depth - 1) (by decide))

private theorem smallTree (leaves : List Hash32) (fits : leaves.length ≤ NoteTree.capacity) :
    ∃ tree, NoteTree.Represents tree leaves := by
  obtain ⟨tree, written, _⟩ := NoteTree.append_progress (tree := NoteTree.empty) (leaves := leaves)
    (by simpa using fits)
  exact ⟨tree, by simpa using NoteTree.append_represents NoteTree.empty_represents written⟩

private def oldAt (i : Slot) : Note := ⟨prfAddr 0 0, 0, BitVec.ofNat 256 i.val, 7⟩
private def witness (flag : Bool) (path : AuthenticationPath) : Witness :=
  ⟨fun i => ⟨oldAt i, 0, path, if i = 0 then flag else false⟩,
   fun i => ⟨0, 0, prfRho 0 i 11, 0⟩, 0⟩

private def inputs (flag : Bool) (path : AuthenticationPath) (anchor : Hash32) : PublicInputs :=
  let w := witness flag path
  ⟨anchor, prfNf 0 (oldAt 0).rho, prfNf 0 (oldAt 1).rho, (w.new 0).commitment,
    (w.new 1).commitment, 0, 0, 11, prfMac 0 0 11, prfMac 0 1 11⟩

private theorem slots (i : Slot) : i = 0 ∨ i = 1 := by
  have bound := i.isLt
  by_cases first : i.val = 0
  · exact Or.inl (Fin.ext first)
  · exact Or.inr (Fin.ext (by change i.val = 1; omega))

private theorem holds (flag : Bool) (path : AuthenticationPath) (anchor : Hash32)
    (needed : flag = true → path.root (oldAt 0).commitment = anchor) :
    Holds (inputs flag path anchor) (witness flag path) where
  membership i enforced := by
    rcases slots i with rfl | rfl
    · exact needed (by simpa [witness] using enforced)
    · simp [witness] at enforced
  enforcement i nonzero := by simp [witness, oldAt] at nonzero
  balance := ⟨rfl, by change (0 : Nat) < 2 ^ 64; decide⟩
  nullifierIntegrity i := by
    rcases slots i with rfl | rfl <;> rfl
  spendAuthority _ := rfl
  nonMalleability i := by
    rcases slots i with rfl | rfl <;> rfl
  newRho _ := rfl
  newCommitment i := by
    rcases slots i with rfl | rfl <;> rfl

-- The real depth-29 fold, a represented append, repeated commitments, and a
-- zero-valued slot voluntarily enforcing its path at the second occurrence.
example :
    let cm := (oldAt 0).commitment
    let path := secondPath cm
    let leaves := [cm, cm]
    ∃ tree, NoteTree.Represents tree leaves ∧ path.position.val = 1 ∧
      PathOutcome ((witness true path).old 0) leaves := by
  intro cm path leaves
  obtain ⟨tree, rep⟩ := smallTree leaves (by decide)
  have membership : path.root cm = NoteTree.root tree :=
    (pairRoot cm (some cm)).trans (NoteTree.root_represents rep).symm
  exact ⟨tree, rep, rfl, (holds true path (NoteTree.root tree) (fun _ => membership)).pathOutcome 0
    (NoteTree.encode_interprets rep) rfl⟩

-- The same second position after just the first append is padding. A path
-- to it commits to zero in the no-collision branch; no note preimage is sought.
example (first leaf : Hash32) (agree : (secondPath first).root leaf = NoteTree.referenceRoot [first])
    (noCollision : ¬ PathCollision (secondPath first) leaf [first]) :
    ([first] : List Hash32)[(secondPath first).position.val]? = none ∧ leaf = NoteTree.uncommitted := by
  have agrees := ((secondPath first).compare_root leaf [first] agree).resolve_right noCollision
  exact ⟨rfl, agrees.1⟩

example (first : Hash32) :
    (secondPath first).root NoteTree.uncommitted = NoteTree.referenceRoot [first] := pairRoot first none

-- A wrong first sibling is a real input mismatch even with the correct
-- leaf and the correct index. Root equality here is only hypothetical.
example (leaf : Hash32)
    (agree : (secondPath 1).root leaf = NoteTree.referenceRoot [0, leaf]) :
    PathCollision (secondPath 1) leaf [0, leaf] := by
  apply AuthenticationPath.collision_of_input_mismatch _ _ _ agree ⟨0, by decide⟩
  intro same
  have wrong : (1 : Hash32) = 0 := congrArg Prod.fst same
  cases (by decide : ¬ ((1 : Hash32) = 0)) wrong

-- With a false flag the same zero-valued slot may carry a path whose root
-- is not the public anchor, while its nullifier, authority and MAC still hold.
example (path : AuthenticationPath) :
    ∃ anchor, Holds (inputs false path anchor) (witness false path) ∧
      ((witness false path).old 0).note.value = 0 ∧
      ((witness false path).old 0).path.root ((witness false path).old 0).note.commitment ≠ anchor := by
  have waived (anchor : Hash32) := holds false path anchor (fun impossible => by cases impossible)
  by_cases zero : path.root (oldAt 0).commitment = 0
  · exact ⟨1, waived 1, rfl, fun equal => (by decide : (0 : Hash32) ≠ 1) (zero.symm.trans equal)⟩
  · exact ⟨0, waived 0, rfl, zero⟩

end Zcash.Pools.Sprout.Statement.PathChecks
