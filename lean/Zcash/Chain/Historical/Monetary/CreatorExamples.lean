module

import Zcash.Chain.Historical.Monetary.CreatorInventory

namespace Zcash.Chain.Historical.Monetary.CreatorExamples

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open CheckedHistory (AcceptedOccurrence)

/-- Source projection fixtures, not independently authenticated blocks. -/
private def tx : Transaction :=
  ⟨0, 5, true, 0, 0, 0, 0, [], [], by decide, [], 0, [], [90], none, none, none, none⟩

private def block (hash : Hash32) (height : Nat) : AcceptedOccurrence :=
  ⟨⟨#[]⟩, ⟨0, hash, 0, 4, 0, 0, 0, 0, 0, [tx]⟩, height, ⟨0, 0, 0⟩⟩

private def first : Note := ⟨⟨.sapling, 10, 0⟩, 90, 2⟩
private def second : Note := ⟨⟨.sapling, 11, 1⟩, 90, 9⟩
private def sibling : Note := ⟨⟨.sapling, 12, 1⟩, 90, 9⟩

private theorem createdFirst : CreationAt [block 10 1, block 11 2] first :=
  (CreationAt.next (blocks := []) (block := block 10 1) (i := 0) rfl rfl rfl).extend [block 11 2]

private theorem createdSecond : CreationAt [block 10 1, block 11 2] second :=
  CreationAt.next (blocks := [block 10 1]) (block := block 11 2) (i := 0) rfl rfl rfl

private theorem createdSibling : CreationAt [block 10 1, block 12 2] sibling :=
  CreationAt.next (blocks := [block 10 1]) (block := block 12 2) (i := 0) rfl rfl rfl

-- A later Spend at position 1 resolves the second creator, despite the
-- identical commitment at position 0. No creator identity is assumed.
example (opened : Note) (placed : CreationAt [block 10 1, block 11 2] opened)
    (pool : opened.occurrence.pool = .sapling) (position : opened.occurrence.position = 1) :
    opened.occurrence = second.occurrence ∧ opened.occurrence ≠ first.occurrence := by
  have same := (placed.sameSite createdSecond pool position).1
  exact ⟨same, fun equal => (by decide : second.occurrence ≠ first.occurrence) (same.symm.trans equal)⟩

example : (.sapling : ShieldedPool).commitments [block 10 1, block 11 2] = [90, 90] ∧
    CreationAt [block 10 1, block 11 2] first ∧ CreationAt [block 10 1, block 11 2] second :=
  ⟨rfl, createdFirst, createdSecond⟩

-- The second position is allocated in the parent, but not at the earlier
-- eligible cut. Finding its encoding at the earlier root is insufficient.
example : ¬ CreationAt ([block 10 1, block 11 2].take 1) second := by
  intro wrong
  have allocated : 1 < 1 := wrong.position_lt
  exact (Nat.lt_irrefl _) allocated

-- On the sibling branch the identical payload occupies the same allocated
-- position but belongs to a different original block, so the first branch's
-- creator cannot satisfy the source lookup.
example : ¬ CreationAt [block 10 1, block 12 2] second := by
  intro wrong
  exact (by decide : second.occurrence ≠ sibling.occurrence) (wrong.sameSite createdSibling rfl rfl).1

end Zcash.Chain.Historical.Monetary.CreatorExamples
