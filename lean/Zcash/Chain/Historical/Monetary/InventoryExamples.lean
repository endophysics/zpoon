module

import Zcash.Chain.Historical.Monetary.Inventory

namespace Zcash.Chain.Historical.Monetary.InventoryExamples

/-- Supplied arithmetic rows, not authenticated block fixtures. The two
Orchard openings have equal value and commitment but distinct positions. -/
private def first : Note := ⟨⟨.orchard, 10, 0⟩, 90, 9⟩
private def twin : Note := ⟨⟨.orchard, 10, 1⟩, 90, 9⟩
private def disabled : Note := ⟨⟨.ironwood, 11, 0⟩, 90, 0⟩
private def positive : Spend := ⟨.orchard, 41, 9, some first.occurrence⟩
private def zero : Spend := ⟨.ironwood, 41, 0, none⟩
private def cut : Inventory := Inventory.initial [first, twin]
private def block : Batch := ⟨[positive, zero], [disabled]⟩
private def tip : Inventory := cut.advance block

private theorem cut_valid : cut.Valid := Inventory.initial_valid (by decide)

private theorem installed : cut.Step block := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro s selected nonzero
    change s ∈ [positive, zero] at selected
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl
    · exact ⟨first, by simp [cut, Inventory.initial], rfl, rfl, rfl⟩
    · exact False.elim (Nat.not_lt_zero _ nonzero)
  · intro a atA b atB id useA useB
    change a ∈ [positive, zero] at atA
    change b ∈ [positive, zero] at atB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atA atB
    rcases atA with rfl | rfl <;> rcases atB with rfl | rfl
    · rfl
    · simp [zero, Spend.consumed] at useB
    · simp [zero, Spend.consumed] at useA
    · rfl

-- Only the positive creator occurrence is consumed. The zero-nullifier row
-- with equal bytes in another namespace and the disabled tree row remain.
example : tip.outstanding = [twin, disabled] ∧ tip.spends = [positive, zero] := by decide

example : (cut.value .orchard : Int) = 18 ∧ (tip.value .orchard : Int) = 9 ∧
    (tip.value .ironwood : Int) = 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (installed.value_change cut_valid .orchard).trans (by decide)
  · exact (installed.value_change cut_valid .ironwood).trans (by decide)

-- Neither replaying the old key nor substituting a distinct wire key can
-- consume the first opening again; the surviving twin is not that origin.
example (key : Zcash.Types.Hash32) :
    ¬tip.Step ⟨[⟨.orchard, key, 9, some first.occurrence⟩], []⟩ := by
  intro step
  let row : Spend := ⟨.orchard, key, 9, some first.occurrence⟩
  have here : row ∈ [row] := by simp
  have value : 0 < row.value := show 0 < 9 by decide
  obtain ⟨note, shown, matchesNote⟩ := step.positive_outstanding here value
  have left : note ∈ [twin, disabled] := shown
  rcases List.mem_cons.mp left with rfl | tail
  · have impossible : some first.occurrence ≠ some twin.occurrence := by decide
    exact impossible matchesNote.1
  · have eq := List.mem_singleton.mp tail
    subst note
    have impossible : some first.occurrence ≠ some disabled.occurrence := by decide
    exact impossible matchesNote.1

-- The same commitment at the same position in a sibling creator cannot
-- authorize a spend attributed to the old branch.
private def siblingNote : Note := ⟨⟨.orchard, 20, 0⟩, 90, 9⟩

example : ¬(Inventory.initial [siblingNote]).Step ⟨[positive], []⟩ := by
  intro step
  obtain ⟨note, member, opening⟩ := step.positive_outstanding (show positive ∈ [positive] by simp)
    (show 0 < positive.value by decide)
  rw [Inventory.outstanding_initial, List.mem_singleton] at member
  subst note
  exact (show some first.occurrence ≠ some siblingNote.occurrence by decide) opening.1

end Zcash.Chain.Historical.Monetary.InventoryExamples
