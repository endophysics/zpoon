import Ironwood.Circuits.Action.Shape.SelectorMap
import Std.Data.TreeMap.Lemmas

namespace Zcash.Snark.Keygen

open Halo2 Layout Std Zcash.Circuits Zcash.Circuits.Action

abbrev FixedWriteMap (F : Type) := TreeMap (Lex (ℕ × ℕ)) F

private theorem fixed_compare_eq (a b : ℕ × ℕ) :
    compare (toLex a) (toLex b) = .eq ↔ a = b := by
  change (compare a.1 b.1).then (compare a.2 b.2) = .eq ↔ a = b
  rw [Ordering.then_eq_eq, Std.compare_eq_iff_eq, Std.compare_eq_iff_eq]
  exact Prod.ext_iff.symm

private def writeFixed {F : Type} (tree : FixedWriteMap F)
    (assignment : FixedAssignment F) : FixedWriteMap F :=
  tree.insert (toLex assignment.cell) assignment.2.2

/-- The sparse model retains the compiler's write order, including repeated writes. -/
def fixedWriteTree {F : Type} (writes : List (FixedAssignment F)) : FixedWriteMap F :=
  writes.foldl writeFixed ∅

private theorem foldWriteFixed_spec {F : Type} (writes : List (FixedAssignment F))
    (initial : FixedWriteMap F) (cell : ℕ × ℕ) :
    match (writes.foldl writeFixed initial)[toLex cell]? with
    | none => initial[toLex cell]? = none ∧ cell ∉ writes.map FixedAssignment.cell
    | some value => initial[toLex cell]? = some value ∨ (cell.1, cell.2, value) ∈ writes := by
  induction writes generalizing initial with
  | nil =>
    cases h : initial[toLex cell]? <;> simp [h]
  | cons assignment rest ih =>
    simp only [List.foldl_cons]
    have ht := ih (writeFixed initial assignment)
    cases h : (rest.foldl writeFixed (writeFixed initial assignment))[toLex cell]? with
    | none =>
      simp only [h] at ht
      simp only [List.map_cons, List.mem_cons, not_or]
      have hinit := ht.1
      simp only [writeFixed, TreeMap.getElem?_insert, fixed_compare_eq] at hinit
      split at hinit
      · contradiction
      · exact ⟨hinit, Ne.symm ‹assignment.cell ≠ cell›, ht.2⟩
    | some value =>
      simp only [h] at ht
      simp only [List.mem_cons]
      rcases ht with ht | hmem
      · simp only [writeFixed, TreeMap.getElem?_insert, fixed_compare_eq] at ht
        split at ht
        · right; left
          rcases assignment with ⟨column, row, assignedValue⟩
          rcases cell with ⟨col, index⟩
          simp only [FixedAssignment.cell, Prod.mk.injEq, Option.some.injEq] at *
          exact ⟨‹column = col ∧ row = index›.1.symm,
            ‹column = col ∧ row = index›.2.symm, ht.symm⟩
        · exact Or.inl ht
      · exact Or.inr (Or.inr hmem)

theorem fixedWriteTree_spec {F : Type} (writes : List (FixedAssignment F)) (cell : ℕ × ℕ) :
    match (fixedWriteTree writes)[toLex cell]? with
    | none => cell ∉ writes.map FixedAssignment.cell
    | some value => (cell.1, cell.2, value) ∈ writes := by
  have spec := foldWriteFixed_spec writes ∅ cell
  unfold fixedWriteTree
  cases hit : (writes.foldl writeFixed ∅)[toLex cell]? <;> simpa [hit] using spec

/-- The dense model allocates output rows once, after all fixed writes have been placed. -/
def replayFixedRows {F : Type} [Zero F] (n cols : ℕ)
    (tree : FixedWriteMap F) : List (List F) :=
  (List.range cols).map fun column => (List.range n).map fun row =>
    tree[toLex (column, row)]?.getD 0

def actionRawFixed : List (FixedAssignment Fp) :=
  Layout.rawAssignments (actionCircuit.usableRowsAt actionCircuit.domainExponent)
    actionCircuit.selectorMap actionCircuit.constraintSystem actionCircuit.operations

/-- A direct extensional bridge from Clean's dense result to the sparse write model. -/
theorem actionFixedRows_eq_replay : actionCircuit.fixedRows =
    replayFixedRows actionCircuit.n actionCircuit.fixedColumnCount (fixedWriteTree actionRawFixed) := by
  refine List.ext_getElem (by simp [replayFixedRows]) ?_
  intro column hcol hcol'
  have hc : column < actionCircuit.fixedColumnCount := by simpa using hcol
  have hlen := actionCircuit.fixedRows_getD_length column hc
  rw [List.getD_eq_getElem _ _ hcol] at hlen
  refine List.ext_getElem (by simp [replayFixedRows, hlen]) ?_
  intro row hrow hrow'
  have hr : row < actionCircuit.n := by simpa only [hlen] using hrow
  simp only [replayFixedRows, List.getElem_map, List.getElem_range]
  have hspec := fixedWriteTree_spec actionRawFixed (column, row)
  cases htree : (fixedWriteTree actionRawFixed)[toLex (column, row)]? with
  | none =>
    have habsent : (column, row) ∉ actionRawFixed.map FixedAssignment.cell := by
      simpa [htree] using hspec
    have hnot : (column, row) ∉ actionCircuit.fixedAssignments.map FixedAssignment.cell := by
      intro h
      obtain ⟨assignment, hmem, hcell⟩ := List.mem_map.mp h
      apply habsent
      rw [← hcell]
      exact actionCircuit.fixedAssignment_cell_mem_raw_of_mem assignment hmem
    have hzero := actionCircuit.fixedRows_getD_getD_eq_zero_of_not_mem column row hnot hc hr
    simpa only [List.getD_eq_getElem _ _ hcol, List.getD_eq_getElem _ _ hrow,
      Option.getD_none] using hzero
  | some value =>
    have hwrite : (column, row, value) ∈ actionRawFixed := by
      simpa [htree] using hspec
    have hvalue := actionCircuit.fixedRows_getD_getD_eq_of_mem (column, row, value)
      (actionCircuit.mem_fixedAssignments_of_mem_raw _ hwrite) hc hr
    simpa only [List.getD_eq_getElem _ _ hcol, List.getD_eq_getElem _ _ hrow,
      Option.getD_some] using hvalue

end Zcash.Snark.Keygen
