import Ironwood.Snark.Keygen.CertificateFixedRowsReplay

namespace Zcash.Snark.Keygen

open Halo2 Layout Std

variable {F : Type}

/-- Read just one cell in the compiler's write order. In particular later
region assignments can target the same column as the constant assignments. -/
private def readWrites (column row : ℕ) (writes : List (FixedAssignment F)) (start : Option F) : Option F :=
  writes.foldl (fun value a => if a.cell = (column, row) then some a.2.2 else value) start

private theorem readWrites_append (column row : ℕ) (xs ys : List (FixedAssignment F)) (start : Option F) :
    readWrites column row (xs ++ ys) start = readWrites column row ys (readWrites column row xs start) :=
  List.foldl_append

private theorem readWrites_skip {column : ℕ} (row : ℕ) {writes : List (FixedAssignment F)}
    (skip : ∀ a ∈ writes, a.1 ≠ column) (start : Option F) :
    readWrites column row writes start = start := by
  induction writes with
  | nil => rfl
  | cons a xs ih =>
    have ne : a.cell ≠ (column, row) := fun h => skip a List.mem_cons_self (congrArg Prod.fst h)
    simp only [readWrites, List.foldl_cons, ne, ↓reduceIte]
    exact ih fun b hb => skip b (List.mem_cons_of_mem _ hb)

private theorem fixed_lookup (column row : ℕ) (writes : List (FixedAssignment F)) :
    (fixedWriteTree writes)[toLex (column, row)]? = readWrites column row writes none := by
  have loop (xs : List (FixedAssignment F)) (initial : FixedWriteMap F) :
      (xs.foldl (fun m a => m.insert (toLex a.cell) a.2.2) initial)[toLex (column, row)]? =
        readWrites column row xs initial[toLex (column, row)]? := by
    induction xs generalizing initial with
    | nil => rfl
    | cons a xs ih =>
      have cmp : compare (toLex a.cell) (toLex (column, row)) = .eq ↔ a.cell = (column, row) := by
        change (compare a.cell.1 column).then (compare a.cell.2 row) = .eq ↔ _
        rw [Ordering.then_eq_eq, Std.compare_eq_iff_eq, Std.compare_eq_iff_eq]
        rw [Prod.ext_iff]
      simp only [List.foldl_cons, ih, TreeMap.getElem?_insert, cmp, readWrites]
  exact loop writes ∅

/-- Split one actual sparse replay into the three disjoint column bands.
No bound on row indices or uniqueness of writes is needed. -/
theorem replayFixedRows_split [Zero F] (n cols : ℕ)
    (tables constants selectors regions : List (FixedAssignment F))
    (ht : ∀ a ∈ tables, a.1 < 3) (hc : ∀ a ∈ constants, 3 ≤ a.1 ∧ a.1 < 14)
    (hs : ∀ a ∈ selectors, 14 ≤ a.1) (hr : ∀ a ∈ regions, 3 ≤ a.1 ∧ a.1 < 14) :
    replayFixedRows n cols (fixedWriteTree (tables ++ constants ++ selectors ++ regions)) =
      (replayFixedRows n cols (fixedWriteTree tables)).take 3 ++
      ((replayFixedRows n cols (fixedWriteTree (constants ++ regions))).drop 3).take 11 ++
      (replayFixedRows n cols (fixedWriteTree selectors)).drop 14 := by
  let allRows := replayFixedRows n cols (fixedWriteTree (tables ++ constants ++ selectors ++ regions))
  have splitRows : allRows = allRows.take 3 ++ (allRows.drop 3).take 11 ++ allRows.drop 14 := by
    rw [List.append_assoc, show allRows.drop 14 = (allRows.drop 3).drop 11 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  refine splitRows.trans (congrArg₂ List.append (congrArg₂ List.append ?_ ?_) ?_)
  · apply List.ext_getElem (by simp [allRows, replayFixedRows])
    intro col h _
    have low : col < 3 := Nat.lt_of_lt_of_le h (List.length_take_le _ _)
    simp only [allRows, replayFixedRows, List.getElem_take, List.getElem_map, List.getElem_range]
    apply List.map_congr_left
    intro row _
    rw [fixed_lookup, fixed_lookup, readWrites_append, readWrites_append, readWrites_append,
      readWrites_skip row (writes := regions) (fun a ha => by have := hr a ha; omega),
      readWrites_skip row (writes := selectors) (fun a ha => by have := hs a ha; omega),
      readWrites_skip row (writes := constants) (fun a ha => by have := hc a ha; omega)]
  · apply List.ext_getElem (by simp [allRows, replayFixedRows])
    intro col h _
    have mid : col < 11 := Nat.lt_of_lt_of_le h (List.length_take_le _ _)
    simp only [allRows, replayFixedRows, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    apply List.map_congr_left
    intro row _
    simp only [fixed_lookup, readWrites_append,
      readWrites_skip (column := 3 + col) row (writes := tables) (fun a ha => by have := ht a ha; omega),
      readWrites_skip (column := 3 + col) row (writes := selectors) (fun a ha => by have := hs a ha; omega)]
  · apply List.ext_getElem (by simp [allRows, replayFixedRows])
    intro col _ _
    simp only [allRows, replayFixedRows, List.getElem_drop, List.getElem_map, List.getElem_range]
    apply List.map_congr_left
    intro row _
    simp only [fixed_lookup, readWrites_append,
      readWrites_skip (column := 14 + col) row (writes := tables) (fun a ha => by have := ht a ha; omega),
      readWrites_skip (column := 14 + col) row (writes := constants) (fun a ha => by have := hc a ha; omega),
      readWrites_skip (column := 14 + col) row (writes := regions) (fun a ha => by have := hr a ha; omega)]

end Zcash.Snark.Keygen
