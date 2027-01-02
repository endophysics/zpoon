import Ironwood.Snark.Keygen.CertificateFixedRowsReplay
import Ironwood.Snark.Keygen.CertificateFixedRowsData
import Ironwood.Snark.Keygen.CertificateConstantRowsData
import Ironwood.Snark.Keygen.CertificateRegionWritesData

namespace Zcash.Snark.Keygen

open Halo2 Layout Std Zcash.Circuits

private local instance : LawfulEqCmp (compare (α := Lex (ℕ × ℕ))) where
  eq_of_compare := by
    intro a b h
    change (compare (ofLex a).1 (ofLex b).1).then (compare (ofLex a).2 (ofLex b).2) = .eq at h
    rw [Ordering.then_eq_eq, Std.compare_eq_iff_eq, Std.compare_eq_iff_eq] at h
    exact congrArg toLex (Prod.ext h.1 h.2 : ofLex a = ofLex b)

/-- Inspect the ordered sparse image once. Comparing just its nonzero values
is sufficient because absent fixed assignments are read as zero. -/
private def nonzeroTree (tree : FixedWriteMap Fp) : List ((ℕ × ℕ) × ℕ) :=
  (tree.toList.map fun p => (ofLex p.1, p.2.val)).filter fun p => p.2 != 0

private def nonzeroRows (rows : List (List ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  (rows.zipIdx.flatMap fun (values, col) =>
    values.zipIdx.map fun (v, row) => ((3 + col, row), v)).filter fun p => p.2 != 0

private theorem mem_tree (tree : FixedWriteMap Fp) (c r v : ℕ) :
    ((c, r), v) ∈ nonzeroTree tree ↔
      (tree[toLex (c, r)]?.getD 0).val = v ∧ v ≠ 0 := by
  simp only [nonzeroTree, List.mem_filter, List.mem_map, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨key,value⟩,mem,e⟩,nz⟩
    have same : key = toLex (c,r) := congrArg toLex (Prod.mk.inj e).1
    subst key
    rw [TreeMap.mem_toList_iff_getElem?_eq_some] at mem
    exact ⟨by rw [mem]; exact (Prod.mk.inj e).2, nz⟩
  · rintro ⟨rfl,nz⟩
    refine ⟨?_,nz⟩
    cases h : tree[toLex (c,r)]? with
    | none => simp [h] at nz
    | some value => exact ⟨(toLex (c,r),value),TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩

private theorem mem_rows (rows : List (List ℕ)) (c r v : ℕ) (hc : c < rows.length) (hr : r < rows[c].length) :
    ((3 + c, r), v) ∈ nonzeroRows rows ↔ rows[c][r] = v ∧ v ≠ 0 := by
  simp only [nonzeroRows, List.mem_filter, List.mem_flatMap, List.mem_map, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨vs,k⟩,kc,⟨x,i⟩,ir,h⟩,nz⟩
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    have he := List.mk_mem_zipIdx_iff_getElem?.mp kc
    rw [List.getElem?_eq_getElem hc] at he
    cases Option.some.inj he
    exact ⟨Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans
      (List.mk_mem_zipIdx_iff_getElem?.mp ir)),nz⟩
  · rintro ⟨rfl,nz⟩
    exact ⟨⟨(rows[c],c),List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hc),
      (rows[c][r],r),List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr),rfl⟩,nz⟩

private theorem middle_of_sparse (tree : FixedWriteMap Fp) (rows : List (List ℕ))
    (count : rows.length = 11) (width : rows.all (fun r => r.length == 2048) = true)
    (image : nonzeroTree tree = nonzeroRows rows) :
    ((replayFixedRows 2048 29 tree).drop 3).take 11 = rows.map (List.map fun n : ℕ => (n : Fp)) := by
  apply List.ext_getElem (by simp [replayFixedRows, count])
  intro c hc hc'
  have col : c < rows.length := by simpa using hc'
  have hwidth := beq_iff_eq.mp (List.all_eq_true.mp width _ (List.getElem_mem col))
  simp only [replayFixedRows, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  apply List.ext_getElem (by simp [hwidth])
  intro r hr hr'
  have row : r < rows[c].length := by simpa using hr'
  simp only [List.getElem_map, List.getElem_range]
  suffices h : (tree[toLex (3+c,r)]?.getD 0).val = rows[c][r] by
    rw [← h, ZMod.natCast_zmod_val]
  have same (v : ℕ) := (mem_tree tree (3+c) r v).symm.trans
    ((show ((3+c,r),v) ∈ nonzeroTree tree ↔ ((3+c,r),v) ∈ nonzeroRows rows by rw [image]).trans
      (mem_rows rows c r v col row))
  by_cases zero : rows[c][r] = 0
  · by_contra diff
    exact diff (same _ |>.mp ⟨rfl, by rwa [← zero]⟩).1.symm
  · exact ((same _).mpr ⟨rfl,zero⟩).1

private def middleTree : FixedWriteMap Fp :=
  fixedWriteTree (Layout.constantAssignments
    (actionReducedConstantCopyEntries.map fun (v,c,r) => ((v : Fp),c,r)) ++
    actionRegionWriteData.map (fun (c,r,v) => (c,r,(v : Fp))))

private def middleRows := (fixedScalarRows.drop 3).take 11

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
private theorem checkedMiddle : nonzeroTree middleTree = nonzeroRows middleRows := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem actionMiddleAssignments_replay :
    ((replayFixedRows 2048 29 (fixedWriteTree (Layout.constantAssignments
      (actionReducedConstantCopyEntries.map fun (v,c,r) => ((v : Fp),c,r)) ++
      actionRegionWriteData.map (fun (c,r,v) => (c,r,(v : Fp)))))).drop 3).take 11 =
      ((fixedScalarRows.drop 3).take 11).map (List.map fun n : ℕ => (n : Fp)) :=
  middle_of_sparse middleTree middleRows (by decide) (by decide +kernel) checkedMiddle

end Zcash.Snark.Keygen
