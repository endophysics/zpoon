module

public import Zcash.Pools.Sapling.Circuit.WitnessEdwards
public import Zcash.Pools.Sapling.Circuit.SystemStrictRange

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessInputs

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch WitnessEdwards

/-- Read affine coordinates without imposing subgroup membership or changing
    a supplied witness's representation. The construction proof obtains the
    curve equation from the independently declared witness domain. -/
def affine? (p : Point) : Option Affine :=
  let x := toField p.u
  let y := toField p.v
  if h : y^2 - x^2 = 1 + d*x^2*y^2 then some ⟨x, y, h⟩ else none

theorem affine?_of_wellFormed (p : Point) (h : p.WellFormed) :
    affine? p = some (toAffine ⟨p,h⟩) := by
  have hcurve := (onCurve_iff p).mp h.1
  simp [affine?, hcurve, toAffine]

/-- Auxiliary values for a contiguous little-endian word. The caller supplies
    its full width, not a prime-subgroup scalar or a canonical field word. -/
def wordValues (width n : Nat) : Array Fr := Array.ofFn (fun j : Fin width => bit (n.testBit j.val))

@[simp] theorem wordValues_size (width n : Nat) : (wordValues width n).size = width := by
  simp [wordValues]

theorem wordValues_at (σ : Var → Fr) (idx width n : Nat) (i : Fin width) :
    overlay σ idx (wordValues width n) (.aux (idx + i.val)) = bit (n.testBit i.val) := by
  rw [overlay_at σ idx (wordValues width n) i.val (by simp)]
  simp [wordValues]

theorem wordValues_bit (σ : Var → Fr) (idx width n : Nat) {w : Var}
    (hw : w ∈ (auxSpan idx width).toList) :
    let τ := overlay σ idx (wordValues width n)
    bit (readBit (τ w)) = τ w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < width := by simpa using hi
  simp only [Vector.getElem_toList, auxSpan, Vector.getElem_ofFn]
  rw [wordValues_at σ idx width n ⟨i,hi'⟩, readBit_bit]

theorem wordValues_before (idx width : Nat) {w : Var}
    (hw : w ∈ (auxSpan idx width).toList) : Before (idx+width) w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [Vector.length_toList] at hi
  simp only [Vector.getElem_toList, auxSpan, Vector.getElem_ofFn, before_aux]
  omega

theorem wordValues_rows (σ : Var → Fr) (idx width n : Nat) (h1 : σ one = 1) :
    Holds (overlay σ idx (wordValues width n)) ((auxSpan idx width).toList.map boolean) := by
  intro row h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  exact (boolean_holds (overlay σ idx (wordValues width n)) h1 v).mpr
    (wordValues_bit σ idx width n hv)

theorem wordValues_rows_before (idx width : Nat) :
    RowsBefore (idx+width) ((auxSpan idx width).toList.map boolean) := by
  intro row h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  simp [boolean, RowBefore, wordValues_before idx width hv]

theorem wordValues_read (σ : Var → Fr) (idx : Nat) (x : BitVec width) :
    readWord (overlay σ idx (wordValues width x.toNat)) (auxSpan idx width) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (readWord (overlay σ idx (wordValues width x.toNat)) (auxSpan idx width)).getLsbD i =
    (readWord (overlay σ idx (wordValues width x.toNat)) (auxSpan idx width)).toNat.testBit i from rfl,
    readWord_toNat, Zcash.Pools.Sapling.Circuit.System.Strict.bitsNat_bit,
    List.getElem?_eq_getElem (by simp [hi])]
  simp only [List.getElem_map, Option.getD_some, Vector.getElem_toList, auxSpan, Vector.getElem_ofFn,
    Function.comp_apply]
  rw [wordValues_at σ idx width x.toNat ⟨i,hi⟩, readBit_bit]
  rfl

/-- Exact allocated products and coordinates for the checked-base region.
    Only the final inverse needs the semantic non-small-order hypothesis. -/
def checkedBaseValues (p : Affine) : Array Fr :=
  let p2 := p+p
  let p4 := p2+p2
  let p8 := p4+p4
  interpretValues p ++ doubleValues p ++ doubleValues p2 ++ doubleValues p4 ++ #[p8.x⁻¹]

@[simp] theorem interpretValues_size (p : Affine) : (interpretValues p).size = 3 := rfl

@[simp] theorem checkedBaseValues_size (p : Affine) : (checkedBaseValues p).size = 19 := by
  simp only [checkedBaseValues, Array.size_append, interpretValues_size, doubleValues_size]
  rfl

private theorem interpret_before (idx : Nat) (w : XY) (hx : Before idx w.x) (hy : Before idx w.y) :
    RowsBefore (idx+3) (interpret w (.aux idx) (.aux (idx+1)) (.aux (idx+2))) := by
  have e : idx ≤ idx+3 := by omega
  simp [interpret, RowBefore, before_mono e hx, before_mono e hy]

set_option maxHeartbeats 600000 in
theorem checkedBaseValues_complete (σ : Var → Fr) (idx : Nat) (w : XY) (p : Affine)
    (h1 : σ one = 1) (h : Reads σ w p) (hx : Before idx w.x) (hy : Before idx w.y)
    (hn : group.nonSmall (ofAffine p).val = true) :
    Holds (overlay σ idx (checkedBaseValues p)) (checkedBaseRows w idx) ∧
      RowsBefore (idx+19) (checkedBaseRows w idx) := by
  let p2 := p+p
  let p4 := p2+p2
  let p8 := p4+p4
  let allocation := interpretValues p
  let inv : Array Fr := #[p8.x⁻¹]
  let s0 := overlay σ idx allocation
  let s1 := overlay s0 (idx+3) (doubleValues p)
  let s2 := overlay s1 (idx+8) (doubleValues p2)
  let s3 := overlay s2 (idx+13) (doubleValues p4)
  let s4 := overlay s3 (idx+18) inv
  have eq : overlay σ idx (checkedBaseValues p) = s4 := by
    change overlay σ idx (allocation ++ doubleValues p ++ doubleValues p2 ++ doubleValues p4 ++ inv) = s4
    rw [overlay_append, overlay_append, overlay_append, overlay_append]
    simp only [s4, s3, s2, s1, s0, inv, allocation, Array.size_append, doubleValues_size, interpretValues_size]
  have r0 := interpretation_rows s0 h1 w p idx (reads_preserved σ idx allocation hx hy h)
    (overlay_at σ idx allocation 0 (by change 0 < 3; decide))
    (overlay_at σ idx allocation 1 (by change 1 < 3; decide))
    (overlay_at σ idx allocation 2 (by change 2 < 3; decide))
  have b0 := interpret_before idx w hx hy
  have in0 := reads_preserved σ idx allocation hx hy h
  have x0 := before_mono (show idx ≤ idx+3 by omega) hx
  have y0 := before_mono (show idx ≤ idx+3 by omega) hy
  have r1 := double_rows s0 (idx+3) w p h1 in0 x0 y0
  have b1 := double_before (idx+3) w x0 y0
  have d1 := double_writes s0 (idx+3) p
  have r2 := double_rows s1 (idx+8) (adjacentPair (idx+6)) p2 h1 d1 (by simp [adjacentPair]) (by simp [adjacentPair])
  have b2 := double_before (idx+8) (adjacentPair (idx+6)) (by simp [adjacentPair]) (by simp [adjacentPair])
  have d2 := double_writes s1 (idx+8) p2
  have r3 := double_rows s2 (idx+13) (adjacentPair (idx+11)) p4 h1 d2 (by simp [adjacentPair]) (by simp [adjacentPair])
  have b3 := double_before (idx+13) (adjacentPair (idx+11)) (by simp [adjacentPair]) (by simp [adjacentPair])
  have d3 := double_writes s2 (idx+13) p4
  have eight : p8 = (8 : Nat) • p := by
    change ((p+p)+(p+p))+((p+p)+(p+p)) = _
    rw [← two_nsmul (p+p + (p+p)), ← two_nsmul (p+p), ← two_nsmul p, smul_smul, smul_smul]
    rfl
  have nonzero : p8.x ≠ 0 := by rw [eight]; exact (cofactor_nonSmall p).mp hn
  have xr : s4 (.aux (idx+16)) = p8.x :=
    (overlay_before s3 (idx+18) inv (show Before (idx+18) (.aux (idx+16)) by simp)).trans d3.1
  have ir : s4 (.aux (idx+18)) = p8.x⁻¹ := overlay_at s3 (idx+18) inv 0 (by change 0 < 1; decide)
  have ri : Holds s4 [GadgetRows.nonzero (.aux (idx+16)) (.aux (idx+18))] := by
    rw [holds_single, nonzero_holds s4 h1, xr, ir]
    exact mul_inv_cancel₀ nonzero
  have bi : RowsBefore (idx+19) [GadgetRows.nonzero (.aux (idx+16)) (.aux (idx+18))] := by
    simp [GadgetRows.nonzero, RowBefore]
  have u0 : RowsBefore (idx+3) _ := b0
  have all1 := (overlay_rows s0 (idx+3) (doubleValues p) u0).mpr r0
  have all2 := (overlay_rows s1 (idx+8) (doubleValues p2) (rowsBefore_append _ _ _ |>.mpr
    ⟨rowsBefore_mono (by omega) b0, b1⟩)).mpr ((holds_append ..).mpr ⟨all1,r1⟩)
  have all3 := (overlay_rows s2 (idx+13) (doubleValues p4) (rowsBefore_append _ _ _ |>.mpr
    ⟨(rowsBefore_append _ _ _).mpr ⟨rowsBefore_mono (by omega) b0, rowsBefore_mono (by omega) b1⟩, b2⟩)).mpr
    ((holds_append ..).mpr ⟨all2,r2⟩)
  have all4 := (overlay_rows s3 (idx+18) inv (rowsBefore_append _ _ _ |>.mpr
    ⟨(rowsBefore_append _ _ _).mpr ⟨(rowsBefore_append _ _ _).mpr
      ⟨rowsBefore_mono (by omega) b0, rowsBefore_mono (by omega) b1⟩, rowsBefore_mono (by omega) b2⟩, b3⟩)).mpr
    ((holds_append ..).mpr ⟨all3,r3⟩)
  rw [eq]
  refine ⟨(holds_append ..).mpr ⟨all4,ri⟩, ?_⟩
  simp only [checkedBaseRows, rowsBefore_append]
  exact ⟨⟨⟨⟨rowsBefore_mono (by omega) b0, rowsBefore_mono (by omega) b1⟩,
    rowsBefore_mono (by omega) b2⟩, rowsBefore_mono (by omega) b3⟩, bi⟩

end Zcash.Pools.Sapling.Circuit.WitnessInputs
