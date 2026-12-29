module

public import Zcash.Pools.Sapling.Circuit.GadgetMul
public import Zcash.Pools.Sapling.Circuit.Output

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows

/-- The selected region from on-curve g_d through the third double and the
    final inverse constraint. The two initial coordinate allocations add no
    separate constraints. -/
def checkedBaseRows (w : XY) (idx : Nat) : List Constraint :=
  interpret w (.aux idx) (.aux (idx+1)) (.aux (idx+2)) ++
  double w (adjacentPair (idx+6)) (.aux (idx+3)) (.aux (idx+4)) (.aux (idx+5)) ++
  double (adjacentPair (idx+6)) (adjacentPair (idx+11)) (.aux (idx+8)) (.aux (idx+9)) (.aux (idx+10)) ++
  double (adjacentPair (idx+11)) (adjacentPair (idx+16)) (.aux (idx+13)) (.aux (idx+14)) (.aux (idx+15)) ++
  [nonzero (.aux (idx+16)) (.aux (idx+18))]

theorem checkedBase_reads {σ : Var → Fr} (h1 : σ one = 1) {w : XY} {idx : Nat}
    (h : Holds σ (checkedBaseRows w idx)) :
    ∃ p : Affine, Reads σ w p ∧ group.nonSmall (ofAffine p).val = true := by
  simp only [checkedBaseRows, holds_append, holds_single] at h
  obtain ⟨p, hx, hy⟩ := (EdwardsGadget.interpret_iff ..).mp
    ⟨_, _, _, (interpret_holds σ h1 ..).mp h.1.1.1.1⟩
  have rp : Reads σ w p := ⟨hx.symm, hy.symm⟩
  have twice := double_reads σ h1 rp h.1.1.1.2
  have four := double_reads σ h1 twice h.1.1.2
  have eight := double_reads σ h1 four h.1.2
  have xne := (inverse_row _).mp ⟨_, (nonzero_holds σ h1 ..).mp h.2⟩
  have sum : ((p+p)+(p+p))+((p+p)+(p+p)) = (8 : Nat) • p := by
    rw [← two_nsmul (p+p + (p+p)), ← two_nsmul (p+p), ← two_nsmul p, smul_smul, smul_smul,
      show (2 * 2 * 2 : Nat) = 8 by decide]
  refine ⟨p, rp, (cofactor_nonSmall _).mpr ?_⟩
  rw [← sum]
  exact eight.1 ▸ xne

/-- Literal equality of a contiguous row region, including coefficients and
    term order. Diagnostic names are not used in the checker. -/
def matchesRegion (system : System) (atRow : Nat) (rows : List Constraint) : Bool :=
  decide (((system.rows.drop atRow).take rows.length) = rows)

theorem holds_region {s : System} {a : Assignment} (hs : Satisfied s a)
    {atRow : Nat} {rows : List Constraint} (hr : matchesRegion s atRow rows = true) : Holds a.get rows := by
  have eq := of_decide_eq_true hr
  intro row hm
  rw [← eq] at hm
  exact hs.2.2 row (List.drop_subset _ _ (List.take_subset _ _ hm))

def outputEpkBits : List Var := outputLayout.ephemeralSecret.toList

def outputEpkRows : List Constraint :=
  let out := mulOut outputLayout.diversifiedBase 2310 outputEpkBits
  mulRows outputLayout.diversifiedBase 2310 outputEpkBits ++
    [inputize (.primary 3) out.x, inputize (.primary 4) out.y]

def outputEpkMatches (system : System) : Bool :=
  matchesRegion system 1265 (checkedBaseRows outputLayout.diversifiedBase 1265) &&
  matchesRegion system 2061 (outputEpkBits.map boolean) &&
  matchesRegion system 2313 outputEpkRows

/-- Exact selected Output diversified-base and ephemeral-key fragment. The
    check must be run on the supplied artifact, not on just an SDK count or
    an equality of one evaluated assignment. This does not claim note or
    value-commitment correctness. -/
theorem output_ephemeral_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : outputEpkMatches s = true) :
    (outputWitness a.get).diversifiedBase.WellFormed ∧
    group.nonSmall (outputWitness a.get).diversifiedBase = true ∧
    (XY.mk (.primary 3) (.primary 4)).read a.get = group.scale
      (Int.ofNat (outputWitness a.get).ephemeralSecret.val) (outputWitness a.get).diversifiedBase := by
  have h1 : a.get one = 1 := by
    change (a.primary[0]?.getD 0) = 1
    rw [hs.2.1.2.2]
    rfl
  simp only [outputEpkMatches, Bool.and_eq_true] at hm
  obtain ⟨gd, hgd, nonsmall⟩ := checkedBase_reads h1 (holds_region hs hm.1.1)
  have hg : (outputWitness a.get).diversifiedBase = (ofAffine gd).val := hgd.point
  have hb (b : Var) (h : b ∈ outputEpkBits) : bit (readBit (a.get b)) = a.get b :=
    (boolean_holds a.get h1 b).mp (holds_region hs hm.1.2 _ (List.mem_map_of_mem h))
  have hm' := holds_region hs hm.2
  simp only [outputEpkRows, holds_append, holds_cons, holds_nil, and_true] at hm'
  have ne : outputEpkBits ≠ [] := by
    have hl : outputEpkBits.length = 252 := by simp [outputEpkBits, outputLayout]
    intro eq
    rw [eq] at hl
    contradiction
  obtain ⟨b, bs, eq⟩ := List.ne_nil_iff_exists_cons.mp ne
  have hmuls := hm'.1
  rw [eq] at hmuls
  have hout := mul_reads a.get h1 b bs hgd (eq ▸ hb) (fun _ => false) hmuls
  have heqa : ((outputWitness a.get).ephemeralSecret.val : Nat) = bitsNat ((b :: bs).map (readBit ∘ a.get)) := by
    change (readWord a.get outputLayout.ephemeralSecret).toNat = _
    rw [readWord_toNat, ← eq]
    rfl
  have hepkX := (inputize_holds a.get h1 ..).mp hm'.2.1
  have hepkY := (inputize_holds a.get h1 ..).mp hm'.2.2
  rw [eq] at hepkX hepkY
  have hpub : Reads a.get ⟨.primary 3, .primary 4⟩ (bitsNat ((b :: bs).map (readBit ∘ a.get)) • gd) :=
    ⟨hepkX.trans hout.1, hepkY.trans hout.2⟩
  refine ⟨hg ▸ (ofAffine gd).property, hg ▸ nonsmall, ?_⟩
  rw [hpub.point, hg, heqa]
  change _ = Coordinates.scale _ (ofAffine gd).val
  rw [scale_refines _ (ofAffine gd), toAffine_ofAffine,
    show ∀ n : Nat, (Int.ofNat n) • gd = n • gd from natCast_zsmul gd]

end Zcash.Pools.Sapling.Circuit
