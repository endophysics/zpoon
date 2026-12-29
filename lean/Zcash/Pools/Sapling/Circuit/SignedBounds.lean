module

public import Zcash.Primitives.Pedersen.Protocol

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.SignedBounds

open Statement Statement.Jubjub
open Zcash.Primitives.Pedersen
open Zcash.Primitives.Pedersen.Protocol (segmentMeaning table table_meaning)
open Zcash.Primitives.Jubjub.GroupHash (segmentBase_nonzero)

/-- Appending a chunk adds its signed digit at the next power of 16. -/
theorem encode_append (bits : BitVec width) (first j : Nat) :
    encode bits first (j + 1) = encode bits first j + window bits (first + j) * 16 ^ j := by
  rw [encode_eq bits first (j + 1), List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, ← encode_eq]

theorem append_smul (bits : BitVec width) (first j : Nat) (base : Affine) :
    encode bits first j • base + window bits (first + j) • ((16 : Int)^j • base) =
      encode bits first (j + 1) • base := by
  rw [encode_append, add_zsmul, mul_zsmul]

theorem segment_smul (bits : BitVec width) (i : Nat) (base : Affine) :
    encode bits (63 * i) (segmentLength width i) • base = segment bits i • base :=
  congrArg (fun k : Int => k • base) (segmentScalar_eq bits i)

theorem segment_append_smul (bits : BitVec width) (i j : Nat) (base : Affine)
    (last : j + 1 = segmentLength width i) :
    encode bits (63 * i) j • base + window bits (63 * i + j) • ((16 : Int)^j • base) =
      segment bits i • base := by
  rw [append_smul, last, segment_smul]

private theorem segment_order (i : Nat) (hi : i < 4) :
    addOrderOf (segmentMeaning i) = jubjubR := by
  let k : Fin 6 := ⟨i, by omega⟩
  rw [← table_meaning 6 (by decide) k]
  exact (table 6 (by decide) k).order (segmentBase_nonzero k)

private theorem scalar_eq_zero (i : Nat) (hi : i < 4) {scalar : Int}
    (lo : -(Int.ofNat jubjubR) < scalar) (up : scalar < Int.ofNat jubjubR)
    (zero : scalar • segmentMeaning i = 0) : scalar = 0 := by
  have dvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr zero
  rw [segment_order i hi] at dvd
  exact Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.mpr ⟨lo, up⟩)

private theorem x_ne_zero_of_killed {p : Affine} (hp : Int.ofNat jubjubR • p = 0)
    (nonzero : p ≠ 0) : p.x ≠ 0 := by
  intro hx
  have he : p = -p := by
    apply Edwards.Affine.ext
    · change p.x = -p.x
      rw [hx, neg_zero]
    · rfl
  have htwo : (2 : Int) • p = 0 := by
    rw [two_zsmul]
    exact (congrArg (p + ·) he).trans (add_neg_cancel p)
  have odd : Int.ofNat jubjubR = (Int.ofNat jubjubR / 2) * 2 + 1 := by decide
  rw [odd, add_zsmul, mul_zsmul, htwo, smul_zero, one_zsmul, zero_add] at hp
  exact nonzero hp

private theorem scalar_x_ne_zero (i : Nat) (hi : i < 4) {scalar : Int}
    (lo : -(Int.ofNat jubjubR) < scalar) (up : scalar < Int.ofNat jubjubR)
    (nz : scalar ≠ 0) : (scalar • segmentMeaning i).x ≠ 0 := by
  let k : Fin 6 := ⟨i, by omega⟩
  have killed : Int.ofNat jubjubR • segmentMeaning i = 0 := by
    rw [← table_meaning 6 (by decide) k]
    exact affine_killed _
  exact x_ne_zero_of_killed (scale_killed killed scalar)
    (fun h => nz (scalar_eq_zero i hi lo up h))

private theorem window_bounds (bits : BitVec width) (first : Nat) :
    -4 ≤ window bits first ∧ window bits first ≤ 4 ∧ window bits first ≠ 0 :=
  signedDigit_bounds _ _ _

/-- The window weight dominates the entire prefix since the digits have magnitude at most 4. -/
private theorem prefix_lt_place (bits : BitVec width) (first j : Nat) :
    -((16 : Int)^j) < encode bits first j ∧ encode bits first j < (16 : Int)^j := by
  obtain ⟨lo, up⟩ := encode_bounds bits first j
  have pos : 0 < (16 : Int)^j := pow_pos (by decide) _
  omega

private theorem digit_span (j : Nat) (digit : Int) (lo : -4 ≤ digit) (up : digit ≤ 4)
    (nz : digit ≠ 0) :
    -(4 * (16 : Int)^j) ≤ digit * (16 : Int)^j ∧ digit * (16 : Int)^j ≤ 4 * (16 : Int)^j ∧
      (digit * (16 : Int)^j ≤ -((16 : Int)^j) ∨ (16 : Int)^j ≤ digit * (16 : Int)^j) := by
  have nonneg : 0 ≤ (16 : Int)^j := pow_nonneg (by decide) _
  refine ⟨by simpa only [neg_mul] using mul_le_mul_of_nonneg_right lo nonneg,
    mul_le_mul_of_nonneg_right up nonneg, ?_⟩
  rcases (show digit ≤ -1 ∨ 1 ≤ digit by omega) with low | high
  · exact .inl (by simpa only [neg_mul, one_mul] using mul_le_mul_of_nonneg_right low nonneg)
  · exact .inr (by simpa only [one_mul] using mul_le_mul_of_nonneg_right high nonneg)

private theorem place_bound {j : Nat} (hj : j < 63) :
    5 * (16 : Int)^j < Int.ofNat jubjubR := by
  have weight : (16 : Int)^j ≤ 16^62 := pow_le_pow_right₀ (by decide) (by omega)
  have order : 5 * (16 : Int)^62 < Int.ofNat jubjubR := by decide
  omega

/-- Every nonempty in-segment prefix has a nonzero Edwards x-coordinate. -/
theorem prefix_x_ne_zero (bits : BitVec width) (first j i : Nat) (hi : i < 4)
    (positive : 0 < j) (hj : j ≤ 63) : (encode bits first j • segmentMeaning i).x ≠ 0 := by
  obtain ⟨lo, up⟩ := encode_bounds bits first j
  have weight : (16 : Int)^j ≤ 16^63 := pow_le_pow_right₀ (by decide) hj
  have order : 4 * ((16 : Int)^63 - 1) < 15 * Int.ofNat jubjubR := by decide
  refine scalar_x_ne_zero i hi (by omega) (by omega) ?_
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact encode_nonzero bits first n

/-- In particular, all four unsigned table entries and their negatives are valid. -/
theorem digit_smul_x_ne_zero (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 63)
    (digit : Int) (lo : -4 ≤ digit) (up : digit ≤ 4) (nz : digit ≠ 0) :
    (digit • ((16 : Int)^j • segmentMeaning i)).x ≠ 0 := by
  rw [← mul_zsmul]
  obtain ⟨lower, upper, apart⟩ := digit_span j digit lo up nz
  have bound := place_bound hj
  have pos : 0 < (16 : Int)^j := pow_pos (by decide) _
  exact scalar_x_ne_zero i hi (by omega) (by omega) (by omega)

theorem window_x_ne_zero (bits : BitVec width) (first j i : Nat) (hi : i < 4) (hj : j < 63) :
    (window bits (first + j) • ((16 : Int)^j • segmentMeaning i)).x ≠ 0 := by
  obtain ⟨lo, up, nz⟩ := window_bounds bits (first + j)
  exact digit_smul_x_ne_zero i hi j hj _ lo up nz

theorem initial_x_ne_zero (bits : BitVec width) (first i : Nat) (hi : i < 4) :
    (window bits first • segmentMeaning i).x ≠ 0 := by
  simpa only [Nat.add_zero, pow_zero, one_zsmul] using window_x_ne_zero bits first 0 i hi (by decide)

/-- The affine input and output domains of the SDK's incomplete Montgomery addition. -/
structure Step (acc digit : Affine) : Prop where
  prefixX : acc.x ≠ 0
  digitX : digit.x ≠ 0
  sumX : (acc + digit).x ≠ 0
  distinct : acc ≠ digit
  notOpposite : acc ≠ -digit

theorem step (bits : BitVec width) (first j i : Nat) (hi : i < 4) (positive : 0 < j)
    (hj : j < 63) : Step (encode bits first j • segmentMeaning i)
      (window bits (first + j) • ((16 : Int)^j • segmentMeaning i)) := by
  have sumX : (encode bits first j • segmentMeaning i +
      window bits (first + j) • ((16 : Int)^j • segmentMeaning i)).x ≠ 0 := by
    rw [append_smul]
    exact prefix_x_ne_zero bits first (j + 1) i hi (by omega) (by omega)
  refine ⟨prefix_x_ne_zero bits first j i hi positive (by omega),
    window_x_ne_zero bits first j i hi hj, sumX, ?_, ?_⟩
  · intro eq
    let digit := window bits (first + j)
    obtain ⟨lo, up, nz⟩ := window_bounds bits (first + j)
    obtain ⟨lower, upper, apart⟩ := digit_span j digit lo up nz
    obtain ⟨prefixLo, prefixUp⟩ := prefix_lt_place bits first j
    have bound := place_bound hj
    have killed : (encode bits first j - digit * (16 : Int)^j) • segmentMeaning i = 0 := by
      rw [sub_zsmul, mul_zsmul, eq]
      exact add_neg_cancel _
    have same := scalar_eq_zero i hi (by omega) (by omega) killed
    omega
  · intro opposite
    apply sumX
    rw [opposite, neg_add_cancel]
    rfl

end Zcash.Pools.Sapling.Circuit.SignedBounds
