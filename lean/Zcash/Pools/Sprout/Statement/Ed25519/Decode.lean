module

public import Zcash.Pools.Sprout.Statement.Ed25519.Sqrt
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

/-- The square of the recovered x coordinate, for every y in the base field. -/
def decompressionRadicand (y : F) : F := (y ^ 2 - 1) / (1 + df * y ^ 2)

private theorem sq_radicand (q : Point) :
    fp q.x ^ 2 = decompressionRadicand (fp q.y) ↔ q.onCurve := by
  rw [Point.onCurve_iff, decompressionRadicand, eq_div_iff (decodeDenominator _)]
  constructor <;> intro h <;> linear_combination -h

private theorem neg_parity (x : F) (hx : x ≠ 0) :
    (-x).val % 2 = 1 - x.val % 2 := by
  have : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have hlt := ZMod.val_lt x
  have hodd : p % 2 = 1 := by decide
  omega

private def signedRoot (x : F) (sign : Nat) : F :=
  if x.val % 2 = sign then x else -x

private theorem signedRoot_sq (x : F) (sign : Nat) : (signedRoot x sign) ^ 2 = x ^ 2 := by
  unfold signedRoot
  split
  · rfl
  · exact neg_sq x

private theorem signedRoot_parity (x : F) {sign : Nat} (hs : sign < 2) :
    (signedRoot x sign).val = 0 ∨ (signedRoot x sign).val % 2 = sign := by
  unfold signedRoot
  split
  · exact Or.inr ‹_›
  · rename_i hne
    by_cases hz : x = 0
    · left; simp [hz]
    · right; rw [neg_parity x hz]; omega

private theorem fp_y_of_decodes {raw : Nat} {q : Point} (hq : Decodes raw q) :
    fp q.y = ((raw % 2 ^ 255 : Nat) : F) := by
  change (q.y.val : F) = _
  rw [hq.2.1, ZMod.natCast_mod]

/-- All 256-bit words with square decompression radicand are admitted. Reduce
only the low 255 bits modulo p; the high bit selects parity unless x is zero.
No point, subgroup or canonical-encoding filter is applied. -/
@[no_expose] def decodeChecked (raw : Nat) : Option {q : Point // Decodes raw q} :=
  if hr : raw < 2 ^ 256 then
    let y : F := ((raw % 2 ^ 255 : Nat) : F)
    match h : sqrtProfile.sqrt? (decompressionRadicand y) with
    | none => none
    | some x =>
      let sign := raw / 2 ^ 255
      let q : Point := ⟨fpFin (signedRoot x sign), fpFin y⟩
      some ⟨q, hr, ZMod.val_natCast p (raw % 2 ^ 255), (sq_radicand q).mp (by
        change fp (fpFin (signedRoot x sign)) ^ 2 = decompressionRadicand (fp (fpFin y))
        rw [fp_fpFin, fp_fpFin, signedRoot_sq, pow_two]
        exact sqrtProfile.sqrt?_mul_self h),
        signedRoot_parity x (by dsimp only [sign]; omega)⟩
  else none

/-- Raw little-endian word decoding, without the erased proof in the result. -/
def decode (raw : Nat) : Option Point := (decodeChecked raw).map (·.val)

/-- The original word determines the point uniquely, even if the word is not
canonical or its decoded point has small order. -/
theorem decodes_unique {raw : Nat} {q r : Point} (hq : Decodes raw q) (hr : Decodes raw r) : q = r := by
  have hy : q.y = r.y := Fin.ext (hq.2.1.trans hr.2.1.symm)
  have hs : fp q.x ^ 2 = fp r.x ^ 2 := by
    rw [(sq_radicand q).mpr hq.2.2.1, (sq_radicand r).mpr hr.2.2.1, hy]
  have hx : q.x = r.x := by
    apply fp_injective
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    by_cases hz : fp r.x = 0
    · simpa only [hz, neg_zero] using he
    have hrx : r.x.val ≠ 0 := by
      rw [← ZMod.val_cast_of_lt r.x.isLt]
      exact fun h => hz ((ZMod.val_eq_zero (fp r.x)).mp h)
    have hqx : q.x.val ≠ 0 := by
      rw [← ZMod.val_cast_of_lt q.x.isLt]
      exact fun h => hz (neg_eq_zero.mp (he.symm.trans ((ZMod.val_eq_zero (fp q.x)).mp h)))
    have hparity := (hq.2.2.2.resolve_left hqx).trans (hr.2.2.2.resolve_left hrx).symm
    have hp := neg_parity (fp r.x) hz
    rw [← he, show (fp q.x).val = q.x.val from ZMod.val_cast_of_lt q.x.isLt,
      show (fp r.x).val = r.x.val from ZMod.val_cast_of_lt r.x.isLt] at hp
    omega
  cases q; cases r
  exact Point.mk.injEq .. |>.mpr ⟨hx, hy⟩

private theorem decodeChecked_none_iff_sqrt_none {raw : Nat} (hr : raw < 2 ^ 256) :
    decodeChecked raw = none ↔
      sqrtProfile.sqrt? (decompressionRadicand ((raw % 2 ^ 255 : Nat) : F)) = none := by
  unfold decodeChecked
  rw [dite_eq_left hr]
  dsimp only
  split <;> simp_all

private theorem decodeChecked_exists {raw : Nat} {q : Point} (hq : Decodes raw q) :
    ∃ r, decodeChecked raw = some r := by
  have hs := (sq_radicand q).mpr hq.2.2.1
  rw [fp_y_of_decodes hq, pow_two] at hs
  obtain ⟨x, hx⟩ := sqrtProfile.sqrt?_isSome_of_isSquare ⟨fp q.x, hs.symm⟩
  cases hd : decodeChecked raw with
  | none =>
    have hn := (decodeChecked_none_iff_sqrt_none hq.1).mp hd
    rw [hx] at hn
    contradiction
  | some r => exact ⟨r, rfl⟩

/-- The executable decoder is both sound and complete for the existing raw
consensus relation, for any natural-number input. -/
theorem decode_eq_some_iff {raw : Nat} {q : Point} :
    decode raw = some q ↔ Decodes raw q := by
  unfold decode
  cases h : decodeChecked raw with
  | none =>
    refine iff_of_false (by simp) ?_
    intro hq
    obtain ⟨r, hr⟩ := decodeChecked_exists hq
    rw [h] at hr
    contradiction
  | some r =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun hq => hq ▸ r.property, decodes_unique r.property⟩

theorem decodeChecked_none_iff {raw : Nat} :
    decodeChecked raw = none ↔ ¬ ∃ q, Decodes raw q := by
  cases h : decodeChecked raw with
  | none =>
    refine iff_of_true rfl ?_
    rintro ⟨q, hq⟩
    obtain ⟨r, hr⟩ := decodeChecked_exists hq
    rw [h] at hr
    contradiction
  | some r => exact iff_of_false (by simp) (fun h => h ⟨r.val, r.property⟩)

theorem decode_none_iff {raw : Nat} : decode raw = none ↔ ¬ ∃ q, Decodes raw q := by
  rw [← decodeChecked_none_iff]
  simp [decode]

theorem decode_out_of_range {raw : Nat} (hr : 2 ^ 256 ≤ raw) : decode raw = none :=
  decode_none_iff.mpr fun ⟨_, hq⟩ => (Nat.not_lt_of_ge hr) hq.1

/-- Among in-range words the only decoding failure is a nonsquare radicand. -/
theorem decode_none_iff_nonsquare {raw : Nat} (hr : raw < 2 ^ 256) :
    decode raw = none ↔ ¬ IsSquare (decompressionRadicand ((raw % 2 ^ 255 : Nat) : F)) := by
  rw [decode, Option.map_eq_none_iff, decodeChecked_none_iff_sqrt_none hr]
  cases h : sqrtProfile.sqrt? (decompressionRadicand ((raw % 2 ^ 255 : Nat) : F)) with
  | none =>
    refine iff_of_true rfl ?_
    intro hs
    obtain ⟨x, hx⟩ := sqrtProfile.sqrt?_isSome_of_isSquare hs
    rw [h] at hx
    contradiction
  | some x =>
    exact iff_of_false (by simp) (fun hn => hn ⟨x, (sqrtProfile.sqrt?_mul_self h).symm⟩)

end Zcash.Pools.Sprout.Statement.Ed25519
