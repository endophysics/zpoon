/- Adapted from craftsoldier/equihash-lean at 03511f58af476c15964e00328f849cc1f5dccdb1
   (MIT OR Apache-2.0); see LICENSE-MIT and LICENSE-APACHE. -/
module

public import Zcash.Primitives.Equihash.Blocks
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Primitives.Equihash

open Spec

/-- A bit sequence read as a big-endian number. -/
def bitsVal (b : Bits) : ℕ := b.foldl (fun a x => 2 * a + x.toNat) 0

theorem foldl_bitsVal (b : Bits) (a : ℕ) :
    b.foldl (fun a x => 2 * a + x.toNat) a = a * 2 ^ b.length + bitsVal b := by
  induction b generalizing a with
  | nil => simp [bitsVal]
  | cons x b ih =>
    simp only [List.foldl_cons, bitsVal] at *
    rw [ih, ih (2 * 0 + x.toNat)]
    simp [pow_succ]; ring

theorem bitsVal_append (a b : Bits) : bitsVal (a ++ b) = bitsVal a * 2 ^ b.length + bitsVal b := by
  simp only [bitsVal, List.foldl_append]
  exact foldl_bitsVal b _

theorem bitsVal_cons (x : Bool) (a : Bits) :
    bitsVal (x :: a) = x.toNat * 2 ^ a.length + bitsVal a := by
  rw [show x :: a = [x] ++ a from rfl, bitsVal_append]
  simp [bitsVal]

theorem bitsVal_lt (b : Bits) : bitsVal b < 2 ^ b.length := by
  induction b with
  | nil => simp [bitsVal]
  | cons x a ih =>
    rw [bitsVal_cons, List.length_cons, Nat.pow_succ]
    cases x <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add] <;> omega

/-- Big-endian representation is injective on sequences of one length. -/
theorem bitsVal_inj {a b : Bits} (h : a.length = b.length) (hv : bitsVal a = bitsVal b) :
    a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [bitsVal_cons, bitsVal_cons, h] at hv
      have ha := bitsVal_lt a
      have hb := bitsVal_lt b
      rw [h] at ha
      -- The leading bit is the quotient by `2^|b|`.
      have hq : ∀ (z : Bool) (v : ℕ), v < 2 ^ b.length →
          (z.toNat * 2 ^ b.length + v) / 2 ^ b.length = z.toNat := fun z v hv => by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hv, add_zero]
      have hxy : x.toNat = y.toNat := by rw [← hq x _ ha, hv, hq y _ hb]
      rw [hxy] at hv
      rw [ih h (by omega), show x = y by cases x <;> cases y <;> simp_all]


/-! ## Bits of bytes -/
def bebits (w x : ℕ) : Bits := (List.range w).map fun j => x.testBit (w - 1 - j)

/-- On its domain, `I2BEBSP` is `bebits` of the value, by definition. -/
theorem I2BEBSP_eq_bebits (w : ℕ) (x : Fin (2 ^ w)) : I2BEBSP w x = bebits w x.val := rfl

/-- `bebits w x` has `w` bits. -/
theorem length_bebits (w x : ℕ) : (bebits w x).length = w := by simp [bebits]

/-- One more bit puts `x`'s bit `w` in front: the most significant bit comes first. -/
theorem bebits_succ (w x : ℕ) : bebits (w + 1) x = x.testBit w :: bebits w x := by
  simp only [bebits, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left fun j _ => ?_⟩
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1
  omega

/-- `bebits w x`, read back: `x mod 2^w`. -/
theorem bitsVal_bebits (w x : ℕ) : bitsVal (bebits w x) = x % 2 ^ w := by
  induction w with
  | zero => simp [bebits, bitsVal, Nat.mod_one]
  | succ w ih =>
    rw [bebits_succ, bitsVal_cons, length_bebits, ih, Nat.toNat_testBit, Nat.pow_succ,
      Nat.mod_mul]
    ring

/-- A bit sequence is `bebits` of its value. -/
theorem bebits_bitsVal (b : Bits) : bebits b.length (bitsVal b) = b :=
  bitsVal_inj (length_bebits _ _) (by rw [bitsVal_bebits, Nat.mod_eq_of_lt (bitsVal_lt b)])

/-- `EncodesSolution` depends only on the indices' values. -/
theorem encodesSolution_iff (p : Spec.Params) (soln : List Byte) (i : List (Index p)) :
    EncodesSolution p soln i ↔
      bitsOfBytes soln = (i.map (·.val)).flatMap fun j => bebits (p.digitBits + 1) (j - 1) := by
  simp [EncodesSolution, I2BEBSP_eq_bebits]

/-- Stream through `count` consecutive MSB-first fields without rescanning earlier bits. -/
def chunks (width : Nat) : Nat → Bits → List Nat
  | 0, _ => []
  | count + 1, bits => bitsVal (bits.take width) :: chunks width count (bits.drop width)

theorem chunks_length (width count : Nat) (bits : Bits) :
    (chunks width count bits).length = count := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih => simp [chunks, ih]

theorem chunks_bound (width count : Nat) (bits : Bits) :
    ∀ j ∈ chunks width count bits, j < 2 ^ width := by
  induction count generalizing bits with
  | zero => simp [chunks]
  | succ count ih =>
    simp only [chunks, List.mem_cons]
    intro j h
    rcases h with rfl | h
    · exact (bitsVal_lt (bits.take width)).trans_le
        (Nat.pow_le_pow_right (by decide) (by simp))
    · exact ih _ j h

theorem chunks_encode (width count : Nat) (bits : Bits) (h : bits.length = count * width) :
    (chunks width count bits).flatMap (bebits width) = bits := by
  induction count generalizing bits with
  | zero =>
    have : bits = [] := by simpa using h
    simp [this, chunks]
  | succ count ih =>
    have head : (bits.take width).length = width := by simp [h, Nat.succ_mul]
    have tail : (bits.drop width).length = count * width := by simp [h, Nat.succ_mul]
    have hb := bebits_bitsVal (bits.take width)
    rw [head] at hb
    simpa only [chunks, List.flatMap_cons, ih _ tail, hb] using
      List.take_append_drop width bits

theorem chunks_of_encoding (width : Nat) (is : List Nat) (h : ∀ j ∈ is, j < 2 ^ width) :
    chunks width is.length (is.flatMap (bebits width)) = is := by
  induction is with
  | nil => rfl
  | cons j rest ih =>
    have len := length_bebits width j
    simp only [List.flatMap_cons, List.length_cons, chunks, List.take_left' len,
      List.drop_left' len, bitsVal_bebits, Nat.mod_eq_of_lt (h j (by simp))]
    rw [ih (fun l hl => h l (by simp [hl]))]

theorem length_flatMap_bebits (width : Nat) (is : List Nat) :
    (is.flatMap (bebits width)).length = is.length * width := by
  induction is with
  | nil => simp
  | cons x l ih => simp [length_bebits, ih, Nat.succ_mul, Nat.add_comm]

/-- Every decoded index fits the mathematical wire range. -/
theorem chunks_index (p : Spec.Params) (count : Nat) (bits : Bits) :
    ∀ j ∈ chunks (p.digitBits + 1) count bits, j < p.N :=
  chunks_bound _ _ _

/-- At the exact bit extent the decoding re-encodes all bytes; no suffix is ignored. -/
theorem chunks_encodes (p : Spec.Params) (count : Nat) (bytes : List Byte)
    (h : (bitsOfBytes bytes).length = count * (p.digitBits + 1)) :
    EncodesSolution p bytes
      (succIndices p _ (chunks_index p count (bitsOfBytes bytes))) := by
  rw [encodesSolution_iff, map_val_succIndices]
  simp only [List.flatMap_map, Nat.add_sub_cancel]
  exact (chunks_encode _ _ _ h).symm

/-- Any exact canonical encoding decodes in order to the original indices less one. -/
theorem chunks_decodes (p : Spec.Params) (bytes : List Byte) (is : List (Index p))
    (h : EncodesSolution p bytes is) :
    (bitsOfBytes bytes).length = is.length * (p.digitBits + 1) ∧
      chunks (p.digitBits + 1) is.length (bitsOfBytes bytes) = is.map (fun j => j.val - 1) := by
  rw [encodesSolution_iff] at h
  simp only [List.flatMap_map] at h
  let js := is.map (fun j => j.val - 1)
  have he : bitsOfBytes bytes = js.flatMap (bebits (p.digitBits + 1)) := by
    simpa only [js, List.flatMap_map, Function.comp] using h
  have hlen : js.length = is.length := by simp [js]
  refine ⟨by rw [he, length_flatMap_bebits, hlen], ?_⟩
  change _ = js
  rw [he, ← hlen]
  exact chunks_of_encoding _ _ (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    have hi : i.val ≤ 2 ^ (p.digitBits + 1) := i.property.2
    have hp := Nat.two_pow_pos (p.digitBits + 1)
    omega)

end Zcash.Primitives.Equihash
