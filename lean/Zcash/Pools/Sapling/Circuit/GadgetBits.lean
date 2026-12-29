module

public import Zcash.Pools.Sapling.CircuitInputs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement

/-- Canonical field value of a Bellman Boolean expression. -/
def bit : Bool → Fr
  | false => 0
  | true => 1

/-- Total projection; its agreement with a wire is proved from its Boolean constraint. -/
def readBit (x : Fr) : Bool := decide (x = 1)

@[simp] theorem readBit_bit (b : Bool) : readBit (bit b) = b := by
  cases b <;> simp [readBit, bit]

theorem boolean_row {x : Fr} : (1 - x) * x = 0 ↔ bit (readBit x) = x := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have eq := (sub_eq_zero.mp h).symm
      subst x
      exact congrArg bit (readBit_bit true)
    · subst x
      exact congrArg bit (readBit_bit false)
  · intro h
    rw [← h]
    cases readBit x <;> simp [bit]

theorem conditional_boolean_row (stop : Bool) (x : Fr) :
    (1 - bit stop - x) * x = 0 ↔ bit (readBit x) = x ∧ (stop = true → readBit x = false) := by
  cases stop
  · simpa [bit] using (boolean_row (x := x))
  · simp only [bit, sub_self, zero_sub, neg_mul, neg_eq_zero, mul_self_eq_zero, true_implies]
    constructor
    · rintro rfl
      exact ⟨congrArg bit (readBit_bit false), readBit_bit false⟩
    · rintro ⟨h, r⟩
      rw [r] at h
      exact h.symm

theorem and_row (a b : Bool) (c : Fr) : bit a * bit b = c ↔ c = bit (a && b) := by
  cases a <;> cases b <;> simp [bit, eq_comm]

theorem xor_row (a b : Bool) (c : Fr) : (2 * bit a) * bit b = bit a + bit b - c ↔
    c = bit (a ^^ b) := by
  cases a <;> cases b <;> simp [bit] <;> constructor <;> intro h <;> linear_combination h

theorem reverse_rows (s : Bool) {a b c d : Fr} :
    ((a - b) * bit s = a - c ∧ (b - a) * bit s = b - d) ↔
      c = (if s then b else a) ∧ d = (if s then a else b) := by
  cases s <;> simp [bit, sub_eq_zero, eq_comm]

theorem inputize_row (input wire : Fr) : input * 1 = wire ↔ input = wire := by simp

theorem inverse_row (x : Fr) : (∃ i : Fr, x * i = 1) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨i, h⟩ rfl
    simp at h
  · intro hx
    exact ⟨x⁻¹, mul_inv_cancel₀ hx⟩

/-- Little-endian natural value, with no field or subgroup reduction. -/
def bitsNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsNat bs

/-- Horner form of the linear combination with coefficients 1, 2, 4, … . -/
def bitsField : List Fr → Fr
  | [] => 0
  | b :: bs => b + 2 * bitsField bs

theorem bitsNat_lt (bs : List Bool) : bitsNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have h : b.toNat ≤ 1 := by cases b <;> decide
    simp only [bitsNat, List.length_cons, pow_succ]
    omega

theorem bitsField_bits (bs : List Bool) : bitsField (bs.map bit) = (bitsNat bs : Fr) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsNat, List.map_cons, bitsField, ih, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    cases b <;> rfl

theorem bitsField_read {ws : List Fr} (h : ∀ x ∈ ws, (1 - x) * x = 0) :
    bitsField ws = (bitsNat (ws.map readBit) : Fr) := by
  rw [← bitsField_bits, List.map_map]
  have eq : ws.map (bit ∘ readBit) = ws.map id :=
    List.map_congr_left fun x hx => boolean_row.mp (h x hx)
  rw [eq, List.map_id]

/-- A non-strict 255-bit unpacking binds only a field congruence. -/
theorem unpack_rows {ws : List Fr} {x : Fr} (h : ∀ b ∈ ws, (1 - b) * b = 0) :
    0 * 0 = bitsField ws - x ↔ x = (bitsNat (ws.map readBit) : Fr) := by
  rw [bitsField_read h, mul_zero, eq_comm (a := 0), sub_eq_zero, eq_comm]

/-- The selected positive-value root row cannot be bypassed by field reduction. -/
theorem root_row (value : UInt64) (root anchor : Fr) :
    (root - anchor) * (value.toNat : Fr) = 0 ↔ value = 0 ∨ root = anchor := by
  rw [mul_eq_zero, sub_eq_zero, or_comm]
  have hv : value.toNat < jubjubQ := value.toBitVec.isLt.trans (by decide)
  have e : (value.toNat : Fr) = 0 ↔ value = 0 := by
    constructor
    · intro h
      have hz := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hv, ZMod.val_zero] at hz
      exact UInt64.toNat_inj.mp hz
    · rintro rfl
      rfl
  rw [e]

end Zcash.Pools.Sapling.Circuit
