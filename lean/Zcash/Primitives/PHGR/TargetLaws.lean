module

public import Zcash.Primitives.PHGR.Target
public import Zcash.Primitives.PHGR.FieldLaws

/-! Multiplication in the BN quotient tower agrees with reduced polynomial
multiplication. The target operations below inherit the ring laws and integer
powers, independently of the executable scheduling of products and squares. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

namespace Fq6

@[ext] theorem ext {a b : Fq6} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem zero_c0 : (0 : Fq6).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Fq6).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Fq6).c2 = 0 := rfl
@[simp] theorem one_c0 : (1 : Fq6).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Fq6).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Fq6).c2 = 0 := rfl
@[simp] theorem add_c0 (a b : Fq6) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Fq6) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Fq6) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem sub_c0 (a b : Fq6) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Fq6) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Fq6) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem neg_c0 (a : Fq6) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Fq6) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Fq6) : (-a).c2 = -a.c2 := rfl

/-- Cubic schoolbook multiplication, reducing `v³` to `ξ`. -/
theorem mul_eq (a b : Fq6) : a * b =
    ⟨a.c0*b.c0 + (a.c1*b.c2 + a.c2*b.c1)*Fq2.xi,
     a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c2*Fq2.xi,
     a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0⟩ := by
  change mul a b = _
  unfold mul
  simp only [Fq2.mulXi_eq]
  apply Fq6.ext <;> dsimp only <;> ring

@[simp] theorem mul_c0 (a b : Fq6) : (a*b).c0 = a.c0*b.c0 + (a.c1*b.c2 + a.c2*b.c1)*Fq2.xi :=
  congrArg Fq6.c0 (mul_eq a b)
@[simp] theorem mul_c1 (a b : Fq6) : (a*b).c1 = a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c2*Fq2.xi :=
  congrArg Fq6.c1 (mul_eq a b)
@[simp] theorem mul_c2 (a b : Fq6) : (a*b).c2 = a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 :=
  congrArg Fq6.c2 (mul_eq a b)

local macro "coefficient_ring" : tactic => `(tactic| apply Fq6.ext <;> simp only [
  zero_c0, zero_c1, zero_c2, one_c0, one_c1, one_c2, add_c0, add_c1, add_c2,
  sub_c0, sub_c1, sub_c2, neg_c0, neg_c1, neg_c2, mul_c0, mul_c1, mul_c2] <;> ring)

instance : AddCommGroup Fq6 where
  add_assoc _ _ _ := by coefficient_ring
  zero_add _ := by coefficient_ring
  add_zero _ := by coefficient_ring
  neg_add_cancel _ := by coefficient_ring
  add_comm _ _ := by coefficient_ring
  sub_eq_add_neg _ _ := by coefficient_ring
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommRing Fq6 where
  left_distrib _ _ _ := by coefficient_ring
  right_distrib _ _ _ := by coefficient_ring
  zero_mul _ := by coefficient_ring
  mul_zero _ := by coefficient_ring
  mul_assoc _ _ _ := by coefficient_ring
  one_mul _ := by coefficient_ring
  mul_one _ := by coefficient_ring
  mul_comm _ _ := by coefficient_ring

/-- The cubic indeterminate in the reduced basis. -/
def v : Fq6 := ⟨0, 1, 0⟩

@[simp] theorem mulV_eq (a : Fq6) : a.mulV = a * v := by
  rw [mul_eq]; unfold mulV v
  simp [Fq2.mulXi_eq]

end Fq6

namespace Fq12

@[ext] theorem ext {a b : Fq12} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem zero_c0 : (0 : Fq12).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Fq12).c1 = 0 := rfl
@[simp] theorem one_c0 : (1 : Fq12).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Fq12).c1 = 0 := rfl
@[simp] theorem add_c0 (a b : Fq12) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Fq12) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : Fq12) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Fq12) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem neg_c0 (a : Fq12) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Fq12) : (-a).c1 = -a.c1 := rfl

/-- Quadratic schoolbook multiplication, reducing `w²` to `v`. -/
theorem mul_eq (a b : Fq12) : a * b =
    ⟨a.c0*b.c0 + (a.c1*b.c1)*Fq6.v, a.c0*b.c1 + a.c1*b.c0⟩ := by
  change mul a b = _
  unfold mul
  simp only [Fq6.mulV_eq]
  apply Fq12.ext
  · rfl
  · dsimp only
    ring

@[simp] theorem mul_c0 (a b : Fq12) : (a*b).c0 = a.c0*b.c0 + (a.c1*b.c1)*Fq6.v :=
  congrArg Fq12.c0 (mul_eq a b)
@[simp] theorem mul_c1 (a b : Fq12) : (a*b).c1 = a.c0*b.c1 + a.c1*b.c0 :=
  congrArg Fq12.c1 (mul_eq a b)

local macro "coefficient_ring" : tactic => `(tactic| apply Fq12.ext <;> simp only [
  zero_c0, zero_c1, one_c0, one_c1, add_c0, add_c1, sub_c0, sub_c1, neg_c0, neg_c1, mul_c0, mul_c1] <;> ring)

instance : AddCommGroup Fq12 where
  add_assoc _ _ _ := by coefficient_ring
  zero_add _ := by coefficient_ring
  add_zero _ := by coefficient_ring
  neg_add_cancel _ := by coefficient_ring
  add_comm _ _ := by coefficient_ring
  sub_eq_add_neg _ _ := by coefficient_ring
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommRing Fq12 where
  left_distrib _ _ _ := by coefficient_ring
  right_distrib _ _ _ := by coefficient_ring
  zero_mul _ := by coefficient_ring
  mul_zero _ := by coefficient_ring
  mul_assoc _ _ _ := by coefficient_ring
  one_mul _ := by coefficient_ring
  mul_one _ := by coefficient_ring
  mul_comm _ _ := by coefficient_ring

theorem square_eq (a : Fq12) : a.square = a * a := by
  rw [square, mul_eq]
  simp only [Fq6.mulV_eq]
  apply Fq12.ext <;> dsimp only <;> ring

/-- The executable binary chain agrees with ordinary exponentiation in the
polynomial-quotient ring. -/
theorem pow_eq (a : Fq12) (n : Nat) : a.pow n = a ^ n := by
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    rw [pow]
    split_ifs with h0 h1 hodd
    · simp [h0]
    · simp [h1]
    · rw [ih (n / 2) (by omega), square_eq, ← pow_two, ← pow_mul, ← pow_succ',
        show 2 * (n / 2) + 1 = n by omega]
    · rw [ih (n / 2) (by omega), square_eq, ← pow_two, ← pow_mul, show 2 * (n / 2) = n by omega]

/-- Embedding of the cubic subfield into the target. -/
def ofFq6 : Fq6 →+* Fq12 where
  toFun x := ⟨x, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by apply Fq12.ext <;> simp
  map_mul' _ _ := by apply Fq12.ext <;> simp

/-- Embedding of the quadratic coefficients into the target. -/
def ofFq2 : Fq2 →+* Fq12 where
  toFun x := ⟨⟨x, 0, 0⟩, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by apply Fq12.ext <;> apply Fq6.ext <;> simp
  map_mul' _ _ := by apply Fq12.ext <;> apply Fq6.ext <;> simp

/-- The basis element corresponding to the adjoined sixth root of `ξ`. -/
def w : Fq12 := ⟨0, 1⟩

theorem w_sq : w ^ 2 = ofFq6 Fq6.v := by
  rw [pow_two]
  apply Fq12.ext <;> simp [w, ofFq6]

theorem w_pow_six : w ^ 6 = ofFq2 Fq2.xi := by
  rw [show (6 : Nat) = 2 * 3 by decide, pow_mul, w_sq, ← map_pow, pow_succ, pow_two]
  apply Fq12.ext <;> apply Fq6.ext <;> simp [ofFq6, ofFq2, Fq6.v]

end Fq12

end Zcash.Primitives.PHGR
