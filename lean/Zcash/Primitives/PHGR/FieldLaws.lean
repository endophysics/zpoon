module

public import Zcash.Primitives.PHGR.Primes
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Fp2

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

/-- The arithmetic already uses the canonical residue model. -/
def Fq.embedding : FieldOps.Embedding Fq Fq where
  toFun := id
  injective := fun _ _ h => h
  map_add _ _ := rfl
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl
  map_zero := rfl
  map_one := rfl
  map_inverse _ := rfl
  map_square _ := rfl
  beq_iff _ _ := decide_eq_true_iff
  isZero_iff _ := decide_eq_true_iff

namespace Fq2

instance : AddCommGroup Fq2 where
  add_assoc := Fp2.add_assoc Fq.embedding
  zero_add := Fp2.zero_add Fq.embedding
  add_zero := Fp2.add_zero Fq.embedding
  neg_add_cancel := Fp2.neg_add_cancel Fq.embedding
  add_comm := Fp2.add_comm Fq.embedding
  sub_eq_add_neg := Fp2.sub_eq_add_neg Fq.embedding
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommRing Fq2 where
  left_distrib := Fp2.left_distrib Fq.embedding
  right_distrib := Fp2.right_distrib Fq.embedding
  zero_mul := Fp2.zero_mul Fq.embedding
  mul_zero := Fp2.mul_zero Fq.embedding
  mul_assoc := Fp2.mul_assoc Fq.embedding
  one_mul := Fp2.one_mul Fq.embedding
  mul_one := Fp2.mul_one Fq.embedding
  mul_comm := Fp2.mul_comm Fq.embedding

theorem sq_ne_neg_one (a : Fq) : a * a ≠ -1 := Fp2.zmod_mul_self_ne_neg_one (by decide) a

instance : Field Fq2 where
  inv := Fp2.inverse
  exists_pair_ne := ⟨0, 1, Fp2.zero_ne_one Fq.embedding⟩
  mul_inv_cancel _ h := Fp2.mul_inverse_cancel Fq.embedding sq_ne_neg_one h
  inv_zero := Fp2.inverse_zero Fq.embedding
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _

@[simp] theorem fieldOps_inv (a : Fq2) : FieldOps.inverse a = a⁻¹ := rfl
@[simp] theorem fieldOps_inv_fq (a : Fq) : FieldOps.inverse a = a⁻¹ := rfl

/-- Arithmetic multiplication is reduction modulo `t²+1` in the canonical basis. -/
theorem mul_components (a b : Fq2) : a * b = mk (a.re * b.re - a.im * b.im) (a.re * b.im + a.im * b.re) := by
  apply Fp2.ext
  · rfl
  · exact Fp2.mul_c1_eq Fq.embedding a b

@[simp] theorem mulXi_eq (a : Fq2) : mulXi a = a * xi := by
  rw [mul_components]
  change mk (9 * a.re - a.im) (9 * a.im + a.re) = mk (a.re * 9 - a.im * 1) (a.re * 1 + a.im * 9)
  congr 1 <;> ring

@[simp] theorem mulFp_eq (a : Fq2) (x : Fq) : a.mulFp x = a * ofFq x := Fp2.mulFp_eq Fq.embedding a x

/-- Scalar residues and base residues inhabit distinct prime fields. -/
theorem base_ne_scalar : q ≠ r := by decide

end Fq2

end Zcash.Primitives.PHGR
