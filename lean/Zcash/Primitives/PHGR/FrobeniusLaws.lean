module

public import Zcash.Primitives.PHGR.Pairing
public import Zcash.Primitives.PHGR.TargetField
import Mathlib.Algebra.CharP.Algebra

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

namespace Fq2

def includeFq : Fq →+* Fq2 where
  toFun := ofFq
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    apply Fp2.ext
    · rfl
    · change (0 : Fq) = 0 + 0
      simp
  map_mul' x y := by
    change mk (x*y) 0 = mk x 0 * mk y 0
    rw [mul_components]
    change mk (x*y) 0 = mk (x*y - 0*0) (x*0 + 0*y)
    simp

@[simp] theorem includeFq_apply (x : Fq) : includeFq x = mk x 0 := rfl

instance : CharP Fq2 q := charP_of_injective_ringHom includeFq.injective q

private theorem includeFq_pow_q (x : Fq) : includeFq x ^ q = includeFq x := by
  rw [← map_pow]
  exact congrArg includeFq (ZMod.pow_card x)

private theorem i_sq : (Fp2.i : Fq2) ^ 2 = -1 := by
  rw [pow_two, mul_components]
  change mk (0*0 - 1*1) (0*1 + 1*0) = mk (-1) (-0)
  simp

private theorem i_pow_q : (Fp2.i : Fq2) ^ q = -Fp2.i := by
  rw [show q = 2 * (2 * (q / 4) + 1) + 1 by decide +kernel, pow_succ, pow_mul, i_sq,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

private theorem basis (x : Fq2) : x = includeFq x.re + includeFq x.im * Fp2.i := by
  rw [mul_components]
  apply Fp2.ext <;> simp [show (Fp2.i : Fq2) = mk 0 1 from rfl, mk, re, im]

/-- The `q`-power is complex conjugation since `q = 3 mod 4`. -/
theorem pow_q_eq_conjugate (x : Fq2) : x ^ q = x.conjugate := by
  conv_lhs => rw [basis x]
  rw [add_pow_expChar, mul_pow, includeFq_pow_q, includeFq_pow_q, i_pow_q, mul_neg,
    mul_components]
  apply Fp2.ext <;> simp [show (Fp2.i : Fq2) = mk 0 1 from rfl, Fp2.conjugate, mk, re, im]

end Fq2

/-- The two pinned twist constants are powers of the quadratic nonresidue. -/
theorem frobeniusX_eq : frobeniusX = Fq2.xi ^ ((q - 1) / 3) := calc
  frobeniusX = Fp2.powNat Fq2.xi ((q - 1) / 3) := by decide +kernel
  _ = _ := Fp2.powNat_eq_npow (inferInstance : Monoid Fq2) rfl (fun _ _ => rfl) _ _

theorem frobeniusY_eq : frobeniusY = Fq2.xi ^ ((q - 1) / 2) := calc
  frobeniusY = Fp2.powNat Fq2.xi ((q - 1) / 2) := by decide +kernel
  _ = _ := Fp2.powNat_eq_npow (inferInstance : Monoid Fq2) rfl (fun _ _ => rfl) _ _

namespace Represented

/-- Embed twist coordinates by multiplying by the second and third powers of
`w`; preserve infinity separately. -/
def untwist : G2 → Affine Fq12
  | .infinity => .infinity
  | .point x y => .point (Fq12.ofFq2 x * Fq12.w ^ 2) (Fq12.ofFq2 y * Fq12.w ^ 3)

/-- Raising the untwisted coordinates to the ambient Frobenius power is the
same operation as the executable twist Frobenius followed by untwisting. -/
theorem untwist_frobenius (p : G2) :
    untwist (G2.frobenius p) =
      match untwist p with
      | .infinity => .infinity
      | .point x y => .point (x ^ q) (y ^ q) := by
  cases p with
  | infinity => rfl
  | point x y =>
    simp only [untwist, G2.frobenius, Affine.point.injEq, mul_pow, ← map_pow, Fq2.pow_q_eq_conjugate]
    constructor
    · rw [← pow_mul, show 2 * q = 2 + 6 * ((q - 1) / 3) by decide +kernel, pow_add, pow_mul,
        Fq12.w_pow_six, ← map_pow, ← frobeniusX_eq, map_mul]
      ring
    · rw [← pow_mul, show 3 * q = 3 + 6 * ((q - 1) / 2) by decide +kernel, pow_add, pow_mul,
        Fq12.w_pow_six, ← map_pow, ← frobeniusY_eq, map_mul]
      ring

end Represented

end Zcash.Primitives.PHGR
