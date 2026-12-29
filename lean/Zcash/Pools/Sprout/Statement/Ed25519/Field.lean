module

public import Zcash.Pools.Sprout.Statement.Ed25519.FieldPrime
public import Mathlib.Algebra.Field.ZMod
import Zcash.Primitives.EthLib.Cryptography.Proofs.PowMod
import Mathlib.Tactic.Push

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

instance : Fact p.Prime := ⟨p_prime⟩
instance : NeZero p := ⟨by decide⟩

abbrev F := ZMod p

/-- The canonical field residue represented by a statement coordinate. -/
def fp (x : Fin p) : F := x.val

/-- Recover the canonical coordinate (in `[0,p)`) of a field element. -/
def fpFin (x : F) : Fin p := ⟨x.val, x.val_lt⟩

@[simp] theorem fp_fpFin (x : F) : fp (fpFin x) = x := ZMod.natCast_zmod_val x
@[simp] theorem fpFin_fp (x : Fin p) : fpFin (fp x) = x :=
  Fin.ext (ZMod.val_natCast_of_lt x.isLt)

theorem fp_injective : Function.Injective fp :=
  (show Function.LeftInverse fpFin fp from fpFin_fp).injective

/-- The Edwards coefficient in the actual prime field. -/
def df : F := (d : F)

theorem df_fraction : df = (-121665 : F) / 121666 := by
  apply (eq_div_iff (by decide : (121666 : F) ≠ 0)).2
  decide

/-- The customary even square root of `-1` in the Ed25519 base field. -/
def sqrtM1 : F := 19681161376707505956807079304988542015446066515923890162744021073123829784752

theorem sqrtM1_sq : sqrtM1 ^ 2 = -1 := by decide

set_option maxRecDepth 8192 in
/-- The nonzero coefficient fails the kernel-checked Euler criterion for a square. -/
theorem nonsquare_d : ¬ IsSquare df := by
  intro ⟨x, hx⟩
  let a := d.toNat
  have hb : (a : F) ≠ 0 := by decide
  apply EthLib.Cryptography.PowMod.pow_ne_natCast (p := p) 2 a (by decide) hb (by decide) x
  change (a : F) = x * x at hx
  simpa only [pow_two] using hx.symm

theorem decodeDenominator (v : F) : 1 + df * v ^ 2 ≠ 0 := by
  intro h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  apply nonsquare_d
  refine ⟨sqrtM1 / v, ?_⟩
  rw [← pow_two, div_pow, sqrtM1_sq, eq_div_iff (pow_ne_zero _ hv)]
  exact eq_neg_of_add_eq_zero_right h

theorem congruent_iff (a b : Int) : congruent a b ↔ (a : F) = (b : F) :=
  (ZMod.intCast_eq_intCast_iff' a b p).symm

theorem Point.onCurve_iff (q : Point) : q.onCurve ↔
    fp q.y ^ 2 - fp q.x ^ 2 = 1 + df * fp q.x ^ 2 * fp q.y ^ 2 := by
  rw [Point.onCurve, congruent_iff]
  push_cast
  rfl

end Zcash.Pools.Sprout.Statement.Ed25519
