import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-! Mathlib's new `PMF.uniformOfFintype` alias takes a Finset and returns
`Measure`, not `PMF`. Keep the old finite probability *mass function* with
the exact point mass used by the pinned development. -/
namespace PMF
open scoped ENNReal

noncomputable def ironwoodUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ofFinset (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) Finset.univ (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _))
    (by intro a ha; exact False.elim (ha (Finset.mem_univ _)))

@[simp] theorem ironwoodUniform_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ironwoodUniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

end PMF
