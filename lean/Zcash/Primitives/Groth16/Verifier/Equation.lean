module

public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.PairingAte
public import Zcash.Primitives.Groth16.Types
public import Zcash.Primitives.Groth16.Verifier.AccumulatorProofs

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls
open Zcash.Pools

/-- The reduced ate value on mathematical curve points. The sixth Frobenius
    power accounts for the negative BLS parameter. This definition uses the
    divisor-function model, not the executable Jacobian Miller loop. -/
noncomputable def referencePairing (p : G1.curve.toAffine.Point)
    (q : G2.curve.toAffine.Point) : Fp12 := by
  classical
  exact if p = 0 ∨ q = 0 then 1
    else Ate.ateValue (Ate.g1Hom p) (TwistFrobenius.g2Hom q) ^ (Fp.modulus ^ 6)

/-- Conventional Groth16 equality over the ordered explicit input vector.
    For admitted points the two sides are in the pairing target subgroup. -/
def Groth16Equation (vk : VerifyingKey) (inputs : List Sapling.Fr) (proof : Proof) : Prop :=
  vk.ic.length = inputs.length + 1 ∧
  referencePairing (G1.toPoint proof.a) (G2.toPoint proof.b) =
    referencePairing (G1.toPoint vk.alpha) (G2.toPoint vk.beta) *
    referencePairing (icCombination vk.ic inputs) (G2.toPoint vk.gamma) *
    referencePairing (G1.toPoint proof.c) (G2.toPoint vk.delta)

private theorem ic_terms_order (inputs : List Sapling.Fr) (ic : List G1)
    (points : ∀ p ∈ ic, Fr.modulus • G1.toPoint p = 0) :
    Fr.modulus • (List.zipWith (fun x p => (x.val : Nat) • G1.toPoint p) inputs ic).sum = 0 := by
  induction inputs generalizing ic with
  | nil => simp
  | cons x xs ih =>
    cases ic with
    | nil => simp
    | cons p ps =>
      have hp := points p List.mem_cons_self
      have ht := ih ps (fun q h => points q (List.mem_cons_of_mem _ h))
      simp only [List.zipWith_cons_cons, List.sum_cons, nsmul_add]
      rw [smul_comm Fr.modulus x.val, hp, nsmul_zero, ht, add_zero]

/-- Admission of all IC points entails subgroup membership of the accumulator,
    including when the linear combination is the identity. -/
theorem accumulate_subgroup {ic : List G1} {inputs : List Sapling.Fr} {result : G1}
    (points : ∀ p ∈ ic, G1.Valid p ∧ G1.inSubgroup p = true)
    (computed : accumulate ic inputs = some result) : G1.inSubgroup result = true := by
  obtain ⟨valid, represents⟩ := accumulate_point (fun p h => (points p h).1) computed
  apply (G1.inSubgroup_iff_modulus_smul_eq_zero valid).mpr
  rw [represents, icCombination]
  exact ic_terms_order (1 :: inputs) ic fun p h =>
    (G1.inSubgroup_iff_modulus_smul_eq_zero (points p h).1).mp (points p h).2

/-- The selected individual SDK verifier uses three signed terms and
    compares their reduced product with a separately prepared alpha/beta term.
    This is not a predicate about the SDK's randomized batch result. -/
def SdkIndividualEquation (vk : VerifyingKey) (inputs : List Sapling.Fr) (proof : Proof) : Prop :=
  vk.ic.length = inputs.length + 1 ∧
  referencePairing (G1.toPoint proof.a) (G2.toPoint proof.b) *
    (referencePairing (icCombination vk.ic inputs) (-G2.toPoint vk.gamma) *
      referencePairing (G1.toPoint proof.c) (-G2.toPoint vk.delta)) =
    referencePairing (G1.toPoint vk.alpha) (G2.toPoint vk.beta)

/-- Concrete finalized pairing realizes the reference on valid arguments,
    including either valid identity argument. -/
theorem pairing_eq_reference {p : G1} {q : G2} (hp : G1.Valid p) (hq : G2.Valid q)
    (hqSub : G2.inSubgroup q = true) :
    pairing p q = referencePairing (G1.toPoint p) (G2.toPoint q) := by
  classical
  have ident : (p.isInfinity || q.isInfinity) = true ↔ G1.toPoint p = 0 ∨ G2.toPoint q = 0 := by
    rw [Bool.or_eq_true, G1.isInfinity_eq_true_iff_toPoint_eq_zero hp,
      G2.isInfinity_eq_true_iff_toPoint_eq_zero hq]
  by_cases inf : (p.isInfinity || q.isInfinity) = true
  · rw [pairing_eq_one_of_pairFactor (pairFactor_eq_none inf), Fp12.one_eq_one,
      referencePairing, ite_eq_left (ident.mp inf)]
  · have finite : p.isInfinity = false := Bool.eq_false_iff.mpr fun h => inf (by simp [h])
    rw [Ate.pairing_eq_ateValue hp finite hq hqSub, referencePairing, ite_eq_right (mt ident.mpr inf)]

theorem pairing_neg_eq_reference {p : G1} {q : G2} (hp : G1.Valid p) (hq : G2.Valid q)
    (hqSub : G2.inSubgroup q = true) :
    pairing p (G1.neg q) = referencePairing (G1.toPoint p) (-G2.toPoint q) := by
  rw [pairing_eq_reference hp (G2.valid_neg hq) (G2.inSubgroup_neg hq hqSub), G2.toPoint_neg hq]

end Zcash.Primitives.Groth16
