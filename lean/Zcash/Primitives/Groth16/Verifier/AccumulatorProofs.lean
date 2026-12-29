module

public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1Group
public import Zcash.Primitives.Groth16.Verifier.Accumulator

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls (Fr G1)
open Zcash.Pools

theorem saplingScalarModulus : Sapling.Statement.jubjubQ = Fr.modulus := rfl

/-- The executable multiplication uses the canonical Fr representative, with
    no scalar conversion through the (different) Jubjub subgroup order. -/
theorem saplingScalarVal_lt (x : Sapling.Fr) : x.val < Fr.modulus := ZMod.val_lt x

private theorem accumulateFrom_exists (acc : G1) (inputs : List Sapling.Fr) (ic : List G1) :
    (∃ point, accumulateFrom acc inputs ic = some point) ↔ ic.length = inputs.length := by
  induction inputs generalizing acc ic with
  | nil => cases ic <;> simp [accumulateFrom]
  | cons x xs ih =>
    cases ic with
    | nil => simp [accumulateFrom]
    | cons p ps => simpa [accumulateFrom] using ih (G1.add acc (G1.mulNat p x.val)) ps

theorem accumulate_exists (ic : List G1) (inputs : List Sapling.Fr) :
    (∃ point, accumulate ic inputs = some point) ↔ ic.length = inputs.length + 1 := by
  cases ic with
  | nil => simp [accumulate]
  | cons p ps => simpa [accumulate] using accumulateFrom_exists p inputs ps

/-- Mathematical linear combination in the curve group, not in Jacobian
    coordinates. The equation requires exact arity separately. -/
noncomputable def icCombination (ic : List G1) (inputs : List Sapling.Fr) :
    G1.curve.toAffine.Point :=
  (List.zipWith (fun x p => (x.val : Nat) • G1.toPoint p) (1 :: inputs) ic).sum

private theorem accumulateFrom_point {acc result : G1} {inputs : List Sapling.Fr} {ic : List G1}
    (accValid : G1.Valid acc) (pointsValid : ∀ p ∈ ic, G1.Valid p)
    (computed : accumulateFrom acc inputs ic = some result) :
    G1.Valid result ∧ G1.toPoint result = G1.toPoint acc +
      (List.zipWith (fun x p => (x.val : Nat) • G1.toPoint p) inputs ic).sum := by
  induction inputs generalizing acc ic with
  | nil =>
    cases ic with
    | nil =>
      simp only [accumulateFrom, Option.some.injEq] at computed
      subst result
      simpa using accValid
    | cons p ps => simp [accumulateFrom] at computed
  | cons x xs ih =>
    cases ic with
    | nil => simp [accumulateFrom] at computed
    | cons p ps =>
      have hp := pointsValid p List.mem_cons_self
      have hm := G1.valid_mulNat hp x.val
      have ht : ∀ q ∈ ps, G1.Valid q := fun q h => pointsValid q (List.mem_cons_of_mem _ h)
      obtain ⟨valid, represented⟩ := ih (G1.valid_add accValid hm) ht computed
      refine ⟨valid, ?_⟩
      simpa only [List.zipWith_cons_cons, List.sum_cons, G1.toPoint_add accValid hm,
        G1.toPoint_mulNat hp, add_assoc] using represented

/-- The accumulator lies on the curve and represents the full ordered group
    sum (including the constant one) whenever the exact-arity recurrence succeeds. -/
theorem accumulate_point {ic : List G1} {inputs : List Sapling.Fr} {result : G1}
    (pointsValid : ∀ p ∈ ic, G1.Valid p) (computed : accumulate ic inputs = some result) :
    G1.Valid result ∧ G1.toPoint result = icCombination ic inputs := by
  cases ic with
  | nil => simp [accumulate] at computed
  | cons p ps =>
    obtain ⟨valid, represented⟩ := accumulateFrom_point (pointsValid p List.mem_cons_self)
      (fun q h => pointsValid q (List.mem_cons_of_mem _ h)) computed
    have one : (1 : Sapling.Fr).val = 1 := rfl
    exact ⟨valid, by simpa [icCombination, one] using represented⟩

end Zcash.Primitives.Groth16
