module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Equation

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Pools.Orchard.Statement (Point Scalar)
open Zcash.Primitives
open scoped BigOperators

/-- The concrete SpendAuth residual on the original R, VK and message bytes. -/
def Member.localResidual (m : Member) (d : RedPallas.DecodedInputs) : Point :=
  let c : Scalar := ⟨m.challenge, by unfold Member.challenge RedPallas.challenge; exact Nat.mod_lt _ (by decide)⟩
  Pallas.group.add
    (Pallas.group.add (Pallas.group.neg (Pallas.group.scale d.scalar Pallas.spendBase)) d.nonce)
    (Pallas.group.scale c d.key)

theorem Member.toSW_localResidual (m : Member) (d : RedPallas.DecodedInputs) :
    Pallas.toSW (m.localResidual d) = m.decodedResidual d := by
  unfold Member.localResidual Member.decodedResidual
  rw [Pallas.toSW_add, Pallas.toSW_add, Pallas.toSW_neg, Pallas.toSW_scale, Pallas.toSW_scale]

/-- One coefficient for each occurrence, in source order. A decode failure
    has no point and no result. There is no truncating or reordering zip. -/
def localFold : (xs : List Member) → (Fin xs.length → Coefficient) → Option Point
  | [], _ => some .identity
  | m :: ms, z => do
    let d ← m.decode
    let rest ← localFold ms (fun i => z i.succ)
    return Pallas.group.add (Pallas.group.scale (coefficientScalar (z 0)) (m.localResidual d)) rest

theorem localFold_eq_some_iff {xs : List Member} {z : Fin xs.length → Coefficient} {p : Point} :
    localFold xs z = some p ↔ ∃ d : Fin xs.length → RedPallas.DecodedInputs,
      (∀ i : Fin xs.length, xs[i.val].decode = some (d i)) ∧
      weightedSum (fun i => Pallas.fromSW (xs[i.val].decodedResidual (d i))) z = p := by
  induction xs generalizing p with
  | nil => simp [localFold, weightedSum]
  | cons m ms ih =>
    have step (d : Fin (m :: ms).length → RedPallas.DecodedInputs) :
        weightedSum (fun i => Pallas.fromSW ((m :: ms)[i.val].decodedResidual (d i))) z =
          Pallas.group.add (Pallas.group.scale (coefficientScalar (z 0)) (m.localResidual (d 0)))
            (weightedSum (fun i : Fin ms.length => Pallas.fromSW (ms[i.val].decodedResidual (d i.succ)))
              (fun i => z i.succ)) := by
      apply Pallas.toSW_injective
      simp only [toSW_weightedSum, Pallas.toSW_fromSW, Pallas.toSW_add,
        Pallas.toSW_scale, Member.toSW_localResidual, coefficientScalar]
      change (∑ i : Fin (ms.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      rfl
    constructor
    · intro read
      rw [localFold] at read
      cases h : m.decode with
      | none => simp [h] at read
      | some head =>
        cases t : localFold ms (fun i => z i.succ) with
        | none => simp [h, t] at read
        | some tail =>
          obtain ⟨ds, parsed, same⟩ := ih.mp t
          refine ⟨Fin.cases head ds, fun i => ?_, ?_⟩
          · cases i using Fin.cases with
            | zero => exact h
            | succ i => exact parsed i
          · rw [step]
            simpa [same, h, t] using read
    · rintro ⟨d, parsed, same⟩
      have tail := (ih (z := fun i => z i.succ)).mpr ⟨fun i => d i.succ, fun i => parsed i.succ, rfl⟩
      have head := parsed 0
      change m.decode = some (d 0) at head
      rw [localFold, head, tail]
      exact congrArg some ((step d).symm.trans same)

theorem localFold_eq_signedMSM {xs : List Member} {z : Fin xs.length → Coefficient} {p : Point} :
    localFold xs z = some p ↔ ∃ d : Fin xs.length → RedPallas.DecodedInputs,
      (∀ i : Fin xs.length, xs[i.val].decode = some (d i)) ∧ signedMSM xs d z = p := by
  simp only [localFold_eq_some_iff, weightedSum_eq_signedMSM]

/-- Empty raw sums return `true`, but the admitted worker domain is nonempty. -/
def localEquation (xs : List Member) (z : Fin xs.length → Coefficient) : Bool :=
  match localFold xs z with
  | some .identity => true
  | _ => false

theorem localEquation_iff {xs : List Member} {z : Fin xs.length → Coefficient} :
    localEquation xs z = true ↔ chunkEquation xs z := by
  rw [chunkEquation_iff_signedMSM, ← localFold_eq_signedMSM]
  unfold localEquation
  cases localFold xs z with
  | none => simp
  | some p => cases p <;> simp

theorem localEquation_rejects_malformed {xs : List Member} {z : Fin xs.length → Coefficient}
    {i : Fin xs.length} (malformed : xs[i.val].decode = none) : localEquation xs z = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  exact chunkEquation_rejects_malformed (i := i) (by simp [Member.residual, malformed])
    (localEquation_iff.mp valid)

theorem localEquation_all_valid {xs : List Member} {z : Fin xs.length → Coefficient}
    (valid : ∀ i : Fin xs.length, xs[i.val].individual = true) : localEquation xs z = true :=
  localEquation_iff.mpr (chunkEquation_all_valid valid)

theorem localEquation_singleton_iff {m : Member} {z : Fin ([m] : List Member).length → Coefficient}
    (nonzero : (z 0).val ≠ 0) : localEquation [m] z = true ↔ m.individual = true :=
  localEquation_iff.trans (chunkEquation_singleton_iff nonzero)

@[simp] theorem localEquation_empty (z : Fin ([] : List Member).length → Coefficient) :
    localEquation [] z = true := rfl

end Zcash.Experimental.NU8.Parallel.SpendBatch
