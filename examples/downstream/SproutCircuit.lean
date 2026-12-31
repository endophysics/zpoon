module

public import Zcash.Pools.Sprout.Circuit.WitnessConstruction

@[expose] public section

namespace Downstream.SproutCircuit

open Zcash.Pools.Sprout.Statement Zcash.Pools.Sprout.Circuit
open Zcash.Pools.Sapling.Circuit.R1CS Zcash.Validation.Historical.JoinSplitPlan

/-- Use a completely independent assignment. In particular it need not
come from the constructor or be one of the recorded fixture vectors. -/
theorem readWitness {m : Artifact.Validated} {a : Assignment} {p : PublicInputs}
    (shape : JoinSplit.check m = true) (check : m.check a = true) (ports : a.publicInputs = primary p) :
    JoinSplit.projectInputs JoinSplit.layout a.get = p ∧ Holds p (JoinSplit.project a) ∧
      (JoinSplit.project a).hiddenDelta = publicDelta p := by
  obtain ⟨original,h⟩ := JoinSplit.readback shape ((m.check_eq_true a).mp check) ports
  exact ⟨original, h, h.balance.hiddenDelta⟩

/-- Waiving both paths makes membership insensitive to the anchor. It does
not let the same assignment be read back at a different anchor. -/
theorem waivedAnchor {m : Artifact.Validated} {a : Assignment} {p q : PublicInputs}
    (shape : JoinSplit.check m = true) (check : m.check a = true) (ports : a.publicInputs = primary p)
    (waived : ∀ i, ((JoinSplit.project a).old i).enforcePath = false) (different : p.anchor ≠ q.anchor) :
    (∀ i, ((JoinSplit.project a).old i).note.value = 0) ∧
    (JoinSplit.projectInputs JoinSplit.layout a.get).anchor ≠ q.anchor := by
  obtain ⟨original,h,_⟩ := readWitness shape check ports
  refine ⟨?_, by rw [original]; exact different⟩
  intro i
  by_contra nz
  exact Bool.false_ne_true ((waived i).symm.trans (h.enforcement i nz))

/-- Same statement, same witness and all constraints. No imported setup
certificate, private trace input, provider or success precondition. -/
theorem writeWitness {m : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (shape : JoinSplit.check m = true) (valid : Holds p w) :
    m.check (JoinSplit.produce p w) = true ∧ (JoinSplit.produce p w).publicInputs = primary p ∧
      JoinSplit.project (JoinSplit.produce p w) = w := by
  rw [m.check_eq_true]
  exact JoinSplit.complete shape valid

/-- Enforcing the wrong membership, or waiving membership for a nonzero
slot, cannot be repaired by choosing different scratch wires. -/
theorem rejectBadPath {m : Artifact.Validated} {p : PublicInputs} {w : Witness} (i : Slot)
    (shape : JoinSplit.check m = true) (notMember : (w.old i).path.root (w.old i).note.commitment ≠ p.anchor)
    (required : (w.old i).note.value ≠ 0 ∨ (w.old i).enforcePath = true) :
    ¬ ∃ a : Assignment, Satisfied m.system a ∧ a.publicInputs = primary p ∧ JoinSplit.project a = w := by
  intro existsAssignment
  have h := (JoinSplit.represents_iff shape p w).mpr existsAssignment
  exact notMember (h.membership i (required.elim (h.enforcement i) id))

/-- Equality of two large sums is insufficient even when both fit in Fr. -/
theorem rejectOverflow {m : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (shape : JoinSplit.check m = true) (large : 2 ^ 64 ≤ p.vpubOld.toNat + w.oldValue) :
    ¬ ∃ a : Assignment, Satisfied m.system a ∧ a.publicInputs = primary p ∧ JoinSplit.project a = w := by
  intro existsAssignment
  exact Nat.not_lt_of_ge large ((JoinSplit.represents_iff shape p w).mpr existsAssignment).balance.inValueType

#print axioms JoinSplit.represents_iff
#print axioms waivedAnchor

end Downstream.SproutCircuit
