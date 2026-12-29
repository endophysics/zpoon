module

public import Zcash.Pools.Sapling.Circuit.SpendRows
public import Zcash.Pools.Sapling.Circuit.GadgetRepresentation

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Controls

open Statement R1CS

/-- Toy deletion control. Removing the Boolean row leaves a value of two
    accepted by the remaining link; the original row rejects it. -/
theorem missing_range_countermodel :
    ∃ σ : Var → Fr, σ (.primary 0) = 1 ∧ σ (.aux 0) = 2 ∧
      (GadgetRows.inputize (.primary 1) (.aux 0)).Holds σ ∧
      ¬ (GadgetRows.boolean (.aux 0)).Holds σ := by
  let σ : Var → Fr := fun v => if v = .primary 0 then 1 else 2
  exact ⟨σ, by decide, by decide, by decide, by decide⟩

/-- A zero opening permits a genuinely different root; the largest
    representable opening does not. -/
theorem zero_waiver_control :
    (2 - 1 : Fr) * ((0 : UInt64).toNat : Fr) = 0 ∧
    (2 - 1 : Fr) * ((0xffffffffffffffff : UInt64).toNat : Fr) ≠ 0 := by
  refine ⟨(root_row ..).mpr (.inl rfl), ?_⟩
  intro h
  have bad := (root_row ..).mp h
  exact (by decide : ¬ ((0xffffffffffffffff : UInt64) = 0 ∨ (2 : Fr) = 1)) bad

/-- The non-strict Merkle bit decomposition accepts q as a representative
    of the zero field element; the canonical projection would erase it. -/
theorem noncanonical_control :
    ∃ b : MerkleBits, b.val ≠ 0 ∧ b.val ≥ jubjubQ ∧ baseOfNat b.val = 0 :=
  ⟨⟨jubjubQ, by decide⟩, by decide, by decide, Fin.ext (Nat.mod_self _)⟩

/-- The largest scalar representative is above the Jubjub subgroup order,
    but fits the precise bit width of the selected fixed/variable base
    circuits. -/
theorem high_scalar_control :
    ∃ s : ScalarBits, jubjubR < s.val ∧ bitsNat (binaryDigits s.val 252) = s.val ∧
      windowValue (fixedDigits s.val 84) = s.val := by
  let s : ScalarBits := ⟨2^252 - 1, by decide⟩
  exact ⟨s, by decide, by rw [binaryDigits_value, Nat.mod_eq_of_lt s.isLt],
    by rw [fixedDigits_value, Nat.mod_eq_of_lt (show s.val < 8^84 from s.isLt)]⟩

end Zcash.Pools.Sapling.Circuit.Controls
