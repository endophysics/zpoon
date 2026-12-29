module

public import Zcash.Pools.Sapling.Circuit.WitnessFillProof
public import Zcash.Pools.Sapling.Circuit.SystemPorts
public import Zcash.Pools.Sapling.Circuit.Output

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessFill

open R1CS Statement Statement.Jubjub
open GadgetRows (Holds)

/-- Copying exact decoded bytes into a field word may represent a residue
    noncanonically. Only the abstract field cast appears in the pack row. -/
theorem unpack_words (σ : Var → Fr) (h1 : σ (.primary 0) = 1) (wires : List Var)
    (coord : Var) (bits : List Bool) (words : wires.map σ = bits.map bit)
    (value : σ coord = (bitsNat bits : Fr)) :
    Holds σ (wires.map GadgetRows.boolean ++ [GadgetRows.unpack coord wires]) := by
  have hbit (v : Var) (hv : v ∈ wires) : bit (readBit (σ v)) = σ v := by
    have h : σ v ∈ wires.map σ := List.mem_map.mpr ⟨v, hv, rfl⟩
    rw [words] at h
    obtain ⟨b, _, e⟩ := List.mem_map.mp h
    rw [← e, readBit_bit]
  have unpack := (GadgetRows.unpack_holds σ coord wires (fun v hv => boolean_row.mpr (hbit v hv))).mpr
  have hread : wires.map (readBit ∘ σ) = bits := by
    rw [← List.map_map, words, List.map_map]
    simp [Function.comp_def]
  intro row hrow
  rcases List.mem_append.mp hrow with hrow | hrow
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
    exact (GadgetRows.boolean_holds σ h1 v).mpr (hbit v hv)
  · obtain rfl : row = _ := List.mem_singleton.mp hrow
    exact unpack (hread.symm ▸ value)

/-- Construct the conditional reversal and both unpack rows from the exact
    directed 255-bit words; even when `current.val ≥ jubjubQ` neither word is
    replaced by the canonical representative of the field wire. -/
theorem path_prefix_complete (σ : Var → Fr) (h1 : σ (.primary 0) = 1) (layout : System.PathWires)
    (right : Bool) (current sibling : MerkleBits)
    (pos : σ layout.position = bit right)
    (ct : σ layout.current = (current.val : Fr))
    (sb : σ layout.sibling = (sibling.val : Fr))
    (left : σ layout.outputs.x = (if right then (sibling.val : Fr) else (current.val : Fr)))
    (right' : σ layout.outputs.y = (if right then (current.val : Fr) else (sibling.val : Fr)))
    (leftBits : layout.leftBits.map σ = (binaryDigits (if right then sibling.val else current.val) 255).map bit)
    (rightBits : layout.rightBits.map σ = (binaryDigits (if right then current.val else sibling.val) 255).map bit) :
    Holds σ layout.rows := by
  let lw := if right then sibling else current
  let rw' := if right then current else sibling
  have lp : Holds σ (layout.leftBits.map GadgetRows.boolean ++ [GadgetRows.unpack layout.outputs.x layout.leftBits]) := by
    apply unpack_words σ h1 _ _ (binaryDigits lw.val 255)
    · cases right <;> simpa [lw] using leftBits
    · rw [binaryDigits_value, Nat.mod_eq_of_lt lw.isLt]
      cases right <;> simpa [lw] using left
  have rp : Holds σ (layout.rightBits.map GadgetRows.boolean ++ [GadgetRows.unpack layout.outputs.y layout.rightBits]) := by
    apply unpack_words σ h1 _ _ (binaryDigits rw'.val 255)
    · cases right <;> simpa [rw'] using rightBits
    · rw [binaryDigits_value, Nat.mod_eq_of_lt rw'.isLt]
      cases right <;> simpa [rw'] using right'
  have hp : (GadgetRows.boolean layout.position).Holds σ := by
    rw [GadgetRows.boolean_holds σ h1, pos, readBit_bit]
  have rev : Holds σ (GadgetRows.reverse layout.current layout.sibling layout.outputs layout.position) := by
    have hr := (reverse_rows right (a := σ layout.current) (b := σ layout.sibling)
      (c := σ layout.outputs.x) (d := σ layout.outputs.y)).mpr ⟨by rw [left, ct, sb], by rw [right', ct, sb]⟩
    simp [GadgetRows.reverse, Constraint.Holds, pos, sub_eq_add_neg] at hr ⊢
    exact hr
  intro row hrow
  simp only [System.PathWires.rows, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hrow
  rcases hrow with (rfl | ((((rr | lb) | lu) | rb) | ru))
  · exact hp
  · exact rev _ rr
  · exact lp _ (List.mem_append_left _ lb)
  · exact lp _ (List.mem_append_right _ (List.mem_singleton.mpr lu))
  · exact rp _ (List.mem_append_left _ rb)
  · exact rp _ (List.mem_append_right _ (List.mem_singleton.mpr ru))

/-- The selected positive-value requirement or zero-value waiver is
    sufficient at the root row once the actual public, root and value
    ports are wired to their semantic values. -/
theorem root_row_complete (σ : Var → Fr) (v : UInt64) (root anchor : BaseField)
    (hr : σ (.aux 76803) = toField root) (ha : σ (.aux 76805) = toField anchor)
    (hv : (System.valueWires .spend).toList.map σ = (binaryDigits v.toNat 64).map bit)
    (guard : v = 0 ∨ root = anchor) : Holds σ System.rootFragment.rows := by
  have hb : bitsField ((System.valueWires .spend).toList.map σ) = (v.toNat : Fr) := by
    have bound : v.toNat < 2 ^ 64 := v.toBitVec.isLt
    rw [hv, bitsField_bits, binaryDigits_value, Nat.mod_eq_of_lt bound]
  have h := (root_row v (toField root) (toField anchor)).mpr (guard.imp id (congrArg toField))
  simp only [System.rootFragment, GadgetRows.holds_single, GadgetRows.root, Constraint.Holds,
    LC.eval_cons, GadgetRows.eval_nil, one_mul, neg_mul, add_zero, GadgetRows.eval_packLC,
    hb, hr, ha, ← sub_eq_add_neg]
  exact h

end Zcash.Pools.Sapling.Circuit.WitnessFill
