module

public import Zcash.Pools.Sapling.Circuit.HashRegions
public import Zcash.Pools.Sapling.Circuit.OutputCorrespondence
public import Zcash.Pools.Sapling.Circuit.SpendCorrespondence

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows

/-- The gate depends only on the decoded system. Require the exact full
    dimensions and generator/prover density suffix as well as the semantic
    rows. It is not a test of any particular witness or a key identifier. -/
def checkCommon {k : SaplingCircuitKind} (m : Artifact.Validated k) : Bool :=
  let (body, aux) := match k with
    | .output => (7827, 7821)
    | .spend => (98777, 98638)
  decide (m.system.auxCount = aux ∧ m.system.rows.length = body + k.arity + 1) &&
    System.sameRows (m.system.rows.drop body) (System.densityRows (k.arity + 1)) &&
    System.checkCapturePorts m && HashRegions.checkCapture m && HashRegions.checkNoteRepresentations m

theorem checked_levels {m : Artifact.Validated .spend} {a : Assignment}
    (sat : Satisfied m.system a) (checked : checkCommon m = true) (j : Fin 32) :
    LayerRead a.get (31 - j.val) spendLayout.merkle[j.val]
      (spendPathNode a.get j.val) (spendPathNode a.get (j.val+1)) := by
  simp only [checkCommon, Bool.and_eq_true] at checked
  have ports := checked.1.1.2
  constructor
  · apply toField_injective
    rw [spendPathNode, toField_ofField]
    change ((↑((spendLayout.merkle[j].readCurrent a.get).val % jubjubQ)) : Fr) = _
    rw [ZMod.natCast_mod, (System.capture_path_congruences m a sat ports j).1]
    simp only [System.pathWires]
    congr 2; omega
  · have link : (HashRegions.merkleSite j).out.x = .aux (32611 + 1381 * (j.val+1)) := by
      change Var.aux (33992 + 1381 * j.val) = _
      congr 1; omega
    rw [spendPathNode, ← link]
    exact HashRegions.merkle_u m a sat checked.1.2 ports j

theorem checked_position {m : Artifact.Validated .spend} {a : Assignment}
    (sat : Satisfied m.system a) (checked : checkCommon m = true) :
    ∀ b ∈ spendPositionBits.toList, bit (readBit (a.get b)) = a.get b := by
  simp only [checkCommon, Bool.and_eq_true] at checked
  intro b mem
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem mem
  let index : Fin 32 := ⟨j, by simpa using hj⟩
  have he : b = (System.pathWires index).position := by
    simp only [spendPositionBits, Vector.getElem_toList, Vector.getElem_map] at hjb
    exact hjb.symm
  rw [he]
  exact (boolean_holds a.get (System.get_one sat) _).mp
    (System.capture_path_rows m a sat checked.1.1.2 index _ (List.mem_cons_self ..))

theorem checked_anchor {m : Artifact.Validated .spend} {a : Assignment}
    (sat : Satisfied m.system a) (checked : checkCommon m = true) :
    (toField (spendPathNode a.get 32) - a.get (.primary 5)) *
      ((spendWitness a.get).value.toNat : Fr) = 0 := by
  simp only [checkCommon, Bool.and_eq_true] at checked
  rw [spendPathNode, toField_ofField]
  exact (root_row _ _ _).mpr (System.capture_root_waiver m a sat checked.1.1.2)

/-- Recover the public inputs even when no typed source was given. -/
def projectedOutput (σ : Var → Fr) : OutputInputs :=
  ⟨(XY.mk (.primary 1) (.primary 2)).read σ, ofField (σ (.primary 5)),
    (XY.mk (.primary 3) (.primary 4)).read σ⟩

def projectedSpend (σ : Var → Fr) : SpendInputs :=
  ⟨ofField (σ (.primary 5)), (XY.mk (.primary 3) (.primary 4)).read σ,
    BitVec.ofNat 256 ((σ (.primary 6)).val + 2^254 * (σ (.primary 7)).val),
    (XY.mk (.primary 1) (.primary 2)).read σ⟩

private theorem primary_ext {k : SaplingCircuitKind} {m : Artifact.Validated k} {a : Assignment}
    (sat : Satisfied m.system a) (i : k.Inputs)
    (entries : ∀ j : Fin (k.arity+1), a.get (.primary j.val) = (k.primary i)[j.val]?.getD 0) :
    a.publicInputs = k.primary i := by
  have len : a.publicInputs.length = k.arity+1 := by
    simpa only [Assignment.publicInputs, Array.length_toList] using sat.2.1.1.trans m.primaryCount
  apply List.ext_getElem (len.trans (k.primary_length i).symm)
  intro j left right
  have h := entries ⟨j,len ▸ left⟩
  change (a.primary[j]?).getD 0 = _ at h
  rw [← Array.getElem?_toList] at h
  change (a.publicInputs[j]?).getD 0 = (k.primary i)[j]?.getD 0 at h
  rw [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right] at h
  exact h

private theorem cvDomain (v : UInt64) (r : ScalarBits) : (group.valueCommit v r).WellFormed :=
  laws.addClosed _ _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1)
    (laws.scaleClosed _ _ laws.randomnessBaseSubgroup.1)

def checkOutput (m : Artifact.Validated .output) : Bool :=
  checkCommon m && outputPortMatches m.system

theorem output_of_checked {m : Artifact.Validated .output} {a : Assignment} {i : OutputInputs}
    (checked : checkOutput m = true) (sat : Satisfied m.system a)
    (domain : i.Domain) (primary : a.publicInputs = SaplingCircuitKind.output.primary i) :
    OutputMeaning group Concrete.primitives i (outputWitness a.get) := by
  obtain ⟨common, matches'⟩ := Bool.and_eq_true_iff.mp checked
  simp only [checkCommon, Bool.and_eq_true] at common
  exact output_meaning_of_matched_ports sat matches' domain primary
    (HashRegions.note_reads_checked m a sat common.1.2 common.1.1.2 common.2)

/-- Arbitrary satisfying Output assignments, without any precondition on
    public inputs or any payment-address hypothesis for the recipient. -/
theorem output_sound {m : Artifact.Validated .output} {a : Assignment}
    (checked : checkOutput m = true) (sat : Satisfied m.system a) :
    a.publicInputs = SaplingCircuitKind.output.primary (projectedOutput a.get) ∧
    OutputMeaning group Concrete.primitives (projectedOutput a.get) (outputWitness a.get) := by
  have hm := (Bool.and_eq_true_iff.mp checked).2
  simp only [outputPortMatches, Bool.and_eq_true] at hm
  have domain : (projectedOutput a.get).Domain := by
    obtain ⟨gd, _, epk⟩ := output_ephemeral_of_rows sat hm.1.1
    unfold OutputInputs.Domain projectedOutput
    dsimp only
    rw [output_value_of_rows sat hm.1.2, epk]
    exact ⟨cvDomain .., laws.scaleClosed _ _ gd⟩
  have primary := primary_ext (m := m) sat (projectedOutput a.get) (by
    intro j
    change Fin 6 at j
    fin_cases j
    · exact System.get_one sat
    · exact (XY.read_x ⟨.primary 1, .primary 2⟩ a.get).symm
    · exact (XY.read_y ⟨.primary 1, .primary 2⟩ a.get).symm
    · exact (XY.read_x ⟨.primary 3, .primary 4⟩ a.get).symm
    · exact (XY.read_y ⟨.primary 3, .primary 4⟩ a.get).symm
    · exact (toField_ofField _).symm)
  exact ⟨primary, output_of_checked checked sat domain primary⟩

theorem spend_projection {m : Artifact.Validated .spend} {a : Assignment}
    (sat : Satisfied m.system a) (hm : spendPortMatches m.system = true)
    (low : (a.get (.primary 6)).val < 2^254) (high : (a.get (.primary 7)).val < 4) :
    (projectedSpend a.get).Domain ∧ a.publicInputs = SaplingCircuitKind.spend.primary (projectedSpend a.get) := by
  simp only [spendPortMatches, Bool.and_eq_true] at hm
  constructor
  · obtain ⟨ak, _, rk⟩ := spend_rk_of_rows sat hm.1.1.2
    unfold SpendInputs.Domain projectedSpend
    dsimp only
    rw [spend_value_of_rows sat hm.1.1.1.1.2, rk]
    exact ⟨cvDomain .., laws.addClosed _ _ ak (laws.scaleClosed _ _ laws.spendBaseSubgroup.1)⟩
  · have unpack : (projectedSpend a.get).nullifier.value =
        (a.get (.primary 6)).val + 2^254 * (a.get (.primary 7)).val := by
      change (BitVec.ofNat 256 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have base (x : Fr) : toField (baseOfNat x.val) = x := by
      change ((↑(x.val % jubjubQ)) : Fr) = x
      rw [ZMod.natCast_mod, ZMod.natCast_zmod_val]
    apply primary_ext (m := m) sat
    intro j
    change Fin 8 at j
    fin_cases j
    · exact System.get_one sat
    · exact (XY.read_x ⟨.primary 1, .primary 2⟩ a.get).symm
    · exact (XY.read_y ⟨.primary 1, .primary 2⟩ a.get).symm
    · exact (XY.read_x ⟨.primary 3, .primary 4⟩ a.get).symm
    · exact (XY.read_y ⟨.primary 3, .primary 4⟩ a.get).symm
    · exact (toField_ofField _).symm
    · change a.get (.primary 6) = toField (baseOfNat ((projectedSpend a.get).nullifier.value % 2^254))
      rw [unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low, base]
    · change a.get (.primary 7) = toField (baseOfNat ((projectedSpend a.get).nullifier.value / 2^254))
      rw [unpack, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt low, Nat.zero_add, base]

end Zcash.Pools.Sapling.Circuit
