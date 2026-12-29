module

public import Zcash.Pools.Sapling.Circuit.PathRows
public import Zcash.Pools.Sapling.Circuit.SystemSpendHash

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS

/-- A structural check of the public matrix, not a condition on an
    auxiliary assignment or a proof-system security assumption. -/
def checkSpend (m : Artifact.Validated .spend) : Bool :=
  checkCommon m && spendPortMatches m.system && System.spendPrfMatches m.system

theorem spend_hashes {m : Artifact.Validated .spend} {a : Assignment}
    (checked : checkSpend m = true) (sat : Satisfied m.system a) : SpendHashRead a := by
  simp only [checkSpend, Bool.and_eq_true] at checked
  obtain ⟨⟨common, _⟩, prf⟩ := checked
  have digests := System.capture_spend_prf m a sat prf
  refine ⟨?_, checked_levels sat common, checked_anchor sat common, digests.ivkBoolean,
    checked_position sat common, digests.ivkRead, digests.nfRead⟩
  simp only [checkCommon, Bool.and_eq_true] at common
  exact HashRegions.note_reads_checked m a sat common.1.2 common.1.1.2 common.2

/-- The matching source row can retain its original represented points. -/
theorem spend_of_checked {m : Artifact.Validated .spend} {a : Assignment} {i : SpendInputs}
    (checked : checkSpend m = true) (sat : Satisfied m.system a)
    (domain : i.Domain) (primary : a.publicInputs = SaplingCircuitKind.spend.primary i) :
    SpendMeaning group Concrete.primitives i (spendWitness a.get) :=
  spend_meaning_of_matched_ports sat (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    domain primary (spend_hashes checked sat)

/-- The raw theorem also derives the public domain and the bounds of both
    exposed limbs. No typed source, wallet precondition or hash oracle. -/
theorem spend_sound {m : Artifact.Validated .spend} {a : Assignment}
    (checked : checkSpend m = true) (sat : Satisfied m.system a) :
    a.publicInputs = SaplingCircuitKind.spend.primary (projectedSpend a.get) ∧
    SpendMeaning group Concrete.primitives (projectedSpend a.get) (spendWitness a.get) := by
  have hm := checked
  simp only [checkSpend, System.spendPrfMatches, Bool.and_eq_true] at hm
  obtain ⟨⟨_, regions⟩, ⟨⟨⟨⟨⟨ports, _⟩, ivk⟩, nf⟩, pack⟩, _⟩⟩ := hm
  have bits := (System.capture_prf_rows m a sat ports ivk nf).2.1
  obtain ⟨lo, hi⟩ := System.capture_nullifier_limbs m a sat pack bits
  have bound := (Blake.Spend.nfBlock.digestBits a.get).isLt
  obtain ⟨domain, primary⟩ := spend_projection (m := m) sat regions
    (by rw [lo]; exact Nat.mod_lt _ (by decide)) (by rw [hi]; omega)
  exact ⟨primary, spend_of_checked checked sat domain primary⟩

end Zcash.Pools.Sapling.Circuit
