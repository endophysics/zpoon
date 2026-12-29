module

public import Zcash.Pools.Sapling.Circuit.SpendRows
public import Zcash.Pools.Sapling.Circuit.SpendKeyRows
public import Zcash.Pools.Sapling.Circuit.SpendPathRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows
open Zcash.Primitives.Pedersen (pointSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits segmentMeaning)

def spendPortMatches (s : System) : Bool :=
  spendAddressMatches s && spendValueRegion.matches s && spendNoteRegion.matches s &&
  spendRkMatches s && spendProofKeyRegion.matches s && spendPositionMatches s

/-- The outstanding Spend readbacks from the structured bit, hash, and
    path portions. Points named here are exact intermediate wires: these
    fields do not assume authority, address, value, note, or membership
    predicates on an independent semantic witness. -/
structure SpendHashRead (a : Assignment) : Prop where
  content : let w := spendWitness a.get
    Reads a.get spendNoteRegion.content
      (pointSpec (noteBits w.diversifiedBase.representation w.transmissionKey.representation w.value) segmentMeaning)
  path : ∀ i : Fin 32, LayerRead a.get (31 - i.val) spendLayout.merkle[i.val]
    (spendPathNode a.get i.val) (spendPathNode a.get (i.val+1))
  anchor : (toField (spendPathNode a.get 32) - a.get (.primary 5)) *
    ((spendWitness a.get).value.toNat : Fr) = 0
  ivkBoolean : ∀ b ∈ spendIvkBits.toList, bit (readBit (a.get b)) = a.get b
  posBoolean : ∀ b ∈ spendPositionBits.toList, bit (readBit (a.get b)) = a.get b
  ivkRead : spendIvkValue a.get = Concrete.primitives.crhIvk
    (spendLayout.authorizationKey.read a.get).representation
    (spendProofKeyRegion.out.read a.get).representation
  nfRead : BitVec.ofNat 256 ((a.get (.primary 6)).val + 2^254 * (a.get (.primary 7)).val) =
    Concrete.primitives.prfNf (spendProofKeyRegion.out.read a.get).representation
      (spendRhoAddition.out.read a.get).representation

theorem spend_meaning_of_matched_ports {s : System} {a : Assignment} {i : SpendInputs}
    (hs : Satisfied s a) (hm : spendPortMatches s = true)
    (hi : i.Domain) (hp : a.publicInputs = SaplingCircuitKind.spend.primary i)
    (hh : SpendHashRead a) : SpendMeaning group Concrete.primitives i (spendWitness a.get) := by
  simp only [spendPortMatches, Bool.and_eq_true] at hm
  obtain ⟨rk, cv, anchor, nf⟩ := spend_public_readback hi hp
  obtain ⟨ak, nonSmallAk, gd, nonSmallGd, address⟩ := spend_address_of_rows hs hm.1.1.1.1.1 hh.ivkBoolean
  have cm := spend_cm_of_rows hs hm.1.1.1.2 hh.content
  have nk := spend_nk_of_rows hs hm.1.2
  have eqRk := (spend_rk_of_rows hs hm.1.1.2).2.2
  let w := spendWitness a.get
  have wcm : w.oldCommitment.WellFormed := cm ▸
    (Concrete.domainLaws.noteCommitSubgroup w.noteRandomness w.diversifiedBase.representation
      w.transmissionKey.representation w.value).1
  let p := toAffine ⟨(spendWitness a.get).oldCommitment, wcm⟩
  have rp : Reads a.get spendLayout.oldCommitment p :=
    ⟨(XY.read_x ..).symm, (XY.read_y ..).symm⟩
  have rho := spend_rho_of_rows hs hm.2 hh.posBoolean rp
  have hc : toField i.anchor = a.get (.primary 5) := by rw [← anchor, toField_ofField]
  have wp := spend_path_of_levels a.get hh.path
  refine ⟨hi, ⟨gd, ?_, wcm, ak⟩, ⟨cm, ?_, cv.symm.trans (spend_value_of_rows hs hm.1.1.1.1.2),
    nonSmallGd, nonSmallAk, ?_, rk.symm.trans eqRk, ?_⟩⟩
  · rw [address]
    exact laws.scaleClosed _ _ gd
  · rcases (root_row _ _ _).mp hh.anchor with hz | he
    · exact .inl hz
    · have hroot := toField_injective (he.trans hc.symm)
      exact .inr (hroot ▸ wp)
  · rw [← nf, hh.nfRead, nk, rho]
    rfl
  · rw [address, hh.ivkRead, nk]
    rfl

end Zcash.Pools.Sapling.Circuit
