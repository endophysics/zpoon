module

public import Zcash.Pools.Sapling.Circuit.GadgetNoteRows
public import Zcash.Pools.Sapling.Circuit.Spend

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows

def spendRandomizerRegion : FixedRegion 252 := ⟨spendLayout.randomizer, 20, 272, 273, spendBaseAffine⟩

def spendProofKeyRegion : FixedRegion 252 := ⟨spendLayout.provingKey, 1030, 1282, 1281, provingBaseAffine⟩

def spendRkAddition : AdditionRegion := ⟨spendLayout.authorizationKey, spendRandomizerRegion.out, 1022, 1023⟩

def spendRkMatches (s : System) : Bool :=
  matchesRegion s 0 (checkedBaseRows spendLayout.authorizationKey 2) &&
  spendRandomizerRegion.matches s && spendRkAddition.matches s &&
  matchesRegion s 1028 [inputize (.primary 1) spendRkAddition.out.x, inputize (.primary 2) spendRkAddition.out.y]

set_option maxRecDepth 10000 in
theorem spend_rk_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendRkMatches s = true) :
    let w := spendWitness a.get
    w.authorizationKey.WellFormed ∧ group.nonSmall w.authorizationKey = true ∧
    (XY.mk (.primary 1) (.primary 2)).read a.get = group.add w.authorizationKey
      (group.scale (Int.ofNat w.randomizer.val) group.spendBase) := by
  simp only [spendRkMatches, Bool.and_eq_true] at hm
  dsimp only
  have h1 := assignment_one hs
  obtain ⟨ak, hak, nonSmall⟩ := checkedBase_reads h1 (holds_region hs hm.1.1.1)
  have ar := spendRandomizerRegion.reads (by decide) hs hm.1.1.2
  have rk := spendRkAddition.reads hs hm.1.2 hak ar
  have pub := holds_region hs hm.2
  simp only [holds_cons, holds_nil, and_true] at pub
  have h : Reads a.get ⟨.primary 1, .primary 2⟩ _ :=
    ⟨((inputize_holds _ h1 ..).mp pub.1).trans rk.1,
      ((inputize_holds _ h1 ..).mp pub.2).trans rk.2⟩
  have eq : (spendWitness a.get).authorizationKey = (ofAffine ak).val := hak.point
  refine ⟨eq ▸ (ofAffine ak).property, eq ▸ nonSmall, ?_⟩
  rw [h.point, eq, ← spendBase_read]
  change _ = Coordinates.add (ofAffine ak).val (group.scale _ (ofAffine spendBaseAffine).val)
  rw [← nsmul_represented, add_refines, toAffine_ofAffine, toAffine_ofAffine]
  rfl

theorem spend_nk_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendProofKeyRegion.matches s = true) :
    spendProofKeyRegion.out.read a.get = Concrete.nullifierKeyPoint (spendWitness a.get).provingKey := by
  rw [(spendProofKeyRegion.reads (by decide) hs hm).point, nsmul_represented]
  exact congrArg (group.scale _) provingBase_read

def spendPositionBits : Vector Var 32 := spendLayout.merkle.map (·.position)

def spendPositionOut : XY := fixedOut 76806 (groupBits spendPositionBits.toList)

def spendRhoAddition : AdditionRegion := ⟨spendLayout.oldCommitment, spendPositionOut, 76987, 76898⟩

def spendPositionMatches (s : System) : Bool :=
  matchesRegion s 76895 (fixedRows positionBaseAffine 76806 (groupBits spendPositionBits.toList)) &&
  spendRhoAddition.matches s

/-- The selected position-mixing soundness using the same ordered position
    wires already consumed in the Merkle conditional reversals. -/
theorem spend_rho_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendPositionMatches s = true)
    (hb : ∀ b ∈ spendPositionBits.toList, bit (readBit (a.get b)) = a.get b)
    {cm : Affine} (hcm : Reads a.get spendLayout.oldCommitment cm) :
    let w := spendWitness a.get
    spendRhoAddition.out.read a.get = Concrete.mix w.oldCommitment w.path.position := by
  dsimp only
  simp only [spendPositionMatches, Bool.and_eq_true] at hm
  have ne : spendPositionBits.toList ≠ [] := by
    have hl : spendPositionBits.toList.length = 32 := by simp
    intro eq
    rw [eq] at hl
    contradiction
  have hp := fixed_bits_reads a.get (assignment_one hs) _ ne hb (holds_region hs hm.1)
  rw [← readWord_toNat] at hp
  have hr := (spendRhoAddition.reads hs hm.2 hcm hp).point
  have hOld : (spendWitness a.get).oldCommitment = (ofAffine cm).val := hcm.point
  rw [hr, hOld]
  unfold Concrete.mix Zcash.Primitives.Pedersen.Protocol.mix
  change (ofAffine (cm + (readWord a.get spendPositionBits).toNat • positionBaseAffine)).val =
    Coordinates.add (ofAffine cm).val (group.scale (Int.ofNat (readWord a.get spendPositionBits).toNat)
      Concrete.primitives.positionBase)
  rw [← positionBase_read]
  change _ = Coordinates.add (ofAffine cm).val (group.scale _ (ofAffine positionBaseAffine).val)
  rw [← nsmul_represented, add_refines, toAffine_ofAffine, toAffine_ofAffine]

end Zcash.Pools.Sapling.Circuit
