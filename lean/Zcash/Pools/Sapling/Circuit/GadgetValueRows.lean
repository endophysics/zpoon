module

public import Zcash.Pools.Sapling.Circuit.GadgetFixed
public import Zcash.Pools.Sapling.Circuit.OutputRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows

/-- The selected fixed-base regions have consecutive allocated source bits,
    followed by the contiguous lookup/addition block. -/
structure FixedRegion (width : Nat) where
  bits : Vector Var width
  bitRow : Nat
  mulRow : Nat
  mulAux : Nat
  base : Affine

def FixedRegion.out (loc : FixedRegion width) : XY := fixedOut loc.mulAux (groupBits loc.bits.toList)

def FixedRegion.matches (loc : FixedRegion width) (s : System) : Bool :=
  matchesRegion s loc.bitRow (loc.bits.toList.map boolean) &&
  matchesRegion s loc.mulRow (fixedRows loc.base loc.mulAux (groupBits loc.bits.toList))

theorem assignment_one {s : System} {a : Assignment} (hs : Satisfied s a) : a.get one = 1 := by
  change (a.primary[0]?.getD 0) = 1
  rw [hs.2.1.2.2]
  rfl

theorem FixedRegion.reads {width : Nat} (loc : FixedRegion width) (hw : 0 < width)
    {s : System} {a : Assignment} (hs : Satisfied s a) (hm : loc.matches s = true) :
    Reads a.get loc.out ((readWord a.get loc.bits).toNat • loc.base) := by
  simp only [FixedRegion.matches, Bool.and_eq_true] at hm
  have h1 := assignment_one hs
  have hb (b : Var) (h : b ∈ loc.bits.toList) : bit (readBit (a.get b)) = a.get b :=
    (boolean_holds a.get h1 b).mp (holds_region hs hm.1 _ (List.mem_map_of_mem h))
  rw [readWord_toNat]
  apply fixed_bits_reads a.get h1 loc.bits.toList ?_ hb (holds_region hs hm.2)
  intro empty
  have el := congrArg List.length empty
  simp only [Vector.length_toList, List.length_nil] at el
  omega

theorem nsmul_represented (n : Nat) (p : Affine) :
    (ofAffine (n • p)).val = group.scale (Int.ofNat n) (ofAffine p).val := by
  change _ = Coordinates.scale _ (ofAffine p).val
  rw [scale_refines _ (ofAffine p), toAffine_ofAffine,
    show (Int.ofNat n) • p = n • p from natCast_zsmul p n]

structure ValueRegion where
  value : FixedRegion 64
  randomness : FixedRegion 252
  addRow : Nat
  addAux : Nat
  primary : Nat

def ValueRegion.out (loc : ValueRegion) : XY := adjacentPair (loc.addAux + 4)

def ValueRegion.publicPoint (loc : ValueRegion) : XY := ⟨.primary loc.primary, .primary (loc.primary + 1)⟩

def ValueRegion.addRows (loc : ValueRegion) : List Constraint :=
  add loc.value.out loc.randomness.out loc.out (.aux loc.addAux) (.aux (loc.addAux+1))
    (.aux (loc.addAux+2)) (.aux (loc.addAux+3)) ++
  [inputize loc.publicPoint.x loc.out.x, inputize loc.publicPoint.y loc.out.y]

def ValueRegion.matches (loc : ValueRegion) (s : System) : Bool :=
  loc.value.matches s && loc.randomness.matches s && matchesRegion s loc.addRow loc.addRows

def valueAffine : Affine := toAffine ⟨group.valueBase, laws.valueBaseSubgroup.1⟩
def valueRandomnessAffine : Affine := toAffine ⟨group.randomnessBase, laws.randomnessBaseSubgroup.1⟩

theorem ValueRegion.reads (loc : ValueRegion) {s : System} {a : Assignment}
    (hv : loc.value.base = valueAffine) (hr : loc.randomness.base = valueRandomnessAffine)
    (hs : Satisfied s a) (hm : loc.matches s = true) :
    loc.publicPoint.read a.get = group.valueCommit (UInt64.ofBitVec (readWord a.get loc.value.bits))
      (readWord a.get loc.randomness.bits).toFin := by
  simp only [ValueRegion.matches, Bool.and_eq_true] at hm
  have h1 := assignment_one hs
  have val := loc.value.reads (by decide) hs hm.1.1
  have rcv := loc.randomness.reads (by decide) hs hm.1.2
  have rows := holds_region hs hm.2
  simp only [ValueRegion.addRows, holds_append, holds_cons, holds_nil, and_true] at rows
  have out := add_reads a.get h1 val rcv rows.1
  have hpub : Reads a.get loc.publicPoint _ :=
    ⟨((inputize_holds _ h1 ..).mp rows.2.1).trans out.1,
      ((inputize_holds _ h1 ..).mp rows.2.2).trans out.2⟩
  rw [hpub.point, hv, hr]
  unfold GroupOps.valueCommit
  change _ = Coordinates.add
    (group.scale (Int.ofNat (readWord a.get loc.value.bits).toNat) group.valueBase)
    (group.scale (Int.ofNat (readWord a.get loc.randomness.bits).toNat) group.randomnessBase)
  rw [← show (ofAffine valueAffine).val = group.valueBase from congrArg Subtype.val (ofAffine_toAffine ⟨_, laws.valueBaseSubgroup.1⟩),
    ← show (ofAffine valueRandomnessAffine).val = group.randomnessBase from congrArg Subtype.val (ofAffine_toAffine ⟨_, laws.randomnessBaseSubgroup.1⟩),
    ← nsmul_represented, ← nsmul_represented, add_refines, toAffine_ofAffine, toAffine_ofAffine]

def outputValueRegion : ValueRegion :=
  ⟨⟨outputLayout.value, 0, 64, 64, valueAffine⟩,
   ⟨outputLayout.valueRandomness, 255, 507, 507, valueRandomnessAffine⟩,
   1257, 1257, 1⟩

def spendValueRegion : ValueRegion :=
  ⟨⟨spendLayout.value, 27862, 27926, 27876, valueAffine⟩,
   ⟨spendLayout.valueRandomness, 28117, 28369, 28319, valueRandomnessAffine⟩,
   29119, 29069, 3⟩

theorem output_value_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : outputValueRegion.matches s = true) :
    (XY.mk (.primary 1) (.primary 2)).read a.get =
      group.valueCommit (outputWitness a.get).value (outputWitness a.get).valueRandomness :=
  outputValueRegion.reads rfl rfl hs hm

theorem spend_value_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendValueRegion.matches s = true) :
    (XY.mk (.primary 3) (.primary 4)).read a.get =
      group.valueCommit (spendWitness a.get).value (spendWitness a.get).valueRandomness :=
  spendValueRegion.reads rfl rfl hs hm

end Zcash.Pools.Sapling.Circuit
