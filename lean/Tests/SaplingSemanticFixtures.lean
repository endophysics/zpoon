module

public import Zcash.Pools.Sapling.Circuit.WitnessFill

public section

namespace Tests.SaplingSemanticFixtures

open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit

private def p : Primitives := Concrete.primitives

def orderTwo : Point := Coordinates.point 0 (jubjubQ - 1)

def withTorsion (x : Point) : Point := group.add x orderTwo

private def high (delta : Nat) : ScalarBits := Fin.ofNat _ (2^252 - 1 - delta)

/-- The expected public roles come from the witness equations, not a row
    solver, matrix projection, SDK auxiliary assignment, or catalogue. -/
def outputInput (w : OutputWitness) : OutputInputs :=
  ⟨group.valueCommit w.value w.valueRandomness,
    (p.noteCommit w.noteRandomness w.diversifiedBase.representation w.transmissionKey w.value).u,
    group.scale (Int.ofNat w.ephemeralSecret.val) w.diversifiedBase⟩

theorem outputDomain (w : OutputWitness) (base : w.diversifiedBase.WellFormed)
    (nonSmall : group.nonSmall w.diversifiedBase = true) :
    WitnessFill.OutputDomain (outputInput w) w :=
  ⟨⟨laws.addClosed _ _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1)
      (laws.scaleClosed _ _ laws.randomnessBaseSubgroup.1),
    laws.scaleClosed _ _ base⟩, base, ⟨rfl, rfl, nonSmall, rfl⟩⟩

-- All value bits, three distinct above-r scalars and all 256 raw recipient bits.
def maxOutput : OutputWitness :=
  ⟨withTorsion group.provingBase, BitVec.ofNat 256 (2^256 - 1),
    0xffffffffffffffff, high 0, high 2, high 4⟩

-- Two identity public points are valid circuit outputs, even though the
-- consensus admission predicate is a separate, stronger check.
def zeroOutput : OutputWitness :=
  ⟨group.randomnessBase, BitVec.ofNat 256 (2^255 + 0x6208fa91), 0, 0, 0, 0⟩

-- An odd r kills the subgroup component but retains the order-two component.
-- Reducing the scalar mod r before the full-group action would give identity.
def torsionOutput : OutputWitness :=
  ⟨withTorsion group.valueBase, BitVec.ofNat 256 (2^254 + 0x19bca03),
    0x8072d20a00000001, 0x412d, 0x990b, Fin.ofNat _ jubjubR⟩

private def representative (raw : Bool) (x : BaseField) : MerkleBits :=
  if raw && x.val + jubjubQ < 2^255 then Fin.ofNat _ (x.val + jubjubQ)
  else ⟨x.val, x.isLt.trans (by decide)⟩

private theorem representative_eq (raw : Bool) (x : BaseField) :
    baseOfNat (representative raw x).val = x := by
  unfold representative
  split
  · rename_i h
    have hb : x.val + jubjubQ < 2^255 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    apply Fin.ext
    change ((x.val + jubjubQ) % 2^255) % jubjubQ = x.val
    rw [Nat.mod_eq_of_lt hb, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  · exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Independently walk the semantic tree from leaf to root. Keep the actual
    representative used at each layer rather than recomputing it from a row. -/
private def walk (raw : Bool) (layer position : Nat) (node : BaseField) :
    List MerkleBits → List MerkleBits × BaseField
  | [] => ([], node)
  | sibling :: rest =>
    let x := representative raw node
    let parent := if position % 2 = 0 then p.merkleCRH layer x sibling else p.merkleCRH layer sibling x
    let (tail, root) := walk raw (layer - 1) (position / 2) parent rest
    (x :: tail, root)

private theorem walk_ok (raw : Bool) (layer position : Nat) (node : BaseField)
    (siblings : List MerkleBits) :
    (walk raw layer position node siblings).1.length = siblings.length ∧
    PathTrace layer position node siblings (walk raw layer position node siblings).1
      (walk raw layer position node siblings).2 := by
  induction siblings generalizing layer position node with
  | nil => exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    simp only [walk, List.length_cons, PathTrace, pathCompression_eq]
    exact ⟨congrArg Nat.succ (ih ..).1, representative_eq .., (ih ..).2⟩

structure SpendSeed where
  path : MerklePath
  diversifiedBase : Point
  authorizationKey : Point
  value : UInt64
  valueRandomness : ScalarBits
  noteRandomness : ScalarBits
  randomizer : ScalarBits
  provingKey : ScalarBits

private def spendWitnessOf (s : SpendSeed) : SpendWitness :=
  let nk := group.scale (Int.ofNat s.provingKey.val) group.provingBase
  let ivk := p.crhIvk s.authorizationKey.representation nk.representation
  let pkd := group.scale (Int.ofNat ivk.val) s.diversifiedBase
  let cm := p.noteCommit s.noteRandomness s.diversifiedBase.representation pkd.representation s.value
  ⟨s.path, s.diversifiedBase, pkd, s.value, s.valueRandomness, cm, s.noteRandomness,
    s.randomizer, s.authorizationKey, s.provingKey⟩

private def spendInputOf (w : SpendWitness) (anchor : BaseField) : SpendInputs :=
  ⟨anchor, group.valueCommit w.value w.valueRandomness,
    p.prfNf (w.nullifierKey group) (p.mix group w.oldCommitment w.path.position).representation,
    group.add w.authorizationKey (group.scale (Int.ofNat w.randomizer.val) group.spendBase)⟩

structure SpendFixture where
  input : SpendInputs
  witness : SpendWitness
  currents : WitnessFill.Currents
  root : BaseField

/-- Deliberately expose a different anchor for the zero-value case while
    still specifying every path layer and computing the actual private root. -/
def spendFixture (s : SpendSeed) (raw : Bool) : SpendFixture :=
  let w := spendWitnessOf s
  let trace := walk raw 31 w.path.position.toNat w.oldCommitment.u w.path.siblings
  let anchor := if w.value = 0 then baseOfNat (trace.2.val + 1) else trace.2
  ⟨spendInputOf w anchor, w, ⟨trace.1.toArray, by
    simpa [w.path.depth] using (walk_ok raw 31 w.path.position.toNat w.oldCommitment.u w.path.siblings).1⟩,
    trace.2⟩

theorem spendDomain (s : SpendSeed) (raw : Bool)
    (base : s.diversifiedBase.WellFormed) (ak : s.authorizationKey.WellFormed)
    (baseNonSmall : group.nonSmall s.diversifiedBase = true)
    (akNonSmall : group.nonSmall s.authorizationKey = true) :
    let f := spendFixture s raw
    WitnessFill.SpendDomain f.input f.witness f.currents := by
  let f := spendFixture s raw
  let w := spendWitnessOf s
  let t := walk raw 31 w.path.position.toNat w.oldCommitment.u w.path.siblings
  have trace : PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings
      f.currents.toList f.root := by
    change PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings t.1.toArray.toList t.2
    rw [List.toList_toArray]
    exact (walk_ok raw 31 w.path.position.toNat w.oldCommitment.u w.path.siblings).2
  have guard : w.value = 0 ∨ f.root = f.input.anchor := by
    by_cases zero : w.value = 0
    · exact .inl zero
    · right
      change t.2 = if w.value = 0 then baseOfNat (t.2.val + 1) else t.2
      rw [ite_eq_right zero]
  have cv := laws.addClosed _ _ (laws.scaleClosed (Int.ofNat w.value.toNat) _ laws.valueBaseSubgroup.1)
    (laws.scaleClosed (Int.ofNat w.valueRandomness.val) _ laws.randomnessBaseSubgroup.1)
  have rk := laws.addClosed _ _ ak (laws.scaleClosed (Int.ofNat w.randomizer.val) _ laws.spendBaseSubgroup.1)
  have pk : w.transmissionKey.WellFormed := laws.scaleClosed _ _ base
  have cm : w.oldCommitment.WellFormed := (Concrete.domainLaws.noteCommitSubgroup _ _ _ _).1
  have path : w.value = 0 ∨ w.path.Valid p w.oldCommitment.u f.input.anchor := by
    rcases guard with z | e
    · exact .inl z
    · right
      apply (pathTrace_iff 31 w.path.position.toNat w.oldCommitment.u f.input.anchor w.path.siblings).mp
      exact ⟨f.currents.toList, e ▸ trace⟩
  exact ⟨⟨⟨cv, rk⟩, ⟨base, pk, cm, ak⟩,
      ⟨rfl, path, rfl, baseNonSmall, akNonSmall, rfl, rfl, rfl⟩⟩, f.root, trace, guard⟩

private def path (position : UInt32) (salt : Nat) : MerklePath :=
  ⟨(List.range 32).map (fun j => Fin.ofNat _
    (if j % 4 = 0 then jubjubQ + salt + j else if j % 4 = 1 then 2^255 - 1
     else 2^254 + salt * (j + 1)^2 + j)), by simp, position⟩

-- Max-width witnesses with independent above-order words for every scalar role.
def maxSpend : SpendSeed :=
  ⟨path 0xffffffff 0x39ad, withTorsion group.valueBase, withTorsion group.provingBase,
    0xffffffffffffffff, high 0, high 2, high 4, high 6⟩

-- Mixed directions and fresh keys; zero randomizer leaves rk equal to ak.
-- Neither the path nor the commitment is inherited from an SDK or a basis.
def mixedSpend : SpendSeed :=
  ⟨path 0xa3672cf0 0x6316, group.provingBase, group.randomnessBase, 0x8190a70201230033,
    0x6982, 0x2d0b, 0, 0x83a5⟩

-- The zero proving key yields an identity nk. The non-small authorization
-- point cancels its randomizer in rk, and cv is identity independently.
def zeroSpend : SpendSeed :=
  ⟨path 0 0x76b8, group.randomnessBase, group.neg group.spendBase, 0, 0, 0, 1, 0⟩

end Tests.SaplingSemanticFixtures
