module

public import Zcash.Pools.Sapling.Statement.Spec

@[expose] public section

namespace Tests.SaplingLifecycleCases
open Zcash.Types Zcash.Pools.Sapling.Statement

/- All chosen constants and operations here are toy, not Pedersen, PRFs,
   Groth16, group-domain evidence, or predictions about real collisions. -/

def toyPoint (u v : Nat) : Point :=
  ⟨baseOfNat u, baseOfNat v, BitVec.ofNat 256 (u + 256 * v)⟩

def toyGroup : GroupOps where
  identity := toyPoint 0 0
  add := fun _ b => b
  neg := id
  scale := fun n p => if p = toyPoint 3 3 then toyPoint n.toNat 0 else p
  valueBase := toyPoint 1 1
  randomnessBase := toyPoint 1 1
  spendBase := toyPoint 1 1
  provingBase := toyPoint 3 3

def toy : Primitives where
  noteCommit := fun _ _ _ _ => toyPoint 1 1
  positionBase := toyPoint 1 1
  prfNf := fun a _ => a
  crhIvk := fun _ _ => 0
  merkleCRH := fun _ _ _ => baseOfNat 2

def aliasToy : Primitives := { toy with
  merkleCRH := fun layer left _ => if layer = 31 ∧ left.val = jubjubQ then baseOfNat 7 else baseOfNat 3 }

def aliasBits : MerkleBits := ⟨jubjubQ, by decide⟩

-- A permitted decomposition is necessary for this result; merely changing
-- the leaf or trying both child orders with canonical zero would not suffice.
theorem aliasNeeded : MerkleWalk aliasToy 31 0 (baseOfNat 0) [5] (baseOfNat 7) ∧
    aliasToy.merkleCRH 31 0 5 ≠ baseOfNat 7 ∧
    aliasToy.merkleCRH 31 5 aliasBits ≠ baseOfNat 7 ∧
    aliasToy.merkleCRH 0 aliasBits 5 ≠ baseOfNat 7 := by
  refine ⟨⟨aliasBits, by decide, ?_⟩, by decide, by decide, by decide⟩
  change aliasToy.merkleCRH 31 aliasBits 5 = baseOfNat 7
  decide

-- Two distinct *ordered* queries at the same toy layer yield the same result.
theorem locatedToyCollision :
    ((4, 5) : MerkleBits × MerkleBits) ≠ (5, 4) ∧
    toy.merkleCRH 31 4 5 = toy.merkleCRH 31 5 4 ∧
    MerkleWalk toy 31 0 (baseOfNat 4) [5] (baseOfNat 2) ∧
    MerkleWalk toy 31 1 (baseOfNat 4) [5] (baseOfNat 2) := by
  exact ⟨by decide, rfl, ⟨4, rfl, rfl⟩, ⟨4, rfl, rfl⟩⟩

-- A padded leaf has an anchor walk but is not a historical Output occurrence.
theorem paddedNotCreated :
    ([baseOfNat 4] : List BaseField)[1]? = none ∧
    MerkleWalk toy 31 1 (baseOfNat 1) [4] (baseOfNat 2) := by
  exact ⟨rfl, ⟨1, rfl, rfl⟩⟩

def dummyPath : MerklePath := ⟨List.replicate 32 0, by decide, 4294967295⟩
def zeroWitness : SpendWitness := ⟨dummyPath, toyPoint 1 1, toyPoint 1 1, 0, 0,
  toyPoint 1 1, 0, 0, toyPoint 1 1, 1⟩
def zeroInputs : SpendInputs := ⟨baseOfNat 91, toyPoint 1 1, 1, toyPoint 1 1⟩

theorem wrongAnchorAtEnd (n layer position : Nat) (leaf : BaseField)
    (h : MerkleWalk toy layer position leaf (List.replicate (n + 1) 0) (baseOfNat 91)) : False := by
  induction n generalizing layer position leaf with
  | zero =>
    obtain ⟨_, _, h⟩ := h
    have different : baseOfNat 2 ≠ baseOfNat 91 := by decide
    exact different (by simpa only [List.replicate_zero, toy, MerkleWalk, ite_self] using h)
  | succ n ih =>
    obtain ⟨_, _, h⟩ := h
    exact ih _ _ _ h

theorem zeroDoesNotCreate : SpendRelation toyGroup toy zeroInputs zeroWitness ∧
    ¬ zeroWitness.path.Valid toy zeroWitness.oldCommitment.u zeroInputs.anchor := by
  constructor
  · constructor <;> first | exact Or.inl rfl | decide
  · exact wrongAnchorAtEnd 31 31 _ _

-- Equality of an extraction is distinct from equality of complete toy points;
-- equality of complete toy points is distinct from equality of their messages.
theorem openingClassifications :
    (toyPoint 9 2).u = (toyPoint 9 3).u ∧ toyPoint 9 2 ≠ toyPoint 9 3 ∧
    toy.noteCommit 1 4 5 9 = toy.noteCommit 2 4 6 9 ∧ (5 : Hash32) ≠ 6 := by decide

private theorem constantTail (n layer position : Nat) :
    MerkleWalk toy layer position (baseOfNat 2) (List.replicate n 0) (baseOfNat 2) := by
  induction n generalizing layer position with
  | zero => rfl
  | succ n ih =>
    refine ⟨2, rfl, ?_⟩
    split <;> exact ih _ _

-- The two positive Spend relations share one note and one position but
-- instantiate distinct proving-key effects. The toy IVK does not authenticate nk.
def positive : SpendWitness := { zeroWitness with value := 5 }
def otherKey : SpendWitness := { positive with provingKey := 2 }
def positiveInputs : SpendInputs := { zeroInputs with anchor := baseOfNat 2 }
def otherInputs : SpendInputs := { positiveInputs with nullifier := 2 }

private theorem positivePath : positive.path.Valid toy positive.oldCommitment.u positiveInputs.anchor := by
  refine ⟨1, rfl, ?_⟩
  exact constantTail 31 30 _

theorem noteDoesNotDetermineKey : SpendRelation toyGroup toy positiveInputs positive ∧
    SpendRelation toyGroup toy otherInputs otherKey ∧
    positive.value ≠ 0 ∧ positive.oldCommitment = otherKey.oldCommitment ∧
    positive.path.position = otherKey.path.position ∧
    positive.nullifierKey toyGroup ≠ otherKey.nullifierKey toyGroup ∧
    positiveInputs.nullifier ≠ otherInputs.nullifier := by
  refine ⟨?_, ?_, by decide, rfl, rfl, by decide, by decide⟩
  all_goals constructor <;> first | exact Or.inr positivePath | decide

#print axioms aliasNeeded
#print axioms locatedToyCollision
#print axioms paddedNotCreated
#print axioms zeroDoesNotCreate
#print axioms openingClassifications
#print axioms noteDoesNotDetermineKey

end Tests.SaplingLifecycleCases
