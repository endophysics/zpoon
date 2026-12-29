module

public import Zcash.Pools.Sapling.Circuit.GadgetRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement R1CS
open GadgetRows (XY)

/-- Read bits in SDK order, without reducing them modulo the Jubjub subgroup order. -/
def readWord (σ : Var → Fr) (ws : Vector Var width) : BitVec width :=
  BitVec.ofNat width (bitsNat (ws.toList.map (readBit ∘ σ)))

@[simp] theorem readWord_toNat (σ : Var → Fr) (ws : Vector Var width) :
    (readWord σ ws).toNat = bitsNat (ws.toList.map (readBit ∘ σ)) := by
  have h := bitsNat_lt (ws.toList.map (readBit ∘ σ))
  simp only [readWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using h)]

structure OutputLayout where
  value : Vector Var 64
  valueRandomness : Vector Var 252
  noteRandomness : Vector Var 252
  ephemeralSecret : Vector Var 252
  diversifiedBase : XY
  recipientWord : Vector Var 256

/-- Invalid rows have no semantic guarantee. In particular this projection
    never consults `PaymentAddress`, checks a recipient encoding, or changes
    a scalar representative read from a Boolean wire. -/
def OutputLayout.witness (loc : OutputLayout) (σ : Var → Fr) : OutputWitness where
  diversifiedBase := loc.diversifiedBase.read σ
  transmissionKey := readWord σ loc.recipientWord
  value := UInt64.ofBitVec (readWord σ loc.value)
  valueRandomness := (readWord σ loc.valueRandomness).toFin
  noteRandomness := (readWord σ loc.noteRandomness).toFin
  ephemeralSecret := (readWord σ loc.ephemeralSecret).toFin

structure MerkleLevelLayout where
  position : Var
  left : Vector Var 255
  right : Vector Var 255

/-- The selected sibling representative is the one actually used by the
    hash. Reading the sibling's separate field wire would discard allowed
    noncanonical decompositions. -/
def MerkleLevelLayout.readSibling (loc : MerkleLevelLayout) (σ : Var → Fr) : MerkleBits :=
  (readWord σ (if readBit (σ loc.position) then loc.left else loc.right)).toFin

def MerkleLevelLayout.readCurrent (loc : MerkleLevelLayout) (σ : Var → Fr) : MerkleBits :=
  (readWord σ (if readBit (σ loc.position) then loc.right else loc.left)).toFin

structure SpendLayout where
  merkle : Vector MerkleLevelLayout 32
  diversifiedBase : XY
  transmissionKey : XY
  authorizationKey : XY
  oldCommitment : XY
  value : Vector Var 64
  valueRandomness : Vector Var 252
  noteRandomness : Vector Var 252
  randomizer : Vector Var 252
  provingKey : Vector Var 252

def SpendLayout.path (loc : SpendLayout) (σ : Var → Fr) : MerklePath :=
  ⟨loc.merkle.toList.map (·.readSibling σ), by simp,
   UInt32.ofBitVec (readWord σ (loc.merkle.map (·.position)))⟩

def SpendLayout.witness (loc : SpendLayout) (σ : Var → Fr) : SpendWitness where
  path := loc.path σ
  diversifiedBase := loc.diversifiedBase.read σ
  transmissionKey := loc.transmissionKey.read σ
  authorizationKey := loc.authorizationKey.read σ
  oldCommitment := loc.oldCommitment.read σ
  value := UInt64.ofBitVec (readWord σ loc.value)
  valueRandomness := (readWord σ loc.valueRandomness).toFin
  noteRandomness := (readWord σ loc.noteRandomness).toFin
  randomizer := (readWord σ loc.randomizer).toFin
  provingKey := (readWord σ loc.provingKey).toFin

def auxSpan (first : Nat) (width : Nat) : Vector Var width :=
  Vector.ofFn fun i => .aux (first + i.val)

def adjacentPair (i : Nat) : XY := ⟨.aux i, .aux (i + 1)⟩

/-- Wire projection for the selected 0.9.0 Output capture. Independent
    checks of the indexed rows, not their labels, establish its meaning. -/
def outputLayout : OutputLayout :=
  ⟨auxSpan 0 64, auxSpan 255 252, auxSpan 6813 252, auxSpan 2058 252,
   adjacentPair 1263, auxSpan 5575 256⟩

/-- The selected 32-depth Spend capture allocates each path level with a
    fixed stride. Position and non-strict left/right bits are read before
    projecting either the field congruence or the semantic sibling. -/
def spendLayout : SpendLayout :=
  ⟨Vector.ofFn fun i =>
    let offset := 1381 * i.val
    ⟨.aux (32613 + offset), auxSpan (32617 + offset) 255, auxSpan (32872 + offset) 255⟩,
   adjacentPair 24539, adjacentPair 27810, adjacentPair 0, adjacentPair 32611,
   auxSpan 27812 64, auxSpan 28067 252, auxSpan 31605 252, auxSpan 21 252, auxSpan 1029 252⟩

def outputWitness (σ : Var → Fr) : OutputWitness := outputLayout.witness σ

def spendWitness (σ : Var → Fr) : SpendWitness := spendLayout.witness σ

end Zcash.Pools.Sapling.Circuit
