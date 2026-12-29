module

public import Zcash.Pools.Sapling.Circuit.GadgetRows
public import Zcash.Pools.Sapling.Statement.Proofs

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

/-- Point and field readback are offset by exactly the leading one, never
    by an additional input slot. -/
theorem primary_get {a : Assignment} {xs : List Fr} (h : a.publicInputs = xs) (i : Nat) :
    a.get (.primary i) = xs[i]?.getD 0 := by
  change (a.primary[i]?).getD 0 = _
  rw [← Array.getElem?_toList, ← h]
  rfl

theorem read_public_point {σ : Var → Fr} {p : Point} (idx : Nat) (hc : p.Canonical)
    (hu : σ (.primary idx) = Jubjub.toField p.u)
    (hv : σ (.primary (idx + 1)) = Jubjub.toField p.v) :
    (XY.mk (.primary idx) (.primary (idx+1))).read σ = p := by
  refine Jubjub.ext_canonical (Jubjub.point_canonical _ _) hc ?_ ?_
  · apply Jubjub.toField_injective
    simpa only [GadgetRows.XY.read_x] using hu
  · apply Jubjub.toField_injective
    simpa only [GadgetRows.XY.read_y] using hv

theorem output_public_readback {a : Assignment} {i : OutputInputs} (hi : i.Domain)
    (h : a.publicInputs = SaplingCircuitKind.output.primary i) :
    (XY.mk (.primary 1) (.primary 2)).read a.get = i.cv ∧
    (XY.mk (.primary 3) (.primary 4)).read a.get = i.ephemeralKey ∧
    Jubjub.ofField (a.get (.primary 5)) = i.cmu := by
  refine ⟨read_public_point 1 hi.1.2 (primary_get h 1) (primary_get h 2),
    read_public_point 3 hi.2.2 (primary_get h 3) (primary_get h 4), ?_⟩
  have hc : a.get (.primary 5) = Jubjub.toField i.cmu := primary_get h 5
  rw [hc, Jubjub.ofField_toField]

/-- Spend nullifier reconstruction includes the high two bits and rejects
    replacing the two limbs by a single Fr residue. -/
theorem spend_public_readback {a : Assignment} {i : SpendInputs} (hi : i.Domain)
    (h : a.publicInputs = SaplingCircuitKind.spend.primary i) :
    (XY.mk (.primary 1) (.primary 2)).read a.get = i.rk ∧
    (XY.mk (.primary 3) (.primary 4)).read a.get = i.cv ∧
    Jubjub.ofField (a.get (.primary 5)) = i.anchor ∧
    BitVec.ofNat 256 ((a.get (.primary 6)).val + 2^254 * (a.get (.primary 7)).val) = i.nullifier := by
  refine ⟨read_public_point 1 hi.2.2 (primary_get h 1) (primary_get h 2),
    read_public_point 3 hi.1.2 (primary_get h 3) (primary_get h 4), ?_, ?_⟩
  · have hc : a.get (.primary 5) = Jubjub.toField i.anchor := primary_get h 5
    rw [hc, Jubjub.ofField_toField]
  · have lo : a.get (.primary 6) = Jubjub.toField (baseOfNat (i.nullifier.value % 2^254)) := primary_get h 6
    have hi : a.get (.primary 7) = Jubjub.toField (baseOfNat (i.nullifier.value / 2^254)) := primary_get h 7
    have val (x : BaseField) : (Jubjub.toField x).val = x.val :=
      congrArg Fin.val (Jubjub.ofField_toField x)
    rw [lo, hi, val, val, nullifier_reconstruction]
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt i.nullifier.isLt

end Zcash.Pools.Sapling.Circuit
