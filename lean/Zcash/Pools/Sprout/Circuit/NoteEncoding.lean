module

public import Zcash.Pools.Sprout.Circuit.Wire
public import Zcash.Pools.Sprout.Circuit.HashModel
public import Zcash.Pools.Sprout.Circuit.Packing
public import Zcash.Pools.Sapling.Circuit.BlakeWord

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Types Zcash.Primitives.Sha256.Fips Zcash.Encoding.Fields

/-- Byte order stays little endian; only the eight bits within each byte reverse. -/
def wireBitIndex (i : Nat) : Nat := 8 * (i / 8) + (7 - i % 8)

private theorem wireBitIndex_lt {i w : Nat} (hi : i < 8 * w) :
    wireBitIndex i < 8 * w := by unfold wireBitIndex; omega

private theorem wireBitIndex_involutive (i : Nat) : wireBitIndex (wireBitIndex i) = i := by
  have hd : wireBitIndex i / 8 = i / 8 := by unfold wireBitIndex; omega
  have hm : wireBitIndex i % 8 = 7 - i % 8 := by unfold wireBitIndex; omega
  change 8 * (wireBitIndex i / 8) + (7 - wireBitIndex i % 8) = i
  rw [hd, hm]
  omega

/-- The witness's first four bits are the low nibble of its first byte, with
    bit 3 first; subsequent bytes retain the ordinary wire order. -/
def secretBitIndex (i : Nat) : Nat :=
  if i < 4 then 3 - i else wireBitIndex (i + 4) - 4

private theorem secretBitIndex_lt {i : Nat} (hi : i < 252) : secretBitIndex i < 252 := by
  unfold secretBitIndex
  split
  · omega
  · have h := wireBitIndex_lt (w := 32) (i := i + 4) (by omega)
    omega

private theorem secretBitIndex_involutive (i : Nat) : secretBitIndex (secretBitIndex i) = i := by
  by_cases hi : i < 4
  · have hj : 3 - i < 4 := by omega
    simp only [secretBitIndex, ite_eq_left hi, ite_eq_left hj]
    omega
  · have hj : 8 ≤ wireBitIndex (i + 4) := by unfold wireBitIndex; omega
    have hk : ¬ wireBitIndex (i + 4) - 4 < 4 := by omega
    simp only [secretBitIndex, ite_eq_right hi, ite_eq_right hk]
    rw [show wireBitIndex (i + 4) - 4 + 4 = wireBitIndex (i + 4) by omega,
      wireBitIndex_involutive]
    omega

def hashWord (hash : Hash32) : Vector Bool 256 :=
  Vector.ofFn fun i => hash.getLsbD (wireBitIndex i.val)

def secretWord (secret : BitVec 252) : Vector Bool 252 :=
  Vector.ofFn fun i => secret.getLsbD (secretBitIndex i.val)

private def decodePermuted (word : Vector Bool n) (p : Fin n → Fin n) : BitVec n :=
  Sapling.Circuit.Blake.fromBits fun i => word.get (p i)

private theorem decodePermuted_get (word : Vector Bool n) (p : Fin n → Fin n) (i : Fin n) :
    (decodePermuted word p).getLsbD i.val = word.get (p i) :=
  Sapling.Circuit.Blake.fromBits_get _ i

private theorem get_eq_elem (word : Vector α n) (i : Fin n) : word.get i = word[i.val] := rfl

private def hashIndex (i : Fin 256) : Fin 256 := ⟨wireBitIndex i.val, wireBitIndex_lt (w := 32) i.isLt⟩

private def secretIndex (i : Fin 252) : Fin 252 := ⟨secretBitIndex i.val, secretBitIndex_lt i.isLt⟩

@[no_expose] def decodeHash (word : Vector Bool 256) : Hash32 := decodePermuted word hashIndex

@[no_expose] def decodeSecret (word : Vector Bool 252) : BitVec 252 := decodePermuted word secretIndex

@[simp] theorem decodeHash_hashWord (hash : Hash32) : decodeHash (hashWord hash) = hash := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (decodeHash (hashWord hash)).getLsbD i = (hashWord hash).get (hashIndex ⟨i, hi⟩) from
    decodePermuted_get _ _ ⟨i, hi⟩]
  simp only [get_eq_elem, hashWord, Vector.getElem_ofFn, hashIndex, wireBitIndex_involutive]

@[simp] theorem hashWord_decodeHash (word : Vector Bool 256) : hashWord (decodeHash word) = word := by
  ext i hi
  simp only [hashWord, Vector.getElem_ofFn]
  rw [show (decodeHash word).getLsbD (wireBitIndex i) = word.get (hashIndex (hashIndex ⟨i, hi⟩)) from
    decodePermuted_get _ _ (hashIndex ⟨i, hi⟩)]
  exact congrArg word.get (Fin.ext (wireBitIndex_involutive i))

@[simp] theorem decodeSecret_secretWord (secret : BitVec 252) :
    decodeSecret (secretWord secret) = secret := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (decodeSecret (secretWord secret)).getLsbD i = (secretWord secret).get (secretIndex ⟨i, hi⟩) from
    decodePermuted_get _ _ ⟨i, hi⟩]
  simp only [get_eq_elem, secretWord, Vector.getElem_ofFn, secretIndex, secretBitIndex_involutive]

@[simp] theorem secretWord_decodeSecret (word : Vector Bool 252) :
    secretWord (decodeSecret word) = word := by
  ext i hi
  simp only [secretWord, Vector.getElem_ofFn]
  rw [show (decodeSecret word).getLsbD (secretBitIndex i) = word.get (secretIndex (secretIndex ⟨i, hi⟩)) from
    decodePermuted_get _ _ (secretIndex ⟨i, hi⟩)]
  exact congrArg word.get (Fin.ext (secretBitIndex_involutive i))

/-- This byte form is the exact hash representation in the independent statement. -/
@[simp] theorem hashWord_toList (hash : Hash32) : (hashWord hash).toList = shaHashBits hash := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [Vector.getElem_toList, hashWord, Vector.getElem_ofFn]
  simp only [shaHashBits, Hash32.toWireBytes, Hash32.appendWireBytes,
    show ByteArray.emptyWithCapacity 32 = ByteArray.empty from rfl] at hj ⊢
  exact (appendLE_bits_getElem 32 hash.toNat i hj).symm

def readWord (get : Lookup) (word : Vector Bit n) : Vector Bool n := word.map (Bit.read get)

def readHash (get : Lookup) (word : Vector Bit 256) : Hash32 := decodeHash (readWord get word)

def readSecret (get : Lookup) (word : Vector Bit 252) : BitVec 252 := decodeSecret (readWord get word)

@[simp] theorem hashWord_readHash (get : Lookup) (word : Vector Bit 256) :
    hashWord (readHash get word) = readWord get word := hashWord_decodeHash _

@[simp] theorem secretWord_readSecret (get : Lookup) (word : Vector Bit 252) :
    secretWord (readSecret get word) = readWord get word := secretWord_decodeSecret _

theorem readHash_hashWord (get : Lookup) (word : Vector Bit 256) (hash : Hash32)
    (h : readWord get word = hashWord hash) : readHash get word = hash := by
  simp [readHash, h]

theorem readSecret_secretWord (get : Lookup) (word : Vector Bit 252) (secret : BitVec 252)
    (h : readWord get word = secretWord secret) : readSecret get word = secret := by
  simp [readSecret, h]

@[simp] theorem readWord_toList (get : Lookup) (word : Vector Bit n) :
    (readWord get word).toList = word.toList.map (Bit.read get) := Vector.toList_map

theorem readHash_iff (get : Lookup) (word : Vector Bit 256) (hash : Hash32) :
    readHash get word = hash ↔ word.toList.map (Bit.read get) = shaHashBits hash := by
  constructor
  · intro h
    calc word.toList.map (Bit.read get) = (hashWord (readHash get word)).toList := by simp
      _ = shaHashBits hash := by rw [h, hashWord_toList]
  · intro h
    apply readHash_hashWord
    apply Vector.toList_inj.mp
    simpa using h

private def valueIndex (i : Fin 64) : Fin 64 := ⟨wireBitIndex i.val, wireBitIndex_lt (w := 8) i.isLt⟩

/-- Interpret the commitment's per-byte MSB-first view of a note amount. -/
@[no_expose] def readNoteValue (get : Lookup) (word : Vector Bit 64) : UInt64 :=
  UInt64.ofBitVec (decodePermuted (readWord get word) valueIndex)

private theorem readNoteValue_testBit (get : Lookup) (word : Vector Bit 64) (i : Fin 64) :
    (readNoteValue get word).toNat.testBit i.val = (word.get (valueIndex i)).read get := by
  change (decodePermuted (readWord get word) valueIndex).getLsbD i.val = _
  rw [decodePermuted_get]
  simp only [get_eq_elem, readWord, Vector.getElem_map]

theorem readNoteValue_valueBits (get : Lookup) (word : Vector Bit 64) :
    valueBits (readNoteValue get word) = word.toList.map (Bit.read get) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [valueBits_getElem]
  have h : i < 64 := by simpa using hj
  change (readNoteValue get word).toNat.testBit (wireBitIndex i) = _
  have he := readNoteValue_testBit get word (valueIndex ⟨i, h⟩)
  simpa only [get_eq_elem, valueIndex, wireBitIndex_involutive, List.getElem_map, Vector.getElem_toList] using he

end Zcash.Pools.Sprout.Circuit
