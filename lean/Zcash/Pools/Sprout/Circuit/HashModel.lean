module

public import Zcash.Pools.Sprout.NoteTree.CompressionProofs
public import Zcash.Pools.Sprout.Statement.Opening
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Types Zcash.Primitives.Sha256.Fips

/-- The suffix appended by the archived byte-aligned SHA gadget at the exact
    105-byte message width: 1, 119 zeros, then the 64-bit MSB-first length. -/
def noteShaSuffix : List Bool := (true :: List.replicate 119 false) ++ Spec.bitsOfNat 64 840

@[simp] theorem noteShaSuffix_length : noteShaSuffix.length = 184 := by simp [noteShaSuffix]

theorem noteShaPad (bits : List Bool) (h : bits.length = 840) :
    Spec.pad bits = bits ++ noteShaSuffix := by
  simp [Spec.pad, noteShaSuffix, h]

/-- FIPS parsing of a padded note processes exactly two complete blocks. -/
theorem noteShaParse (bits : List Bool) (h : bits.length = 840) :
    Spec.parse (Spec.pad bits) =
      [ Spec.blockOfBits (bits.take 512),
        Spec.blockOfBits (bits.drop 512 ++ noteShaSuffix) ] := by
  rw [noteShaPad bits h]
  rw [Spec.parse_cons _ (by simp [h])]
  rw [List.take_append_of_le_length (by omega : 512 ≤ bits.length),
    List.drop_append_of_le_length (by omega : 512 ≤ bits.length)]
  let block := bits.drop 512 ++ noteShaSuffix
  have hblock : block.length = 512 := by simp [block, h]
  change Spec.blockOfBits (bits.take 512) :: Spec.parse block = _
  rw [Spec.parse_cons block (by omega)]
  have whole : block.take 512 = block := List.take_of_length_le (by omega)
  have done : block.drop 512 = [] := List.drop_of_length_le (by omega)
  rw [whole, done, Spec.parse_nil_of_lt _ (by simp)]

theorem noteShaTwoBlocks (bits : List Bool) (h : bits.length = 840) :
    Spec.sha256 bits = Spec.bitsOfWords
      (Spec.compress (Spec.compress Spec.H0 (Spec.blockOfBits (bits.take 512)))
        (Spec.blockOfBits (bits.drop 512 ++ noteShaSuffix))) := by
  rw [Spec.sha256, Spec.hash, noteShaParse bits h]
  rfl

/-- SHA's bits within each wire byte, not the numeric little-endian Hash32
    bit order. -/
def shaHashBits (x : Hash32) : List Bool := Spec.bitsOfBytes x.toWireBytes.data.toList

@[simp] theorem shaHashBits_length (x : Hash32) : (shaHashBits x).length = 256 := by
  simp [shaHashBits, Spec.length_bitsOfBytes, Array.length_toList]

/-- The circuit feeds the canonical note message, without a second digest or
    a display-hex conversion. -/
def shaCommitmentBits (note : Statement.Note) : List Bool :=
  Spec.bitsOfBytes note.commitmentMessage.data.toList

@[simp] theorem shaCommitmentBits_length (note : Statement.Note) :
    (shaCommitmentBits note).length = 840 := by
  rw [shaCommitmentBits, Spec.length_bitsOfBytes, Array.length_toList]
  exact congrArg (8 * ·) note.commitmentMessage_size

theorem shaCommitmentBits_eq (note : Statement.Note) :
    Spec.sha256 (shaCommitmentBits note) = shaHashBits note.commitment := by
  rw [shaHashBits, Statement.Note.commitment, Zcash.Primitives.Sha256.Digest.toHash32,
    Hash32.toWireBytes_ofWireBytes32, Zcash.Primitives.Sha256.hash_eq_model]
  simp only [Zcash.Primitives.Sha256.Model.hash, List.toList_data_toByteArray,
    Spec.sha256_bytes, shaCommitmentBits]
  exact (Spec.bitsOfBytes_bytesOfBits _ (by rw [Spec.length_sha256])).symm

theorem shaCompressBits_eq (left right : Hash32) :
    Spec.bitsOfWords (Spec.compress Spec.H0 (Spec.blockOfBits (shaHashBits left ++ shaHashBits right))) =
      shaHashBits (NoteTree.compress left right) :=
  (NoteTree.compress_raw left right).2.symm

end Zcash.Pools.Sprout.Circuit
