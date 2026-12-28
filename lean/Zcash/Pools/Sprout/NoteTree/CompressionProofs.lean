module

public import Zcash.Pools.Sprout.NoteTree.Compression
public import Zcash.Encoding.Words.Proofs
public import Zcash.Primitives.Sha256.Fips.Bridge

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree

open Zcash.Types Zcash.Primitives.Sha256.Fips

/-- The protocol's restricted 512-to-256-bit SHA256Compress, using the FIPS
bit model with its initial state, block parse, rounds and feed-forward. -/
def SHA256Compress (input output : List Bool) : Prop :=
  input.length = 512 ∧
    output = Spec.bitsOfWords (Spec.compress Spec.H0 (Spec.blockOfBits input))

/-- Independent fixed-width raw-block relation; the concatenation order is
stated without the executable byte-buffer builder. -/
def RawCompression (left right result : Hash32) : Prop :=
  SHA256Compress
    (Spec.bitsOfBytes left.toWireBytes.data.toList ++ Spec.bitsOfBytes right.toWireBytes.data.toList)
    (Spec.bitsOfBytes result.toWireBytes.data.toList)

theorem compressionInput_eq (left right : Hash32) :
    compressionInput left right = left.toWireBytes ++ right.toWireBytes := by
  simp [compressionInput, Hash32.appendWireBytes_eq,
    show ByteArray.emptyWithCapacity 64 = ByteArray.empty from rfl]

theorem compressionInput_size (left right : Hash32) : (compressionInput left right).size = 64 := by
  simp [compressionInput_eq, ByteArray.size_append]

theorem compress_raw (left right : Hash32) : RawCompression left right (compress left right) := by
  let block := compressionInput left right
  let bs := block.data.toList
  have length : bs.length = 64 := (Array.length_toList).trans (compressionInput_size left right)
  have split : Spec.bitsOfBytes bs = Spec.bitsOfBytes left.toWireBytes.data.toList ++
      Spec.bitsOfBytes right.toWireBytes.data.toList := by
    simp only [bs, block, compressionInput_eq, ByteArray.data_append, Array.toList_append,
      Bridge.bitsOfBytes_append]
  unfold RawCompression SHA256Compress
  rw [← split]
  refine ⟨by rw [Spec.length_bitsOfBytes, length], ?_⟩
  have inputWords : (Fast.wordsAt block 0).map UInt32.toBitVec =
      Spec.blockOfBits (Spec.bitsOfBytes bs) := by
    rw [Fast.wordsAt_eq, List.drop_zero, List.take_of_length_le (Nat.le_of_eq length),
      Bridge.wordsOfBlock_eq_blockOfBits _ length]
  unfold compress
  rw [Hash32.toWireBytes_ofWireBytes32, Fast.squeeze_eq, Fast.compress_abs, Fast.H0_eq]
  change Spec.bitsOfBytes ((List.finRange 8).flatMap fun i =>
      Impl.bytesOfWord (Spec.compress Spec.H0 ((Fast.wordsAt block 0).map UInt32.toBitVec))[i]) = _
  rw [inputWords, Bridge.bitsOfBytes_flatMap]
  simp only [Bridge.bitsOfBytes_bytesOfWord, Spec.bitsOfWords]

/-- The independent bit relation determines exactly one raw node. -/
theorem RawCompression.unique {left right first second : Hash32}
    (a : RawCompression left right first) (b : RawCompression left right second) : first = second := by
  have bytes := congrArg Spec.bytesOfBits (a.2.trans b.2.symm)
  simp only [Spec.bytesOfBits_bitsOfBytes] at bytes
  have equalWire : first.toWireBytes = second.toWireBytes := by
    cases e1 : first.toWireBytes with
    | mk x =>
      cases e2 : second.toWireBytes with
      | mk y =>
        simp only [e1, e2] at bytes
        exact congrArg ByteArray.mk (Array.toList_inj.mp bytes)
  have equalParsed := congrArg Hash32.ofWireBytes equalWire
  simpa only [Hash32.ofWireBytes_toWireBytes, Option.some.injEq] using equalParsed

theorem compress_iff {left right result : Hash32} :
    RawCompression left right result ↔ compress left right = result :=
  ⟨fun spec => (compress_raw left right).unique spec, fun eq => eq ▸ compress_raw left right⟩

/-- Raw serialization of the mathematical FIPS output state. -/
def modelOutput (state : Vector Spec.Word 8) : ByteArray :=
  ((List.finRange 8).flatMap fun i => Impl.bytesOfWord state[i]).toByteArray

theorem modelOutput_size (state : Vector Spec.Word 8) : (modelOutput state).size = 32 := by
  rw [modelOutput, List.size_toByteArray, Spec.length_flatMap_const _ _ 4 fun _ => rfl]
  simp

/-- Mathematical reference node, using the FIPS bit model rather than fast
compression or the executable byte-buffer builder. -/
def modelCompress (left right : Hash32) : Hash32 :=
  let bits := Spec.bitsOfBytes left.toWireBytes.data.toList ++
    Spec.bitsOfBytes right.toWireBytes.data.toList
  let state := Spec.compress Spec.H0 (Spec.blockOfBits bits)
  Hash32.ofWireBytes32 (modelOutput state) (modelOutput_size state)

theorem modelCompress_raw (left right : Hash32) : RawCompression left right (modelCompress left right) := by
  unfold RawCompression SHA256Compress modelCompress
  rw [Hash32.toWireBytes_ofWireBytes32]
  constructor
  · simp [Spec.length_bitsOfBytes, Array.length_toList]
  · simp only [modelOutput, List.toList_data_toByteArray, Bridge.bitsOfBytes_flatMap,
      Bridge.bitsOfBytes_bytesOfWord, Spec.bitsOfWords]

theorem compress_eq_model (left right : Hash32) : compress left right = modelCompress left right :=
  compress_iff.mp (modelCompress_raw left right)

end Zcash.Pools.Sprout.NoteTree
