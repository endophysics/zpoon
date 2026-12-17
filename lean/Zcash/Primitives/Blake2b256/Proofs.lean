module
import all Init.Data.Nat.Fold

public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Blake2b256.Model
public import Zcash.Primitives.Blake2b256.Compression.Proofs
public import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Primitives.Blake2b256

namespace Exec

private theorem byte_spec (a : ByteArray) (i : Nat) :
    (byte a i).toBitVec = (Model.padded a i).toBitVec.setWidth 64 := by
  unfold byte Model.padded
  split
  next h => rw [getElem?_pos a.data i h]; rfl
  next h => rw [getElem?_neg a.data i h]; rfl

/-- Includes any partial word straddling the end of the input. -/
theorem word_spec (a : ByteArray) (offset : Nat) :
    (word a offset).toBitVec = Model.word (Model.padded a) offset := by
  have shift (x : UInt64) : (x <<< 8).toBitVec = x.toBitVec <<< 8 := rfl
  rw [← BitVec.setWidth_eq (Model.word _ _)]
  simp only [word, Nat.foldRev, UInt64.toBitVec_or, shift, byte_spec, Model.word,
    BitVec.setWidth_append_eq_shiftLeft_setWidth_or]

/-- The optimized three XORs equal XOR with all eight parameter words. -/
theorem initial_spec (p : Personalization) :
    (initial p).map UInt64.toBitVec = Model.initial p := by
  simp only [initial, Vector.map_set, UInt64.toBitVec_xor, word_spec]
  refine Vector.ext fun i hi => ?_
  simp only [Model.initial, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set, Vector.getElem_map]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Model.word, Model.parameterByte] <;> decide +kernel

theorem block_spec (msg : ByteArray) (i : Nat) :
    (block msg i).map UInt64.toBitVec = Model.block msg i := by
  refine Vector.ext fun j hj => ?_
  simp only [block, Model.block, Vector.getElem_map, Vector.getElem_ofFn, word_spec]

/-- Low/high UInt64 conversion agrees with the model's single 128-bit counter,
including carry out of the low word. -/
theorem counter (n : Nat) :
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec) = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 (n / 2^64) ++ BitVec.ofNat 64 n).toNat = _
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt n (by decide : 0 < 2^64)), Nat.shiftLeft_eq]
  omega

/-- Every step of an RFC-domain message uses the mathematical byte count,
without wrapping or counting padding. The transport limit is not needed. -/
theorem counter_exact (msg : ByteArray) (i : Nat) (bound : msg.size < 2^128) :
    let n := min msg.size (128 * (i + 1))
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec).toNat = n := by
  dsimp only
  rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) bound)]

theorem compression_spec (h : Vector UInt64 8) (m : Vector UInt64 16) (n : Nat) (last : Bool) :
    (compression h m n last).map UInt64.toBitVec =
      Compression.Spec.compress 12 (h.map UInt64.toBitVec) (m.map UInt64.toBitVec)
        (BitVec.ofNat 128 n) last := by
  rw [compression, Compression.compress_toBitVec, counter]

/-- The prefix excludes the final block. Each step here consumes 128 real
bytes, with the flag clear, even when the last block will also be full. -/
theorem fullBlocks_spec (p : Personalization) (msg : ByteArray) (k : Nat)
    (before : k ≤ (msg.size - 1) / 128) :
    (Nat.fold k (fun i _ => step msg ((msg.size - 1) / 128) i) (initial p)).map UInt64.toBitVec =
      Model.fullBlocks p msg k := by
  induction k with
  | zero => exact initial_spec p
  | succ k ih =>
    have count : 128 * (k + 1) < msg.size := by omega
    have flag : (k == (msg.size - 1) / 128) = false := by simp; omega
    rw [Nat.fold_succ, step, Nat.min_eq_right (Nat.le_of_lt count), flag, compression_spec,
      block_spec, ih (by omega), Model.fullBlocks]

/-- UInt64 shifts implement extraction of the selected octet, in raw order. -/
theorem output_spec (h : Vector UInt64 8) : output h = Model.output (h.map UInt64.toBitVec) := by
  have shift (x : UInt64) (n : Nat) (lt : n < 8) :
      (x >>> UInt64.ofNat (8 * n)).toBitVec = x.toBitVec >>> (8 * n) := by
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
    congr 1
    change (8 * n % 2^64) % 64 = 8 * n
    rw [Nat.mod_eq_of_lt (by omega : 8 * n < 2^64), Nat.mod_eq_of_lt (by omega : 8 * n < 64)]
  apply Subtype.ext
  apply ByteArray.ext
  apply Vector.toArray_inj.mpr
  refine Vector.ext fun i hi => ?_
  apply UInt8.toBitVec_inj.mp
  simp only [Vector.getElem_ofFn, Vector.getElem_map, UInt64.toBitVec_toUInt8,
    shift _ _ (Nat.mod_lt i (by decide : 0 < 8)), BitVec.setWidth_ushiftRight_eq_extractLsb,
    UInt8.toBitVec_ofBitVec]

end Exec

/-- The loop reserves exactly the last block in the model's ceiling division.
The last block has 1–128 real bytes unless the message is empty. -/
theorem final_block (n : Nat) :
    let k := (n - 1) / 128
    Model.blockCount n = k + 1 ∧ (n = 0 ∨ 128 * k < n) ∧ n ≤ 128 * (k + 1) := by
  unfold Model.blockCount
  omega

/-- Complete personalized BLAKE2b-256 refinement. This equality is total;
`Exec.counter_exact` gives non-wrapping counts on the RFC domain. -/
theorem hash_eq_model (p : Personalization) (msg : ByteArray) : hash p msg = Model.hash p msg := by
  obtain ⟨blocks, _, last⟩ := final_block msg.size
  unfold hash Model.hash
  simp only [blocks, Nat.add_sub_cancel, Nat.fold_succ, Exec.step, Nat.min_eq_left last,
    beq_self_eq_true, Exec.output_spec, Exec.compression_spec, Exec.block_spec]
  rw [Exec.fullBlocks_spec p msg _ (Nat.le_refl _)]

/-- The in-process UInt64 provider is truthful for the byte model. No claim
about external providers, their transport, or their resource limits. -/
theorem ideal_hash_truthful (requests : List Batch.Request) :
    Batch.Truthful Model.hash requests (Batch.ideal hash requests) := by
  rw [show hash = Model.hash from funext fun p => funext (hash_eq_model p)]
  exact Batch.ideal_truthful _ _

end Zcash.Primitives.Blake2b256
