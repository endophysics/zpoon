module

import Tests.Blake2b256Reference
import Zcash.Primitives.Blake2b256.Proofs

/-! This comparison deliberately lives outside both provider closures. The reference
uses its original constant tables, concatenation, right padding and one-piece counter. -/
namespace Tests.PreMigration

open Zcash.Primitives.Blake2b256 (Personalization)
open Zcash.Primitives.Blake2b (ofVector toVector)
open EthLib.Cryptography.Hash.Blake2b
open EthLib.Cryptography.Hash.Blake2b.Spec (Word)

private theorem reverseOr (a b c d e f g h : Word) :
    h ||| (g ||| (f ||| (e ||| (d ||| (c ||| (b ||| a)))))) =
      a ||| (b ||| (c ||| (d ||| (e ||| (f ||| (g ||| h)))))) := by
  rw [BitVec.or_comm h, BitVec.or_comm g, BitVec.or_comm f, BitVec.or_comm e,
    BitVec.or_comm d, BitVec.or_comm c, BitVec.or_comm b]
  simp only [BitVec.or_assoc]

private theorem word_eq (get : Nat → UInt8) (offset : Nat) :
    Spec.word get offset = Model.word get offset := by
  rw [← BitVec.setWidth_eq (Model.word _ _)]
  have widen (x : UInt8) : BitVec.ofNat 64 x.toNat = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  simp only [Model.word, BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [Spec.word, List.range, List.range.loop, List.foldl, widen,
    BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.reduceMul, Nat.reduceAdd,
    BitVec.shiftLeft_zero]
  rw [show ∀ x : Word, (0 : Word) ||| x = x from fun _ => BitVec.zero_or]
  simp only [BitVec.or_assoc]
  exact reverseOr _ _ _ _ _ _ _ _

private theorem byte_eq (a : ByteArray) : Spec.byte a = Model.padded a := by
  funext i
  unfold Spec.byte Model.padded
  split
  next h => rw [getElem?_pos a.data i h]; rfl
  next h => rw [getElem?_neg a.data i h]; rfl

private theorem parameter_eq (p : Personalization) :
    Spec.parameterByte 32 (toVector p) = Model.parameterByte p := by
  funext i
  have size : p.val.data.size = 16 := p.property
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i + 4 =>
    simp only [Spec.parameterByte, Model.parameterByte, Model.padded]
    repeat' first | omega | split
    all_goals first | rfl | rw [getElem?_pos _ _ (by omega)]; rfl | rw [getElem?_neg _ _ (by omega)]; rfl

private theorem initial_eq (p : Personalization) :
    Spec.initialState 32 (toVector p) = Model.initial p := by
  simp only [Spec.initialState, parameter_eq, word_eq, Model.initial]
  rfl

private theorem block_eq (msg : ByteArray) (k : Nat) : Spec.block msg (k * 128) = Model.block msg k := by
  simp only [Spec.block, Model.block, byte_eq, word_eq, Nat.mul_comm k 128]

private theorem round_eq : Spec.round = Compression.Spec.round := by
  have mix_eq : Spec.mix = Compression.Spec.mix := rfl
  have schedule : SIGMA = Compression.SIGMA := rfl
  funext m i v
  simp only [Spec.round, Compression.Spec.round, mix_eq, schedule]

private theorem rounds_eq (m v : Vector Word 16) (n : Nat) :
    Spec.rounds m v n = Compression.Spec.rounds m v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Spec.rounds, Compression.Spec.rounds, ih, round_eq]

private theorem compress_eq (r : Nat) (h : Vector Word 8) (m : Vector Word 16)
    (t : BitVec 128) (f : Bool) :
    Spec.compress r h m t f = Compression.Spec.compress r h m t f := by
  simp only [Spec.compress, Compression.Spec.compress, rounds_eq]
  rfl

private theorem prefix_eq (p : Personalization) (msg : ByteArray) (k : Nat) :
    Spec.prefixState msg (Spec.initialState 32 (toVector p)) k = Model.fullBlocks p msg k := by
  induction k with
  | zero => exact initial_eq p
  | succ k ih =>
    rw [Spec.prefixState, Model.fullBlocks, ih, block_eq, compress_eq, Nat.mul_comm (k + 1) 128]

private theorem output_eq (h : Vector Word 8) :
    ofVector (Spec.serialize 32 (by decide) h) = Model.output h := by
  apply Subtype.ext
  apply ByteArray.ext
  apply Vector.toArray_inj.mpr
  refine Vector.ext fun i hi => ?_
  apply UInt8.toNat_inj.mp
  simp [Spec.serialize, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The selected executable agrees with the pre-migration model at every exact
personalization and message. There is deliberately no bound on `msg.size`. -/
theorem hash_preserved (p : Personalization) (msg : ByteArray) :
    Zcash.Primitives.Blake2b256.hash p msg = Model.hash p msg := by
  rw [Zcash.Primitives.Blake2b256.hash_eq_model]
  unfold Zcash.Primitives.Blake2b256.Model.hash Spec.hash256 Spec.digestState Model.hash
  simp only [output_eq, prefix_eq, block_eq, compress_eq]
  rfl

end Tests.PreMigration
