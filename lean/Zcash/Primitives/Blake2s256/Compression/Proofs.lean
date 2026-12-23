module

public import Zcash.Primitives.Blake2s256.Compression.Spec
public import Zcash.Primitives.Blake2s256.Compression.Exec

@[expose] public section

/- Adapted for BLAKE2s from ethereum/EthLib c91b04a0b688c48d4f01601b1bf62c2bc9a9f896 (CC0-1.0).
EthLib/Cryptography/Proofs/Hash/Blake2b.lean. Only the compression correspondence and its dependencies. -/

namespace Zcash.Primitives.Blake2s256.Compression

theorem roundsFrom_add (m v : Vector UInt32 16) (start a b : Nat) :
    roundsFrom m start (a + b) v = roundsFrom m (start + a) b (roundsFrom m start a v) := by
  induction a generalizing start v with
  | zero => simp [roundsFrom]
  | succ a ih =>
    -- Peel the first round off both sides, then apply the induction hypothesis.
    rw [Nat.add_right_comm, roundsFrom, ih, roundsFrom]
    congr 1
    omega

/-! ## The rotation -/

/-- The rotation is the right rotation of the 32-bit word by `n` bits, for `0 < n < 32`.

The RFC writes the rotation as a shift right by `n` and a shift left by `32 - n`. -/
theorem rotr_toBitVec (x n : UInt32) (h0 : 0 < n.toNat) (h64 : n.toNat < 32) :
    (rotr x n).toBitVec = x.toBitVec.rotateRight n.toNat := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  unfold rotr
  -- The left shift wraps modulo `2^32`, so its distance is `32 - n` bits.
  simp [hi, Nat.mod_eq_of_lt h64,
    show (4294967296 - n.toNat) % 32 = 32 - n.toNat by omega]
  by_cases hlt : i < 32 - n.toNat
  · simp [hlt, BitVec.getLsbD_eq_getElem, (by omega : n.toNat + i < 32)]
  · simp [hlt, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ n.toNat + i)]

/-- An entry of a work vector, as a bit vector, is that entry of the vector read as bit vectors. -/
private theorem toBitVec_getElem (v : Vector UInt32 16) (i : Nat) (hi : i < 16) :
    v[i].toBitVec = (v.map UInt32.toBitVec)[i] :=
  (Vector.getElem_map _ _).symm

/-- G, read word by word as 32-bit vectors, is the G of the model. -/
theorem mix_toBitVec (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) :
    (mix v a b c d x y).map UInt32.toBitVec =
      Spec.mix (v.map UInt32.toBitVec) a b c d x.toBitVec y.toBitVec := by
  have r16 (z : UInt32) : (rotr z 16).toBitVec = z.toBitVec.rotateRight 16 :=
    rotr_toBitVec z 16 (by decide) (by decide)
  have r12 (z : UInt32) : (rotr z 12).toBitVec = z.toBitVec.rotateRight 12 :=
    rotr_toBitVec z 12 (by decide) (by decide)
  have r8 (z : UInt32) : (rotr z 8).toBitVec = z.toBitVec.rotateRight 8 :=
    rotr_toBitVec z 8 (by decide) (by decide)
  have r7 (z : UInt32) : (rotr z 7).toBitVec = z.toBitVec.rotateRight 7 :=
    rotr_toBitVec z 7 (by decide) (by decide)
  simp only [mix, Spec.mix, Fin.getElem_fin, UInt32.toBitVec_add, UInt32.toBitVec_xor,
    r16, r12, r8, r7, toBitVec_getElem, Vector.map_set]

/-- Round `i`, read word by word as 32-bit vectors, is round `i` of the model. -/
theorem round_toBitVec (m v : Vector UInt32 16) (i : Nat) :
    (round m i v).map UInt32.toBitVec =
      Spec.round (m.map UInt32.toBitVec) i (v.map UInt32.toBitVec) := by
  simp only [round, Spec.round, mix_toBitVec, Fin.getElem_fin, Vector.getElem_map]

/-- The first `n` rounds, read as 32-bit vectors, are the first `n` rounds of the model. -/
theorem roundsFrom_zero_toBitVec (m v : Vector UInt32 16) (n : Nat) :
    (roundsFrom m 0 n v).map UInt32.toBitVec =
      Spec.rounds (m.map UInt32.toBitVec) (v.map UInt32.toBitVec) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Round `n` comes after the first `n` rounds.
    rw [roundsFrom_add, Nat.zero_add, roundsFrom, roundsFrom, round_toBitVec, ih, Spec.rounds]

/-- The low and high halves of a 64-bit vector made of two 32-bit vectors. -/
private theorem append_halves (hi lo : BitVec 32) :
    (hi ++ lo).setWidth 32 = lo ∧ ((hi ++ lo) >>> 32).setWidth 32 = hi := by
  refine ⟨BitVec.setWidth_append_eq_right, BitVec.eq_of_getLsbD_eq fun i hi64 => ?_⟩
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi64]
  simp

/-- F, read word by word as 32-bit vectors, is the F of the model.

The counter of the model is the 64-bit vector whose high word is `t1` and whose low word is `t0`.

This holds for every round count, state, message block, counter and flag. -/
theorem compress_toBitVec (r : Nat) (h : Vector UInt32 8) (m : Vector UInt32 16) (t0 t1 : UInt32)
    (f : Bool) :
    (compress r h m t0 t1 f).map UInt32.toBitVec =
      Spec.compress r (h.map UInt32.toBitVec) (m.map UInt32.toBitVec)
        (t1.toBitVec ++ t0.toBitVec) f := by
  obtain ⟨hlo, hhi⟩ := append_halves t1.toBitVec t0.toBitVec
  have hinv (z : UInt32) : (z ^^^ 0xFFFFFFFF).toBitVec = ~~~z.toBitVec := by
    rw [UInt32.toBitVec_xor, show (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 by
      decide, BitVec.xor_allOnes]
  cases f <;>
  · refine Vector.ext fun i hi => ?_
    simp only [compress, Spec.compress, Vector.getElem_map, Vector.getElem_ofFn, ↓reduceIte,
      Bool.false_eq_true]
    simp only [Fin.getElem_fin, UInt32.toBitVec_xor, toBitVec_getElem, roundsFrom_zero_toBitVec,
      Vector.map_set, Vector.map_append, Vector.getElem_map, hinv, hlo, hhi]

end Zcash.Primitives.Blake2s256.Compression
