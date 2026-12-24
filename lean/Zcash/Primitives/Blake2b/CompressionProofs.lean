module

public import Zcash.Primitives.Blake2b.Compression
public import Zcash.Primitives.Blake2b.CompressionModel

/- Adapted from endophysics/EthLib 9ced3fcf25487425bc74e0e9d62fa59829b3f5a1 (CC0-1.0).
   See ../Blake2b256/Compression/LICENSE-CC0. -/

@[expose] public section

namespace Zcash.Primitives.Blake2b

/-- Running `a + b` rounds is running `a` rounds, then the `b` rounds after them. -/
theorem roundsFrom_add (m v : Vector UInt64 16) (start a b : Nat) :
    roundsFrom m start (a + b) v = roundsFrom m (start + a) b (roundsFrom m start a v) := by
  induction a generalizing start v with
  | zero => simp [roundsFrom]
  | succ a ih =>
    -- Peel the first round off both sides, then apply the induction hypothesis.
    rw [Nat.add_right_comm, roundsFrom, ih, roundsFrom]
    congr 1
    omega

/-! ## The rotation -/

/-- The rotation is the right rotation of the 64-bit word by `n` bits, for `0 < n < 64`.

The RFC writes the rotation as a shift right by `n` and a shift left by `64 - n`. -/
theorem rotr_toBitVec (x n : UInt64) (h0 : 0 < n.toNat) (h64 : n.toNat < 64) :
    (rotr x n).toBitVec = x.toBitVec.rotateRight n.toNat := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  unfold rotr
  -- The left shift wraps modulo `2^64`, so its distance is `64 - n` bits.
  simp [hi, Nat.mod_eq_of_lt h64,
    show (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat by omega]
  by_cases hlt : i < 64 - n.toNat
  · simp [hlt, BitVec.getLsbD_eq_getElem, (by omega : n.toNat + i < 64)]
  · simp [hlt, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ n.toNat + i)]

/-! ## Agreement with the model -/

/-- An entry of a work vector, as a bit vector, is that entry of the vector read as bit vectors. -/
private theorem toBitVec_getElem (v : Vector UInt64 16) (i : Nat) (hi : i < 16) :
    v[i].toBitVec = (v.map UInt64.toBitVec)[i] :=
  (Vector.getElem_map _ _).symm

/-- G, read word by word as 64-bit vectors, is the G of the model. -/
theorem mix_toBitVec (v : Vector UInt64 16) (a b c d : Fin 16) (x y : UInt64) :
    (mix v a b c d x y).map UInt64.toBitVec =
      Spec.mix (v.map UInt64.toBitVec) a b c d x.toBitVec y.toBitVec := by
  have r32 (z : UInt64) : (rotr z 32).toBitVec = z.toBitVec.rotateRight 32 :=
    rotr_toBitVec z 32 (by decide) (by decide)
  have r24 (z : UInt64) : (rotr z 24).toBitVec = z.toBitVec.rotateRight 24 :=
    rotr_toBitVec z 24 (by decide) (by decide)
  have r16 (z : UInt64) : (rotr z 16).toBitVec = z.toBitVec.rotateRight 16 :=
    rotr_toBitVec z 16 (by decide) (by decide)
  have r63 (z : UInt64) : (rotr z 63).toBitVec = z.toBitVec.rotateRight 63 :=
    rotr_toBitVec z 63 (by decide) (by decide)
  simp only [mix, Spec.mix, Fin.getElem_fin, UInt64.toBitVec_add, UInt64.toBitVec_xor,
    r32, r24, r16, r63, toBitVec_getElem, Vector.map_set]

/-- Round `i`, read word by word as 64-bit vectors, is round `i` of the model. -/
theorem round_toBitVec (m v : Vector UInt64 16) (i : Nat) :
    (round m i v).map UInt64.toBitVec =
      Spec.round (m.map UInt64.toBitVec) i (v.map UInt64.toBitVec) := by
  simp only [round, Spec.round, mix_toBitVec, Fin.getElem_fin, Vector.getElem_map]

/-- The first `n` rounds, read as 64-bit vectors, are the first `n` rounds of the model. -/
theorem roundsFrom_zero_toBitVec (m v : Vector UInt64 16) (n : Nat) :
    (roundsFrom m 0 n v).map UInt64.toBitVec =
      Spec.rounds (m.map UInt64.toBitVec) (v.map UInt64.toBitVec) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Round `n` comes after the first `n` rounds.
    rw [roundsFrom_add, Nat.zero_add, roundsFrom, roundsFrom, round_toBitVec, ih, Spec.rounds]

/-- The low and high halves of a 128-bit vector made of two 64-bit vectors. -/
private theorem append_halves (hi lo : BitVec 64) :
    (hi ++ lo).setWidth 64 = lo ∧ ((hi ++ lo) >>> 64).setWidth 64 = hi := by
  refine ⟨BitVec.setWidth_append_eq_right, BitVec.eq_of_getLsbD_eq fun i hi64 => ?_⟩
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi64]
  simp

/-- F, read word by word as 64-bit vectors, is the F of the model.

The counter of the model is the 128-bit vector whose high word is `t1` and whose low word is `t0`.

This holds for every round count, state, message block, counter and flag. -/
theorem compress_toBitVec (r : Nat) (h : Vector UInt64 8) (m : Vector UInt64 16) (t0 t1 : UInt64)
    (f : Bool) :
    (compress r h m t0 t1 f).map UInt64.toBitVec =
      Spec.compress r (h.map UInt64.toBitVec) (m.map UInt64.toBitVec)
        (t1.toBitVec ++ t0.toBitVec) f := by
  obtain ⟨hlo, hhi⟩ := append_halves t1.toBitVec t0.toBitVec
  have hinv (z : UInt64) : (z ^^^ 0xFFFFFFFFFFFFFFFF).toBitVec = ~~~z.toBitVec := by
    rw [UInt64.toBitVec_xor, show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 by
      decide, BitVec.xor_allOnes]
  cases f <;>
  · refine Vector.ext fun i hi => ?_
    simp only [compress, Spec.compress, Vector.getElem_map, Vector.getElem_ofFn, ↓reduceIte,
      Bool.false_eq_true]
    simp only [Fin.getElem_fin, UInt64.toBitVec_xor, toBitVec_getElem, roundsFrom_zero_toBitVec,
      Vector.map_set, Vector.map_append, Vector.getElem_map, hinv, hlo, hhi]

end Zcash.Primitives.Blake2b
