module

public import Zcash.Primitives.Pallas.GroupHash.KernelBlakeExec

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open Blake2b KernelBlake

private theorem index16 (i : Nat) (hi : i < 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

private theorem pack_unpack (v : Vector UInt64 16) : (Work.unpack v).pack = v.map UInt64.toNat := by
  apply Vector.ext
  intro i hi
  rcases index16 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Vector.getElem_map] <;> rfl

private theorem schedule_unpack (m : Vector UInt64 16) (i : Nat) (hi : i < 10) :
    schedule (Work.unpack m) i = Work.unpack (Vector.ofFn fun j => m[SIGMA[i][j]]) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Work.unpack, Vector.getElem_ofFn] <;> rfl

private theorem forceNat_eq (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

private theorem rotrNat_eq (x n : UInt64) (h0 : 0 < n.toNat) (hn : n.toNat < 64) :
    rotrNat x.toNat n.toNat = (rotr x n).toNat := by
  have hs : n ≤ 64 := UInt64.le_iff_toNat_le.mpr (show n.toNat ≤ 64 by omega)
  simp only [rotrNat, rotr, UInt64.toNat_xor, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    UInt64.toNat_sub_of_le _ _ hs, show (64 : UInt64).toNat = 64 by rfl,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 64 - n.toNat < 64)]
  rfl

private def mixUInt (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x
  let d := rotr (d ^^^ a) 32
  let c := c + d
  let b := rotr (b ^^^ c) 24
  let a := a + b + y
  let d := rotr (d ^^^ a) 16
  let c := c + d
  let b := rotr (b ^^^ c) 63
  (a, b, c, d)

private theorem mixWords_eq (a b c d x y : UInt64) (k : Nat → Nat → Nat → Nat → α) :
    mixWords a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat k =
      let r := mixUInt a b c d x y
      k r.1.toNat r.2.1.toNat r.2.2.1.toNat r.2.2.2.toNat := by
  have h32 (x : UInt64) : rotrNat x.toNat 32 = (rotr x 32).toNat := rotrNat_eq x 32 (by decide) (by decide)
  have h24 (x : UInt64) : rotrNat x.toNat 24 = (rotr x 24).toNat := rotrNat_eq x 24 (by decide) (by decide)
  have h16 (x : UInt64) : rotrNat x.toNat 16 = (rotr x 16).toNat := rotrNat_eq x 16 (by decide) (by decide)
  have h63 (x : UInt64) : rotrNat x.toNat 63 = (rotr x 63).toNat := rotrNat_eq x 63 (by decide) (by decide)
  have hadd (a b : UInt64) : (a.toNat + b.toNat) % 2^64 = (a + b).toNat := (UInt64.toNat_add a b).symm
  have hadd3 (a b c : UInt64) : (a.toNat + b.toNat + c.toNat) % 2^64 = (a + b + c).toNat := by
    simp only [UInt64.toNat_add, Nat.mod_add_mod]
  have hxor (a b : UInt64) : Nat.xor a.toNat b.toNat = (a ^^^ b).toNat := (UInt64.toNat_xor a b).symm
  simp only [mixWords, mixUInt, forceNat_eq, hadd3, hxor, h32, hadd, h24, h16, h63]

-- The four indices in a protocol mix are distinct. Read the resulting word
-- directly, rather than normalizing all eight vector writes for every caller.
private theorem getElem_mix (v : Vector UInt64 16) (a b c d : Fin 16) (x y : UInt64)
    (j : Nat) (hj : j < 16) (ab : a.val ≠ b.val) (ac : a.val ≠ c.val) (ad : a.val ≠ d.val)
    (bc : b.val ≠ c.val) (bd : b.val ≠ d.val) (cd : c.val ≠ d.val) :
    (mix v a b c d x y)[j] =
      let r := mixUInt v[a] v[b] v[c] v[d] x y
      if a.val = j then r.1 else if b.val = j then r.2.1
      else if c.val = j then r.2.2.1 else if d.val = j then r.2.2.2 else v[j] := by
  by_cases ha : a.val = j
  rotate_left
  by_cases hb : b.val = j
  rotate_left
  by_cases hc : c.val = j
  rotate_left
  by_cases hd : d.val = j
  all_goals
    try subst j
    simp only [mix, mixUInt, Fin.getElem_fin, Vector.getElem_set, *,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, ↓reduceIte]

private abbrev ix (i : Nat) (hi : i < 16 := by decide) : Fin 16 := ⟨i, hi⟩

private theorem getElem_mix_nat (v : Vector UInt64 16) (a b c d : Nat)
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (x y : UInt64) (j : Nat) (hj : j < 16) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (mix v (ix a ha) (ix b hb) (ix c hc) (ix d hd) x y)[j] =
      let r := mixUInt v[a] v[b] v[c] v[d] x y
      if a = j then r.1 else if b = j then r.2.1
      else if c = j then r.2.2.1 else if d = j then r.2.2.2 else v[j] :=
  getElem_mix v (ix a ha) (ix b hb) (ix c hc) (ix d hd) x y j hj ab ac ad bc bd cd

private def columnsUInt (s v : Vector UInt64 16) : Vector UInt64 16 :=
  let v := mix v (ix 0) (ix 4) (ix 8)  (ix 12) s[0] s[1]
  let v := mix v (ix 1) (ix 5) (ix 9)  (ix 13) s[2] s[3]
  let v := mix v (ix 2) (ix 6) (ix 10) (ix 14) s[4] s[5]
  mix v (ix 3) (ix 7) (ix 11) (ix 15) s[6] s[7]

private def diagonalsUInt (s v : Vector UInt64 16) : Vector UInt64 16 :=
  let v := mix v (ix 0) (ix 5) (ix 10) (ix 15) s[8]  s[9]
  let v := mix v (ix 1) (ix 6) (ix 11) (ix 12) s[10] s[11]
  let v := mix v (ix 2) (ix 7) (ix 8)  (ix 13) s[12] s[13]
  mix v (ix 3) (ix 4) (ix 9) (ix 14) s[14] s[15]

private theorem columns_eq (s v : Vector UInt64 16) :
    columns (Work.unpack s) (Work.unpack v) = Work.unpack (columnsUInt s v) := by
  simp only [columns, Work.unpack, mixWords_eq, Work.mk.injEq]
  simp (disch := decide) only [columnsUInt, getElem_mix_nat, Nat.reduceEqDiff, ↓reduceIte, and_self]

private theorem diagonals_eq (s v : Vector UInt64 16) :
    diagonals (Work.unpack s) (Work.unpack v) = Work.unpack (diagonalsUInt s v) := by
  simp only [diagonals, Work.unpack, mixWords_eq, Work.mk.injEq]
  simp (disch := decide) only [diagonalsUInt, getElem_mix_nat, Nat.reduceEqDiff, ↓reduceIte, and_self]

private theorem roundWords_eq (m v : Vector UInt64 16) (i : Nat) :
    roundWords (Work.unpack m) i (Work.unpack v) = Work.unpack (Blake2b.round m i v) := by
  simp only [roundWords, schedule_unpack _ _ (Nat.mod_lt _ (by decide)), columns_eq, diagonals_eq]
  simp only [Blake2b.round, columnsUInt, diagonalsUInt, Vector.getElem_ofFn]
  rfl

private theorem roundsWords_eq (m : Vector UInt64 16) (start count : Nat) (v : Vector UInt64 16) :
    roundsWords (Work.unpack m) start count (Work.unpack v) =
      Work.unpack (roundsFrom m start count v) := by
  induction count generalizing start v with
  | zero => rfl
  | succ n ih => simp only [roundsWords, roundsFrom, roundWords_eq, ih]

private theorem compressWords_eq (h : Vector UInt64 8) (m : Vector UInt64 16) (t0 t1 : UInt64)
    (f : Bool) : compressWords h (Work.unpack m) t0 t1 f = compress 12 h m t0 t1 f := by
  have hxor (a b c : UInt64) : UInt64.ofNat (Nat.xor (Nat.xor a.toNat b.toNat) c.toNat) =
      a ^^^ b ^^^ c := by
    rw [show Nat.xor (Nat.xor a.toNat b.toNat) c.toNat = (a ^^^ b ^^^ c).toNat by
      simp only [UInt64.toNat_xor]; rfl, UInt64.ofNat_toNat]
  apply Vector.ext
  intro i hi
  simp only [compressWords, compress, roundsWords_eq, pack_unpack, Vector.getElem_ofFn,
    Fin.getElem_fin, Vector.getElem_map, hxor]

private theorem listByte_drop (msg : ByteArray) (offset i : Nat) :
    listByte (msg.data.toList.drop offset) i = paddedByte msg (offset + i) := by
  unfold listByte paddedByte
  rw [List.getElem?_drop, Array.getElem?_toList]
  split
  · rename_i h
    have h' : offset + i < msg.data.size := h
    simp only [Array.getElem?_eq_getElem h', Option.getD_some]
    rfl
  · rename_i h
    have h' : msg.data.size ≤ offset + i := Nat.le_of_not_gt h
    simp [Array.getElem?_eq_none h']

private theorem wordNat_eq (bs : List UInt8) : wordNat bs = (wordLE (listByte bs) 0).toNat := by
  have hbyte (x : UInt8) : (UInt64.ofNat x.toNat).toNat = x.toNat :=
    UInt64.toNat_ofNat_of_lt' (by change x.toNat < 2^64; have := x.toNat_lt; omega)
  simp only [wordNat, wordLE, List.range, List.range.loop, List.foldl, Nat.zero_add,
    UInt64.toNat_or, UInt64.toNat_shiftLeft, hbyte, UInt64.toNat_ofNat', Nat.reduceMul,
    Nat.reducePow, Nat.reduceMod, UInt64.toNat_zero, Nat.zero_or] <;> rfl

private theorem wordNat_drop (msg : ByteArray) (offset : Nat) :
    wordNat (msg.data.toList.drop offset) = (wordLE (paddedByte msg) offset).toNat := by
  rw [wordNat_eq, funext (listByte_drop msg offset)]
  simp only [wordLE, Nat.zero_add]

private theorem loadBlock_eq (msg : ByteArray) (offset : Nat) :
    loadBlock (msg.data.toList.drop offset) = Work.unpack (blockWords msg offset) := by
  simp only [loadBlock, Work.unpack, blockWords, Vector.getElem_ofFn, List.drop_drop,
    wordNat_drop, Nat.reduceMul, Nat.add_zero]

private theorem prefixWords_eq (msg : ByteArray) (start count : Nat) (h : Vector UInt64 8) :
    prefixWords start count (msg.data.toList.drop (start * 128)) h =
      (compressPrefixFrom msg start count h, msg.data.toList.drop ((start + count) * 128)) := by
  induction count generalizing start h with
  | zero => simp only [prefixWords, compressPrefixFrom, Nat.add_zero]
  | succ n ih =>
    simp only [prefixWords, compressPrefixFrom, loadBlock_eq, compressWords_eq, List.drop_drop,
      show start * 128 + 128 = (start + 1) * 128 by omega, ih]
    congr 2
    omega

theorem kernelHash_eq (msg : ByteArray) : kernelHash msg = Blake2b512.unpersonalized msg := by
  have hp := prefixWords_eq msg 0 ((msg.size - 1) / 128)
    (initialState 64 (toVector Blake2b512.zeroPersonalization))
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hp
  simp only [kernelHash, Blake2b512.unpersonalized, Blake2b512.hash, hash512, finalState,
    compressPrefix, hp, loadBlock_eq, compressWords_eq]

end Zcash.Primitives.Pallas.GroupHash
