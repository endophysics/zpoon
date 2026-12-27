module

public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Base
public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Model

/- Derived from ethereum/EthLib at f021f6b15d5730de7215e78652f6000f2efa8d66 (CC0-1.0).
   Source slices: Base/Proofs/{Bytes,ByteList,ByteOrder,Word32,List}.lean and Cryptography/Proofs/Octets.lean.
   See LICENSE-CC0 in this directory. -/

public section

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Base

/-- A fixed-size object serializes to exactly its own length. -/
@[simp] theorem size_bytesOfVector {n : Nat} (v : Vector UInt8 n) :
    (bytesOfVector v).size = n := v.size_toArray

/-- A byte of the buffer is the byte of its array, or zero past its end. -/
theorem byteAtOrZero_eq_getD (data : ByteArray) (i : Nat) : byteAtOrZero data i = data.data.getD i 0 := by
  unfold byteAtOrZero
  split
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, ByteArray.getElem_eq_getElem_data,
      Array.getElem?_eq_getElem (by simpa [← ByteArray.size_data] using h)]
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none
      (by simpa [← ByteArray.size_data] using Nat.le_of_not_lt h)]

/-- Byte `i < n` of the buffer that holds `n` bytes is byte `i` of them. -/
theorem byteAtOrZero_bytesOfVector {n : Nat} (v : Vector UInt8 n) {i : Nat} (h : i < n) :
    byteAtOrZero (bytesOfVector v) i = v[i] := by
  simp [byteAtOrZero_eq_getD, bytesOfVector, Array.getD_eq_getD_getElem?, h]

/-- A byte within the buffer reads as itself. -/
theorem byteAtOrZero_of_lt {data : ByteArray} {i : Nat} (h : i < data.size) :
    byteAtOrZero data i = data[i] := by
  simp [byteAtOrZero, h]

/-- Past the end of the buffer every byte reads as zero. -/
theorem byteAtOrZero_of_size_le {data : ByteArray} {i : Nat} (h : data.size ≤ i) :
    byteAtOrZero data i = 0 := by
  simp [byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- A byte of two strings joined is a byte of the first, or of the second past its end. -/
theorem byteAtOrZero_append (a b : ByteArray) (i : Nat) :
    byteAtOrZero (a ++ b) i = if i < a.size then byteAtOrZero a i else byteAtOrZero b (i - a.size) := by
  have hs := @ByteArray.size_append a b
  unfold byteAtOrZero
  by_cases ha : i < a.size
  · rw [ite_eq_left ha, dite_eq_left ha, dite_eq_left (show i < (a ++ b).size by omega),
      ByteArray.getElem_append_left ha]
  · rw [ite_eq_right ha]
    by_cases hb : i - a.size < b.size
    · rw [dite_eq_left hb, dite_eq_left (show i < (a ++ b).size by omega),
        ByteArray.getElem_append_right (Nat.le_of_not_lt ha)]
    · rw [dite_eq_right hb, dite_eq_right (show ¬i < (a ++ b).size by omega)]

/-- Two strings of one size are equal when they agree on every byte. -/
theorem eq_of_byteAtOrZero {a b : ByteArray} (size : a.size = b.size)
    (bytes : ∀ i, byteAtOrZero a i = byteAtOrZero b i) : a = b := by
  apply ByteArray.ext
  apply Array.ext size
  intro i ha hb
  have h := bytes i
  unfold byteAtOrZero at h
  rw [dite_eq_left (show i < a.size from ha), dite_eq_left (show i < b.size from hb)] at h
  exact h

/-- Writing one byte of a buffer changes that byte and no other. -/
theorem byteAtOrZero_set {acc : ByteArray} {i : Nat} (h : i < acc.size) (v : UInt8) (j : Nat) :
    byteAtOrZero (acc.set i v h) j = if j = i then v else byteAtOrZero acc j := by
  have hs : (acc.set i v h).size = acc.size := by
    simp only [ByteArray.set, ByteArray.size, Array.size_set]
  unfold byteAtOrZero
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl, dite_eq_left (show j < (acc.set j v h).size by omega)]
    simp [ByteArray.set, ByteArray.getElem_eq_getElem_data]
  · rw [ite_eq_right hj]
    by_cases hlt : j < acc.size
    · rw [dite_eq_left (show j < (acc.set i v h).size by omega), dite_eq_left hlt]
      simp [ByteArray.set, ByteArray.getElem_eq_getElem_data, Array.getElem_set, Ne.symm hj]
    · rw [dite_eq_right (show ¬j < (acc.set i v h).size by omega), dite_eq_right hlt]

/-- A byte of the exclusive or is the exclusive or of both bytes, or zero past the first string. -/
theorem byteAtOrZero_xorByteArray (a b : ByteArray) (j : Nat) :
    byteAtOrZero (xorByteArray a b) j = if j < a.size then byteAtOrZero a j ^^^ byteAtOrZero b j else 0 := by
  -- From index `i` on, the loop XORs each byte of the buffer with the byte of `b`.
  suffices ∀ i acc, byteAtOrZero (xorByteArray.go b i acc) j =
      if i ≤ j ∧ j < acc.size then byteAtOrZero acc j ^^^ byteAtOrZero b j else byteAtOrZero acc j by
    rw [xorByteArray, this 0 a]
    by_cases hj : j < a.size
    · simp [hj]
    · simp [hj, byteAtOrZero_of_size_le (Nat.le_of_not_lt hj)]
  intro i acc
  induction i, acc using xorByteArray.go.induct b with
  | case1 i acc h ih =>
    rw [xorByteArray.go, dite_eq_left h, ih, byteAtOrZero_set h]
    have hs : (acc.set i (acc[i] ^^^ byteAtOrZero b i) h).size = acc.size := by
      simp only [ByteArray.set, ByteArray.size, Array.size_set]
    rw [hs]
    by_cases hji : j = i
    · subst hji
      have hacc : acc[j] = byteAtOrZero acc j := by unfold byteAtOrZero; rw [dite_eq_left h]
      simp [hacc, h, show ¬(j + 1 ≤ j) by omega]
    · by_cases hle : i + 1 ≤ j ∧ j < acc.size
      · simp [hji, hle, show i ≤ j by omega]
      · have : ¬(i ≤ j ∧ j < acc.size) := by omega
        simp [hji, hle, this]
  | case2 i acc h =>
    rw [xorByteArray.go, dite_eq_right h]
    have : ¬(i ≤ j ∧ j < acc.size) := by omega
    simp [this]

/-- Applying the same string twice gives back the first string. -/
@[simp] theorem xorByteArray_xorByteArray_cancel_right (a b : ByteArray) :
    xorByteArray (xorByteArray a b) b = a := by
  apply eq_of_byteAtOrZero (by rw [xorByteArray_size, xorByteArray_size])
  intro j
  rw [byteAtOrZero_xorByteArray, byteAtOrZero_xorByteArray, xorByteArray_size]
  by_cases hj : j < a.size
  · simp [hj, UInt8.xor_assoc]
  · simp [hj, byteAtOrZero_of_size_le (Nat.le_of_not_lt hj)]

/-- Bytes built from an array have the size of that array. -/
@[simp] theorem byteArray_size_mk (a : Array UInt8) : (ByteArray.mk a).size = a.size := rfl

/-- A read of bytes built from an array is the read of that array. -/
@[simp] theorem byteArray_getElem_mk (a : Array UInt8) (i : Nat)
    (inside : i < (ByteArray.mk a).size) :
    (ByteArray.mk a)[i] = a[i]'inside :=
  rfl

/-- Bytes built from an empty array are the empty bytes. -/
@[simp] theorem byteArray_mk_empty : ByteArray.mk #[] = .empty := rfl

/-- Joining bytes built from two arrays gives the bytes built from the joined arrays. -/
@[simp] theorem byteArray_mk_append_mk (a b : Array UInt8) :
    ByteArray.mk a ++ ByteArray.mk b = ByteArray.mk (a ++ b) :=
  ByteArray.ext ByteArray.data_append

/-- A slice of bytes built from an array is built from the same slice of that array. -/
@[simp] theorem byteArray_mk_extract (a : Array UInt8) (start stop : Nat) :
    (ByteArray.mk a).extract start stop = ByteArray.mk (a.extract start stop) :=
  ByteArray.ext ByteArray.data_extract

-- The two slices below are cases of lemmas of Lean core, in a form that `simp` can use.

/-- The slice of a join that covers its first part is that part. -/
@[simp] theorem byteArray_extract_append_size (a b : ByteArray) : (a ++ b).extract 0 a.size = a :=
  ByteArray.extract_append_eq_left rfl

/-- Two byte arrays with the same list of bytes are equal. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- The bytes of a slice are the bytes after its start, up to its end. -/
theorem extract_toList_eq_take_drop (b : ByteArray) (x y : Nat) :
    (b.extract x y).data.toList = (b.data.toList.drop x).take (y - x) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- One piece of `k` items for each item of a list, joined, has `k` times as many items. -/
theorem length_flatMap_eq_mul {α β : Type} {f : α → List β} {k : Nat} :
    ∀ {xs : List α}, (∀ a ∈ xs, (f a).length = k) → (xs.flatMap f).length = k * xs.length
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.flatMap_cons, List.length_append, each x List.mem_cons_self,
      length_flatMap_eq_mul fun a member => each a (List.mem_cons_of_mem x member),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- For `j < k`, item `k * i + j` of pieces of `k` items each, joined, is item `j` of piece `i`.

Past the last piece, both reads are absent. -/
theorem getElem?_flatMap_mul_add {α β : Type} {f : α → List β} {k j : Nat} (inside : j < k) :
    ∀ {xs : List α}, (∀ a ∈ xs, (f a).length = k) →
      ∀ i, (xs.flatMap f)[k * i + j]? = xs[i]?.bind fun a => (f a)[j]?
  | [], _, _ => by simp
  | x :: xs, each, 0 => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [each x List.mem_cons_self]; exact inside)]
    rfl
  | x :: xs, each, i + 1 => by
    rw [List.flatMap_cons, show k * (i + 1) + j = (f x).length + (k * i + j) by
        rw [each x List.mem_cons_self, Nat.mul_succ]; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      getElem?_flatMap_mul_add inside (fun a member => each a (List.mem_cons_of_mem x member)) i]
    rfl

/-- An OR with a multiple of `2 ^ k` adds it, when the other number is below `2 ^ k`. -/
private theorem or_mul_two_pow {a : Nat} (b k : Nat) (h : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

/-- Four bytes `b0, b1, b2, b3`, least significant first, read as a word.

Its value is `b0 + 256 b1 + 256^2 b2 + 256^3 b3`. -/
theorem toNat_uint32OfBytes (b0 b1 b2 b3 : UInt8) :
    (uint32OfBytes b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat + 256 ^ 3 * b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [uint32OfBytes, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.shiftLeft_eq, show UInt32.toNat 8 % 32 = 8 from rfl,
    show UInt32.toNat 16 % 32 = 16 from rfl, show UInt32.toNat 24 % 32 = 24 from rfl]
  -- The four bytes fill disjoint bits, so each OR is a sum.
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    or_mul_two_pow (a := b0.toNat) _ 8 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8) _ 16 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) _ 24 (by omega)]
  omega

/-- A word rolled left by `s` below 32: its low `32 - s` bits move up, its top `s` bits down. -/
theorem toNat_rotl32 (x s : UInt32) (h32 : s.toNat < 32) :
    (rotl32 x s).toNat = x.toNat * 2 ^ s.toNat % 2 ^ 32 + x.toNat / 2 ^ (32 - s.toNat) := by
  have hx := x.toNat_lt
  -- A roll by 0 shifts by 0 both ways, since `32 - 0` wraps to 0.
  by_cases h0 : s.toNat = 0
  · have : s = 0 := UInt32.toNat_inj.mp (by simpa using h0)
    subst this
    simp [rotl32]
    omega
  have hs : (32 - s).toNat = 32 - s.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    rfl
  simp only [rotl32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, hs]
  rw [Nat.mod_eq_of_lt (a := s.toNat) (by omega), Nat.mod_eq_of_lt (a := 32 - s.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have two : (2 : Nat) ^ 32 = 2 ^ s.toNat * 2 ^ (32 - s.toNat) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  -- The shifted word keeps its low `32 - s` bits, above the `s` bits that come back.
  have low : x.toNat * 2 ^ s.toNat % 2 ^ 32 = 2 ^ s.toNat * (x.toNat % 2 ^ (32 - s.toNat)) := by
    rw [two, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left]
  have high : x.toNat / 2 ^ (32 - s.toNat) < 2 ^ s.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← two]
    exact hx
  rw [low, Nat.two_pow_add_eq_or_of_lt high]

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Base
namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder

/-- Byte `i` of a number is its quotient by `256 ^ i`, truncated to a byte. -/
theorem toLE_eq_div (k n : Nat) :
    toLE k n = Vector.ofFn fun i => UInt8.ofNat (n / 256 ^ i.val) := by
  simp only [toLE, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Reading a number back folds over the bytes as a list. -/
theorem ofLE_eq_foldr {k : Nat} (v : Vector UInt8 k) :
    ofLE v = v.toList.foldr (fun byte acc => byte.toNat + 256 * acc) 0 := by
  unfold ofLE
  rw [← Array.foldr_toList]
  rfl

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder
namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Models

/-- The code's little-endian encoding is the models'. -/
theorem toList_toLE_eq_leBytes (n x : Nat) :
    (Base.ByteOrder.toLE n x).toList = leBytes n x := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_leBytes, Vector.getElem?_toList, Base.ByteOrder.toLE_eq_div]
  split
  · simp [*]
  · simp [*]

/-- The code's little-endian reading is the models'. -/
theorem ofLE_eq_leNum {n : Nat} (v : Vector UInt8 n) :
    Base.ByteOrder.ofLE v = leNum v.toList := by
  rw [Base.ByteOrder.ofLE_eq_foldr, leNum_eq_foldr]

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Models
