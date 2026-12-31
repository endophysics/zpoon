module

public import Zcash.Pools.Sapling.Circuit.BlakeMultiEq
public import Zcash.Primitives.Sha256.Fips.Bridge
public import Zcash.Validation.Historical.JoinSplitPlan.BytesProofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Encoding.Fields (appendLE appendLE_prefix appendLE_size appendLE_value littleEndianValue)
open Zcash.Pools.Sapling
open Zcash.Pools.Sapling.Circuit
open Zcash.Primitives.Sha256.Fips
open Zcash.Types (Hash32)
open Zcash.Validation.Historical.JoinSplitPlan

/-- The selected Groth16 circuit and its IC vector have a single implicit
one, followed by Bellman's nine explicit packed scalar inputs. -/
def primary (p : PublicInputs) : List Fr :=
  1 :: (pack .groth16 p.packingBytes).map (fun n : Nat => (n : Fr))

@[simp] theorem primary_length (p : PublicInputs) : (primary p).length = 10 := by
  simp [primary, packed_arity]

/-- The wire bytes are not a field encoding; each byte is read high bit first. -/
def hashBits (h : Hash32) : List Bool := Spec.bitsOfBytes h.toWireBytes.data.toList

/-- Historical `NoteValue::bits_le`: least significant byte first and most
significant bit first within each byte. -/
def valueBits (v : UInt64) : List Bool :=
  Spec.bitsOfBytes (appendLE ByteArray.empty 8 v.toNat).data.toList

/-- The queue consumed by the archived `JoinSplit::synthesize` multipacker.
`hSig` is consumed as given, not recomputed by these constraints. -/
def publicBits (p : PublicInputs) : List Bool :=
  hashBits p.anchor ++ hashBits p.hSig ++ hashBits p.nullifier0 ++ hashBits p.mac0 ++
    hashBits p.nullifier1 ++ hashBits p.mac1 ++ hashBits p.commitment0 ++
    hashBits p.commitment1 ++ valueBits p.vpubOld ++ valueBits p.vpubNew

@[simp] theorem hashBits_length (h : Hash32) : (hashBits h).length = 256 := by
  simp [hashBits, Spec.length_bitsOfBytes]

@[simp] theorem valueBits_length (v : UInt64) : (valueBits v).length = 64 := by
  simp [valueBits, Spec.length_bitsOfBytes, appendLE_size]

@[simp] theorem publicBits_length (p : PublicInputs) : (publicBits p).length = 2176 := by
  simp [publicBits]

private theorem bytes_bits_injective : Function.Injective
    (fun b : ByteArray => Spec.bitsOfBytes b.data.toList) := by
  intro a b eq
  apply ByteArray.ext
  have h := congrArg Spec.bytesOfBits eq
  simp only [Spec.bytesOfBits_bitsOfBytes] at h
  simpa using congrArg List.toArray h

theorem hashBits_injective : Function.Injective hashBits := by
  intro a b eq
  have w : a.toWireBytes = b.toWireBytes := bytes_bits_injective eq
  simpa using congrArg Hash32.ofWireBytes w

theorem valueBits_injective : Function.Injective valueBits := by
  intro a b eq
  have w : appendLE ByteArray.empty 8 a.toNat = appendLE ByteArray.empty 8 b.toNat :=
    bytes_bits_injective eq
  have h := congrArg (fun bytes => littleEndianValue bytes ByteArray.empty.size 8) w
  simp only [appendLE_value, Nat.mod_eq_of_lt (by exact a.toNat_lt : a.toNat < 256 ^ 8),
    Nat.mod_eq_of_lt (by exact b.toNat_lt : b.toNat < 256 ^ 8)] at h
  exact UInt64.toNat_inj.mp h

theorem publicBits_injective : Function.Injective publicBits := by
  intro p q eq
  simp only [publicBits, List.append_assoc] at eq
  obtain ⟨anchor, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨hSig, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨nf0, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨mac0, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨nf1, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨mac1, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨cm0, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨cm1, eq⟩ := List.append_inj eq (by simp)
  obtain ⟨old, new⟩ := List.append_inj eq (by simp)
  have := hashBits_injective anchor
  have := hashBits_injective hSig
  have := hashBits_injective nf0
  have := hashBits_injective mac0
  have := hashBits_injective nf1
  have := hashBits_injective mac1
  have := hashBits_injective cm0
  have := hashBits_injective cm1
  have := valueBits_injective old
  have := valueBits_injective new
  cases p; cases q; congr

/-- Re-express the original verifier's byte stream in terms of actual circuit
ports, retaining both public amounts' exact wire encodings. -/
theorem publicBits_eq_packingBytes (p : PublicInputs) :
    publicBits p = Spec.bitsOfBytes p.packingBytes.data.toList := by
  rw [PublicInputs.packingBytes, appendLE_prefix, appendLE_prefix]
  simp [publicBits, hashBits, valueBits, Hash32.appendWireBytes_eq,
    show ByteArray.emptyWithCapacity 272 = ByteArray.empty from rfl, Bridge.bitsOfBytes_append]

private theorem getElem_bitsOfNat (w n i : Nat) (hi : i < (Spec.bitsOfNat w n).length) :
    (Spec.bitsOfNat w n)[i] = n.testBit (w - 1 - i) := by
  induction w generalizing i with
  | zero => simp [Spec.bitsOfNat] at hi
  | succ w ih =>
    cases i with
    | zero => simp [Spec.bitsOfNat]
    | succ i =>
      have h : i < (Spec.bitsOfNat w n).length := by simpa [Spec.bitsOfNat] using hi
      simp only [Spec.bitsOfNat, List.getElem_cons_succ]
      rw [ih i h]
      congr 1
      omega

private theorem getElem_bitsOfBytes (bs : List UInt8) (i : Nat)
    (hi : i < (Spec.bitsOfBytes bs).length) :
    (Spec.bitsOfBytes bs)[i] = (bs[i / 8]'(by rw [Spec.length_bitsOfBytes] at hi; omega)).toNat.testBit
      (7 - i % 8) := by
  induction bs generalizing i with
  | nil => simp [Spec.bitsOfBytes] at hi
  | cons b bs ih =>
    simp only [Spec.bitsOfBytes_cons]
    by_cases first : i < 8
    · rw [List.getElem_append_left (by simpa using first)]
      have div : i / 8 = 0 := by omega
      have mod : i % 8 = i := by omega
      simp only [div, mod, List.getElem_cons_zero, Spec.bitsOfByte, getElem_bitsOfNat]
    · have h : i - 8 < (Spec.bitsOfBytes bs).length := by
        rw [Spec.length_bitsOfBytes, List.length_cons] at hi
        rw [Spec.length_bitsOfBytes]
        omega
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt first)]
      change (Spec.bitsOfBytes bs)[i - 8]'h = _
      rw [ih]
      have div : i / 8 = (i - 8) / 8 + 1 := by omega
      have mod : (i - 8) % 8 = i % 8 := by omega
      simp only [div, mod, List.getElem_cons_succ]

private theorem getElem_packingBit (bytes : ByteArray) (i : Nat)
    (hi : i < (Spec.bitsOfBytes bytes.data.toList).length) :
    (Spec.bitsOfBytes bytes.data.toList)[i] = packingBit bytes i := by
  rw [getElem_bitsOfBytes]
  have h : i / 8 < bytes.size := by
    simp [Spec.length_bitsOfBytes] at hi
    omega
  unfold packingBit
  rw [getElem!_pos bytes (i / 8) h]
  rfl

/-- Exact source bit index at every position in the Bellman queue. -/
theorem publicBits_getElem (p : PublicInputs) (i : Nat) (hi : i < (publicBits p).length) :
    (publicBits p)[i] = packingBit p.packingBytes i := by
  rw [List.getElem_of_eq (publicBits_eq_packingBytes p) hi]
  apply getElem_packingBit

/-- Index the little-endian byte encoding as MSB-first bits within each byte. -/
theorem appendLE_bits_getElem (w n i : Nat)
    (hi : i < (Spec.bitsOfBytes (appendLE ByteArray.empty w n).data.toList).length) :
    (Spec.bitsOfBytes (appendLE ByteArray.empty w n).data.toList)[i] =
      n.testBit (8 * (i / 8) + (7 - i % 8)) := by
  have byte (w n j : Nat) (h : j < w) :
      (appendLE ByteArray.empty w n)[j]! = UInt8.ofNat (n >>> (8 * j)) := by
    induction w generalizing n j with
    | zero => omega
    | succ w ih =>
      have eq : appendLE ByteArray.empty (w + 1) n =
          ([UInt8.ofNat n].toByteArray) ++ appendLE ByteArray.empty w (n / 256) := by
        rw [appendLE, appendLE_prefix]
        rfl
      have within : j < ([UInt8.ofNat n].toByteArray ++ appendLE ByteArray.empty w (n / 256)).size := by
        simp [appendLE_size]
        omega
      rw [eq, getElem!_pos (([UInt8.ofNat n].toByteArray) ++ appendLE ByteArray.empty w (n / 256))
        j within]
      cases j with
      | zero =>
        rw [ByteArray.getElem_append_left (show 0 < [UInt8.ofNat n].toByteArray.size from Nat.one_pos)]
        rfl
      | succ j =>
        have hj : j < (appendLE ByteArray.empty w (n / 256)).size := by
          simp [appendLE_size]
          omega
        rw [ByteArray.getElem_append_right
          (show [UInt8.ofNat n].toByteArray.size ≤ j + 1 from Nat.succ_pos j)]
        change (appendLE ByteArray.empty w (n / 256))[j]'hj = _
        rw [← getElem!_pos (appendLE ByteArray.empty w (n / 256)) j hj, ih _ _ (by omega)]
        rw [show n / 256 = n >>> 8 from (Nat.shiftRight_eq_div_pow n 8).symm,
          ← Nat.shiftRight_add, show 8 + 8 * j = 8 * (j + 1) by omega]
  have h : i / 8 < w := by
    simp [Spec.length_bitsOfBytes, appendLE_size] at hi
    omega
  have hb : i / 8 < (appendLE ByteArray.empty w n).size := by
    simpa [appendLE_size] using h
  simp only [getElem_bitsOfBytes, Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data,
    ← getElem!_pos (appendLE ByteArray.empty w n) (i / 8) hb, byte _ _ _ h, UInt8.toNat_ofNat']
  change ((n >>> (8 * (i / 8))) % 2 ^ 8).testBit _ = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [show 7 - i % 8 < 8 by omega]

/-- Relate amount allocation indices to the per-byte reversed circuit queue. -/
theorem valueBits_getElem (v : UInt64) (i : Nat) (hi : i < (valueBits v).length) :
    (valueBits v)[i] = v.toNat.testBit (8 * (i / 8) + (7 - i % 8)) :=
  appendLE_bits_getElem 8 v.toNat i hi

/-- Width of one explicit scalar. There is no source padding in the last row. -/
def packingWidth (row : Nat) : Nat := min 254 (2176 - row * 254)

theorem packingWidth_full (row : Nat) (h : row < 8) : packingWidth row = 254 := by
  unfold packingWidth
  omega

@[simp] theorem packingWidth_last : packingWidth 8 = 144 := by decide

theorem packed_getElem (p : PublicInputs) (row : Nat)
    (h : row < (pack .groth16 p.packingBytes).length) :
    (pack .groth16 p.packingBytes)[row] = packChunk p.packingBytes (row * 254) (packingWidth row) := by
  simp [pack, capacity, packingBytes_size, packingWidth]

/-- The bit at offset `i` has weight `2^i`; bits above the chunk are zero. -/
theorem packChunk_testBit (b : ByteArray) (start width i : Nat) :
    (packChunk b start width).testBit i = if i < width then packingBit b (start + i) else false := by
  induction width with
  | zero => simp [packChunk]
  | succ width ih =>
    simp only [packChunk, Nat.one_shiftLeft]
    rcases Nat.lt_trichotomy i width with hi | rfl | hi
    · have hne : width ≠ i := by omega
      have hnext : i < width + 1 := by omega
      cases packingBit b (start + width) <;> simp [hi, hnext, ih, hne]
    · cases packingBit b (start + i) <;> simp [ih]
    · have hne : width ≠ i := by omega
      have hnext : ¬ i < width + 1 := by omega
      cases packingBit b (start + width) <;>
        simp [show ¬ i < width by omega, hnext, ih, hne]

theorem packChunk_lt (b : ByteArray) (start width : Nat) : packChunk b start width < 2 ^ width := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [packChunk_testBit, Nat.not_lt_of_ge hi]

private theorem scalarCapacity : 2 ^ 254 < Statement.jubjubQ := by decide

theorem packed_lt (p : PublicInputs) (n : Nat) (mem : n ∈ pack .groth16 p.packingBytes) :
    n < 2 ^ 254 := by
  obtain ⟨row, h, rfl⟩ := List.mem_iff_getElem.mp mem
  rw [packed_getElem]
  exact (packChunk_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))

/-- Field reduction loses no information, including in the partial ninth
chunk. The zero-indexed primary slot is exactly one. -/
theorem primary_canonical (p : PublicInputs) :
    (primary p).map ZMod.val = 1 :: pack .groth16 p.packingBytes := by
  change 1 :: ((pack .groth16 p.packingBytes).map (fun n : Nat => (n : Fr))).map ZMod.val = _
  congr 1
  rw [List.map_map]
  calc
    _ = (pack .groth16 p.packingBytes).map id :=
      List.map_congr_left fun n hn =>
        ZMod.val_natCast_of_lt ((packed_lt p n hn).trans scalarCapacity)
    _ = _ := List.map_id _

/-- Recover any original bit by looking only at its actual explicit row. -/
theorem publicBits_getElem_packed (p : PublicInputs) (i : Nat) (hi : i < (publicBits p).length) :
    (publicBits p)[i] = ((pack .groth16 p.packingBytes)[i / 254]'(by
      rw [packed_arity]; rw [publicBits_length] at hi; omega)).testBit (i % 254) := by
  have hi' : i < 2176 := by simpa using hi
  have hwidth : i % 254 < packingWidth (i / 254) := by unfold packingWidth; omega
  rw [publicBits_getElem, packed_getElem, packChunk_testBit, ite_eq_left hwidth]
  rw [show i / 254 * 254 + i % 254 = i by omega]

/-- Equality of primary vectors recovers the *entire* original logical tuple. -/
theorem primary_injective : Function.Injective primary := by
  intro p q eq
  have packEq : pack .groth16 p.packingBytes = pack .groth16 q.packingBytes := by
    simpa only [primary_canonical, List.cons.injEq, true_and] using congrArg (List.map ZMod.val) eq
  apply publicBits_injective
  apply List.ext_getElem (by simp)
  intro i hp hq
  rw [publicBits_getElem_packed, publicBits_getElem_packed]
  rw [List.getElem_of_eq packEq]

/-- Boolean interpretation in the circuit's scalar field. -/
def bitScalar (b : Bool) : Fr := if b then 1 else 0

/-- Natural value of a least-significant-bit-first digit sequence. -/
def littleBits : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * littleBits bs + (if b then 1 else 0)

private theorem littleBits_testBit (bs : List Bool) (i : Nat) :
    (littleBits bs).testBit i = bs[i]?.getD false := by
  induction bs generalizing i with
  | nil => simp [littleBits]
  | cons b bs ih =>
    change (2 ^ 1 * littleBits bs + (if b then 1 else 0)).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ (i := 1) (by cases b <;> decide)]
    cases i with
    | zero => cases b <;> simp
    | succ i => simp [ih]

private theorem littleBits_lt (bs : List Bool) : littleBits bs < 2 ^ bs.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [littleBits_testBit, List.getElem?_eq_none hi]

/-- The selected explicit scalar's block in Bellman's 254-bit chunking. -/
def packingChunk {α : Type} (row : Nat) (bits : List α) : List α :=
  (bits.drop (row * 254)).take 254

private theorem packingChunk_length {α : Type} (row : Nat) {bits : List α}
    (h : bits.length = 2176) : (packingChunk row bits).length = packingWidth row := by
  simp [packingChunk, packingWidth, h]

private theorem littleBits_packingChunk (p : PublicInputs) (row : Nat) :
    littleBits (packingChunk row (publicBits p)) =
      packChunk p.packingBytes (row * 254) (packingWidth row) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have w := packingChunk_length row (publicBits_length p)
  by_cases hi : i < packingWidth row
  · have h : i < (packingChunk row (publicBits p)).length := w ▸ hi
    simp only [littleBits_testBit, List.getElem?_eq_getElem h, Option.getD_some,
      packChunk_testBit, hi, ite_true]
    simp only [packingChunk, List.getElem_take, List.getElem_drop, publicBits_getElem]
  · have h : (packingChunk row (publicBits p)).length ≤ i := by omega
    simp [littleBits_testBit, List.getElem?_eq_none h, packChunk_testBit, hi]

/-- Place the terms of each bit in order, doubling the weight at each bit. -/
def weightedTerms (weight : Fr) : List R1CS.LC → R1CS.LC
  | [] => []
  | lc :: rest => Blake.scale weight lc ++ weightedTerms (2 * weight) rest

/-- An archived Bellman `pack_into_inputs` row, indexed from zero. The order
of its LC terms is the source order; a Boolean constant-false LC contributes
no term, just as in `Num::add_bool_with_coeff`. -/
def multipackRow (row : Nat) (bits : List R1CS.LC) : R1CS.Constraint :=
  ⟨weightedTerms 1 (packingChunk row bits), [⟨.primary 0, 1⟩], [⟨.primary (row + 1), 1⟩]⟩

private theorem weightedTerms_eval (get : R1CS.Var → Fr) (ls : List R1CS.LC) (bs : List Bool)
    (bitValues : ls.map (R1CS.LC.eval get) = bs.map bitScalar) (weight : Fr) :
    (weightedTerms weight ls).eval get = weight * (littleBits bs : Fr) := by
  induction ls generalizing bs weight with
  | nil =>
    cases bs with
    | nil => simp [weightedTerms, littleBits]
    | cons b bs => simp at bitValues
  | cons lc rest ih =>
    cases bs with
    | nil => simp at bitValues
    | cons b bs =>
      obtain ⟨head, tail⟩ := List.cons.inj bitValues
      simp only [weightedTerms, Blake.eval_append, Blake.eval_scale, head, ih bs tail, littleBits,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      cases b <;> simp [bitScalar] <;> ring

private theorem primary_getElem (p : PublicInputs) (row : Nat) (h : row < 9) :
    (primary p)[row + 1]'(by rw [primary_length]; omega) =
      (packChunk p.packingBytes (row * 254) (packingWidth row) : Fr) := by
  simp only [primary, List.getElem_cons_succ, List.getElem_map, packed_getElem]

/-- Relate one exact historical row to the corresponding chunk of Boolean
values. The lookup is arbitrary; `bitValues` states only Boolean interpretation
of the source LCs, independently of any packing row. -/
theorem multipackRow_iff (get : R1CS.Var → Fr) (bits : List R1CS.LC) (bs : List Bool)
    (bitValues : bits.map (R1CS.LC.eval get) = bs.map bitScalar) (one : get (.primary 0) = 1)
    (row : Nat) :
    (multipackRow row bits).Holds get ↔
      get (.primary (row + 1)) = (littleBits (packingChunk row bs) : Fr) := by
  have chunkMatches : (packingChunk row bits).map (R1CS.LC.eval get) =
      (packingChunk row bs).map bitScalar := by simp [packingChunk, bitValues]
  simp [multipackRow, R1CS.Constraint.Holds, weightedTerms_eval get _ _ chunkMatches,
    one, eq_comm]

/-- On Boolean wires in historical order, the actual nine packing rows hold
exactly when the wires equal the original public tuple's bits. Both sides of
each equality fit in 254 bits, so this is not merely modular equality. -/
theorem multipackRows_iff (p : PublicInputs) (get : R1CS.Var → Fr) (bits : List R1CS.LC)
    (bs : List Bool) (len : bs.length = 2176)
    (bitValues : bits.map (R1CS.LC.eval get) = bs.map bitScalar) (one : get (.primary 0) = 1)
    (ports : ∀ row (h : row < 9),
      get (.primary (row + 1)) = (primary p)[row + 1]'(by rw [primary_length]; omega)) :
    (∀ row : Nat, row < 9 → (multipackRow row bits).Holds get) ↔ bs = publicBits p := by
  have chunkEq (row : Nat) (h : row < 9) :
      (multipackRow row bits).Holds get ↔
        littleBits (packingChunk row bs) = littleBits (packingChunk row (publicBits p)) := by
    rw [multipackRow_iff get bits bs bitValues one, ports row h, primary_getElem p row h,
      ← littleBits_packingChunk]
    constructor
    · intro eq
      have small (xs : List Bool) (hlen : xs.length = 2176) :
          littleBits (packingChunk row xs) < Statement.jubjubQ := by
        apply Nat.lt_trans _ scalarCapacity
        apply (littleBits_lt _).trans_le
        rw [packingChunk_length row hlen]
        exact Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)
      have valEq := congrArg ZMod.val eq.symm
      simpa only [ZMod.val_natCast_of_lt (small bs len),
        ZMod.val_natCast_of_lt (small (publicBits p) (publicBits_length p))] using valEq
    · intro eq
      rw [eq]
  constructor
  · intro rows
    apply List.ext_getElem (by simp [len])
    intro i hi hp
    have rb : i / 254 < 9 := by omega
    have atBit := congrArg (fun x : Nat => x.testBit (i % 254)) ((chunkEq _ rb).mp (rows _ rb))
    have l (xs : List Bool) (hx : i < xs.length) :
        (littleBits (packingChunk (i / 254) xs)).testBit (i % 254) = xs[i] := by
      rw [littleBits_testBit, packingChunk, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, show i / 254 * 254 + i % 254 = i by omega,
        List.getElem?_eq_getElem hx]
      rfl
    exact (l bs hi).symm.trans (atBit.trans (l (publicBits p) hp))
  · intro eq row h
    exact (chunkEq row h).mpr (by rw [eq])

private theorem assignmentPrimary_get (a : R1CS.Assignment) (i : Nat)
    (hi : i < a.publicInputs.length) : a.get (.primary i) = a.publicInputs[i] := by
  change (a.primary[i]?).getD 0 = _
  rw [← Array.getElem?_toList]
  change (a.publicInputs[i]?).getD 0 = _
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- Assignment-facing form of `multipackRows_iff` for the same public vector
used at the historical verifier boundary. -/
theorem multipackRows_assignment_iff (p : PublicInputs) (a : R1CS.Assignment)
    (primaryEq : a.publicInputs = primary p) (bits : List R1CS.LC) (bs : List Bool)
    (len : bs.length = 2176)
    (bitValues : bits.map (R1CS.LC.eval a.get) = bs.map bitScalar) :
    (∀ row : Nat, row < 9 → (multipackRow row bits).Holds a.get) ↔ bs = publicBits p := by
  have lookup (i : Nat) (h : i < (primary p).length) : a.get (.primary i) = (primary p)[i] := by
    rw [assignmentPrimary_get a i (by rwa [primaryEq]), List.getElem_of_eq primaryEq]
  apply multipackRows_iff p a.get bits bs len bitValues (lookup 0 (by simp))
  exact fun row h => lookup (row + 1) (by simp; omega)

/-- For completeness, the packing rows determine the new assignment's primary
vector from its bit values, without assuming that vector as an input. -/
theorem multipackRows_primary (p : PublicInputs) (a : R1CS.Assignment) (bits : List R1CS.LC)
    (size : a.primary.size = 10) (one : a.get (.primary 0) = 1)
    (bitValues : bits.map (R1CS.LC.eval a.get) = (publicBits p).map bitScalar)
    (rows : ∀ row : Nat, row < 9 → (multipackRow row bits).Holds a.get) :
    a.publicInputs = primary p := by
  apply List.ext_getElem (by simp [R1CS.Assignment.publicInputs, size])
  intro i ha hp
  rw [← assignmentPrimary_get a i ha]
  cases i with
  | zero => exact one
  | succ row =>
    have h : row < 9 := by rw [primary_length] at hp; omega
    have port := (multipackRow_iff a.get bits (publicBits p) bitValues one row).mp (rows row h)
    rw [port, littleBits_packingChunk]
    exact (primary_getElem p row h).symm

end Zcash.Pools.Sprout.Circuit
