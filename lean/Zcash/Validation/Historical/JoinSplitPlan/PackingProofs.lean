module

public import Zcash.Validation.Historical.JoinSplitPlan.BytesProofs
public import Zcash.Primitives.Groth16.Sprout

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Pools.Sapling (Fr)
open Zcash.Primitives.Groth16 (sproutArity)

/-- The first source bit is the most significant bit within its byte. -/
theorem packingBit_msb (bytes : ByteArray) (byte bit : Nat) (inside : bit < 8) :
    packingBit bytes (8 * byte + bit) = bytes[byte]!.toNat.testBit (7 - bit) := by
  have div : (8 * byte + bit) / 8 = byte := by omega
  have mod : (8 * byte + bit) % 8 = bit := by omega
  simp only [packingBit, div, mod]

/-- Positional specification for every bit of a chunk. Bits not present in the
source chunk have zero weight, including at the short final row. -/
theorem packChunk_testBit (bytes : ByteArray) (start width bit : Nat) :
    (packChunk bytes start width).testBit bit =
      if bit < width then packingBit bytes (start + bit) else false := by
  induction width with
  | zero => simp [packChunk]
  | succ width ih =>
    by_cases same : width = bit
    · subst bit
      cases picked : packingBit bytes (start + width) <;>
        simp [packChunk, picked, ih, Nat.shiftLeft_eq]
    · have lt : bit < width + 1 ↔ bit < width := by omega
      cases picked : packingBit bytes (start + width) <;>
        simp [packChunk, picked, ih, Nat.shiftLeft_eq, same, lt]

theorem packChunk_lt (bytes : ByteArray) (start width : Nat) :
    packChunk bytes start width < 2 ^ width := by
  induction width with
  | zero => simp [packChunk]
  | succ width ih =>
    have pow : 2 ^ width < 2 ^ (width + 1) := by
      rw [Nat.pow_succ]
      have pos : 0 < 2 ^ width := Nat.two_pow_pos _
      omega
    unfold packChunk
    split
    · rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_lt_two_pow (ih.trans pow) pow
    · exact ih.trans pow

/-- The conversion is to the BLS12-381 scalar field (also the Jubjub base
field). There is no Sapling circuit or input role involved. -/
def groth16Scalars (packed : List Nat) : List Fr := packed.map (fun n : Nat => (n : Fr))

theorem groth16_pack_bound (bytes : ByteArray) {n : Nat}
    (member : n ∈ pack .groth16 bytes) : n < 2 ^ 254 := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  exact (packChunk_lt bytes (index * 254) _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))

/-- None of the unsigned multipacked integers is reduced by the field cast. -/
theorem groth16Scalars_val (bytes : ByteArray) :
    (groth16Scalars (pack .groth16 bytes)).map ZMod.val = pack .groth16 bytes := by
  unfold groth16Scalars
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro n member
  exact ZMod.val_natCast_of_lt ((groth16_pack_bound bytes member).trans
    (show 2 ^ 254 < EthLib.Cryptography.Bls.Fr.modulus by decide))

/-- All nine rows in order. The first eight consume 254 bits each and the
last consumes exactly 144 bits of the same original 272-byte statement. -/
theorem groth16_pack_rows (inputs : PublicInputs) :
    pack .groth16 inputs.packingBytes = (List.range sproutArity).map fun row =>
      packChunk inputs.packingBytes (row * 254) (if row = 8 then 144 else 254) := by
  simp only [pack, capacity, packingBytes_size, show (272 * 8 + 254 - 1) / 254 = sproutArity from rfl]
  apply List.map_congr_left
  intro row member
  have bound : row < 9 := List.mem_range.mp member
  congr 1
  split <;> omega

@[simp] theorem groth16Scalars_pack_arity (inputs : PublicInputs) :
    (groth16Scalars (pack .groth16 inputs.packingBytes)).length = sproutArity := by
  change (List.map (fun n : Nat => (n : Fr)) (pack .groth16 inputs.packingBytes)).length = sproutArity
  rw [List.length_map]
  exact packed_arity .groth16 inputs

end Zcash.Validation.Historical.JoinSplitPlan
