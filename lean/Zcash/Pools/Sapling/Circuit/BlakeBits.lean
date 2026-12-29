module

public import Zcash.Pools.Sapling.Circuit.Blake

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2s256
open Zcash.Types

/-- The selected message byte at offset `i` uses ports `8*i` through `8*i+7`
    in their original order, including the boundary between the two point
    representations. -/
theorem message_octet_bit (get : Lookup) (input : Vector Wire 512) (i : Fin 64) (j : Fin 8) :
    (Model.padded (message get input) i.val).toBitVec.getLsbD j.val =
      (input[8 * i.val + j.val]'(by omega)).read get := by
  have bounds : i.val / 4 < 16 := by omega
  have inWord : 8 * (i.val % 4) + j.val < 32 := by omega
  have index : 32 * (i.val / 4) + (8 * (i.val % 4) + j.val) = 8 * i.val + j.val := by omega
  have octet : (Model.padded (message get input) i.val).toBitVec =
      ((inputWords input).read get)[i.val / 4].extractLsb' (8 * (i.val % 4)) 8 := by
    simp [Model.padded, message, getElem?_pos, i.isLt]
  rw [octet, BitVec.getLsbD_extractLsb']
  simp only [j.isLt, decide_true, Bool.true_and]
  have w := Words.read_get get (inputWords input) ⟨i.val / 4, bounds⟩
  simp only [Fin.getElem_fin] at w
  rw [w]
  simp only [inputWords, Vector.getElem_ofFn, UInt32Ref.read]
  rw [readWires_get _ _ ⟨8 * (i.val % 4) + j.val, inWord⟩]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, index]

private theorem byte_lt (b : ByteArray) (i : Nat) : byteValue b i < 2 ^ 8 := by
  unfold byteValue
  split
  · rename_i byte _
    exact byte.toBitVec.isLt
  · decide

theorem littleEndian_bit (bytes : ByteArray) (offset n i : Nat) (hi : i < 8 * n) :
    (littleEndianValue bytes offset n).testBit i =
      (byteValue bytes (offset + i / 8)).testBit (i % 8) := by
  induction n generalizing offset i with
  | zero => omega
  | succ n ih =>
    rw [littleEndianValue_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (byte_lt bytes offset)]
    by_cases h : i < 8
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have h' : i - 8 < 8 * n := by omega
      simp only [h, ite_false]
      rw [ih _ _ h']
      have index : (offset + 1) + (i - 8) / 8 = offset + i / 8 := by omega
      have off : (i - 8) % 8 = i % 8 := by omega
      rw [index, off]

private theorem byte_ofVector (v : Vector UInt8 n) (i : Fin n) :
    byteValue ⟨v.toArray⟩ i.val = v[i].toNat := by
  unfold byteValue byteAt
  have within : i.val < (ByteArray.mk v.toArray).size := by simp [ByteArray.size]
  rw [getElem?_pos (c := ByteArray.mk v.toArray) i.val within]
  rfl

private theorem model_output_octet (h : Vector (BitVec 32) 8) (i : Nat) (hi : i < 32) :
    byteValue (Model.output h).val i = (h[i / 4].extractLsb' (8 * (i % 4)) 8).toNat := by
  let bytes := Vector.ofFn fun j : Fin 32 =>
    UInt8.ofBitVec (h[j.val / 4].extractLsb' (8 * (j.val % 4)) 8)
  change byteValue ⟨bytes.toArray⟩ i = _
  rw [byte_ofVector bytes ⟨i, hi⟩]
  simp only [bytes, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

/-- Byte-model serialization and the Bellman word layout address the same
    digest bit; no byte reversal or per-word reversal is implicit. -/
theorem Block.digestBits_get (b : Block) (get : Lookup) (i : Fin 256) :
    (b.digestBits get).getLsbD i.val =
      ((b.output[i.val / 32]'(by omega)).read get).getLsbD (i.val % 32) := by
  have atByte : i.val / 8 < 32 := by omega
  rw [Block.digestBits, Hash32.ofWireBytes32, BitVec.getLsbD_ofNat]
  simp only [i.isLt, decide_true, Bool.true_and]
  rw [littleEndian_bit _ 0 32 _ (by omega), Nat.zero_add]
  unfold Block.digest
  rw [model_output_octet _ _ atByte]
  change ((b.output.read get)[i.val / 8 / 4].extractLsb' _ _).getLsbD (i.val % 8) = _
  rw [BitVec.getLsbD_extractLsb']
  have width : i.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have index : i.val / 8 / 4 = i.val / 32 := by omega
  have off : 8 * (i.val / 8 % 4) + i.val % 8 = i.val % 32 := by omega
  simp only [width, decide_true, Bool.true_and]
  rw [off]
  have pos : (⟨i.val / 8 / 4, by omega⟩ : Fin 8) = ⟨i.val / 32, by omega⟩ := Fin.ext index
  have cell := congrArg (fun j : Fin 8 => (b.output.read get)[j]) pos
  simp only [Fin.getElem_fin] at cell
  rw [cell]
  exact congrArg (·.getLsbD (i.val % 32)) (Words.read_get get b.output ⟨i.val / 32, by omega⟩)

/-- Bridge for downstream rows using a concrete variable and its polarity. -/
theorem Block.digestBits_wire (b : Block) (get : Lookup) (i : Fin 256) (w : Wire)
    (h : b.outputWire i = some w) : (b.digestBits get).getLsbD i.val = w.read get := by
  rw [b.digestBits_get get i]
  unfold Block.outputWire at h
  cases e : b.output[i.val / 32]'(by omega) with
  | constant => simp [e] at h
  | wires x =>
    have he := Option.some.inj (show some (x[i.val % 32]'(Nat.mod_lt _ (by decide))) = some w by
      simpa only [e] using h)
    rw [← he]
    exact readWires_get get x ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩

end Zcash.Pools.Sapling.Circuit.Blake
