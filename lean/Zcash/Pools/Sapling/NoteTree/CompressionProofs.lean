module

public import Zcash.Pools.Sapling.NoteTree.Compression
public import Zcash.Pools.Sapling.Statement.Proofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree

open Zcash.Types Zcash.Encoding.Fields
open Statement (decodeBase encodeBase decodeBase_eq_some_iff encodeBase_value)

@[simp] theorem layer_level (level : Level) : depth - 1 - (layer level).val = level.val := by
  have := level.isLt
  simp only [layer, depth] at *
  omega

theorem bottom_layer : (layer ⟨0, by decide⟩).val = 31 := rfl

theorem encodeBase_of_decodeBase {raw : Hash32} {node : Node}
    (parsed : decodeBase raw = some node) : encodeBase node = raw :=
  BitVec.eq_of_toNat_eq <| (encodeBase_value node).trans ((decodeBase_eq_some_iff raw node).mp parsed).symm

theorem nodeBytes_readback {cur next : Cursor} {raw : Hash32} {node : Node}
    (wire : Zcash.Encoding.Words.Hash32WireSpec cur raw next) (canonical : decodeBase raw = some node) :
    cur.bytes.extract cur.position next.position = nodeBytes node := by
  have numeric : raw.toNat = node.val := (decodeBase_eq_some_iff raw node).mp canonical
  rw [Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_appendLE wire, nodeBytes, numeric]

@[simp] theorem leBits_length (width value : Nat) : (leBits width value).length = width := by
  simp [leBits]

@[simp] theorem sourceMessage_length (h : Layer) (left right : Node) :
    (sourceMessage h left right).length = 516 := by simp [sourceMessage]

@[simp] theorem packedMessage_size (level : Level) (left right : Node) :
    (packedMessage level left right).size = 65 := by simp [packedMessage, appendLE_size]

private theorem leBits_append (hi : BitVec n) (lo : BitVec m) :
    leBits (n + m) (hi ++ lo).toNat = leBits m lo.toNat ++ leBits n hi.toNat := by
  apply List.ext_getElem (by simp [Nat.add_comm])
  intro i left right
  rw [List.getElem_append]
  simp only [leBits_length]
  have get {width value i : Nat} (valid : i < (leBits width value).length) :
      (leBits width value)[i] = value.testBit i := List.getElem_ofFn valid
  rw [get]
  change (hi ++ lo).getLsbD i = _
  rw [BitVec.getLsbD_append]
  split <;> simp only [get, BitVec.getLsbD]

theorem packedBits_readback (level : Level) (left right : Node) :
    leBits 516 (packedBits level left right).toNat = sourceMessage (layer level) left right := by
  unfold packedBits
  rw [leBits_append (childBits right ++ childBits left) (levelBits level),
    leBits_append (childBits right) (childBits left)]
  simp only [sourceMessage, layer_level, childBits, levelBits, BitVec.toNat_ofNatLT, List.append_assoc]

private theorem unpackLE (width value : Nat) (bounded : value < 256 ^ width) :
    littleEndianValue (appendLE ByteArray.empty width value) 0 width = value := by
  simpa only [ByteArray.append_empty, ByteArray.size_empty] using
    (appendLE_spec_with_suffix ByteArray.empty width value ByteArray.empty bounded).2.symm

set_option exponentiation.threshold 1024 in
theorem packedMessage_readback (level : Level) (left right : Node) :
    unpackMessage (packedMessage level left right) = some (sourceMessage (layer level) left right) := by
  let bits := packedBits level left right
  have high : bits.toNat < 2 ^ 516 := bits.isLt
  have bounded : bits.toNat < 256 ^ 65 := Nat.lt_trans high (by decide)
  have read : littleEndianValue (packedMessage level left right) 0 65 = bits.toNat := by
    unfold packedMessage
    exact unpackLE 65 bits.toNat bounded
  simp only [unpackMessage, packedMessage_size, ↓reduceIte, read, high]
  exact congrArg some (packedBits_readback level left right)

theorem unpackMessage_valid {bytes : ByteArray} {bits : List Bool}
    (ok : unpackMessage bytes = some bits) :
    bytes.size = 65 ∧ littleEndianValue bytes 0 65 < 2 ^ 516 ∧ bits.length = 516 := by
  unfold unpackMessage at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rename_i pad
      refine ⟨size, pad, ?_⟩
      rw [← Option.some.inj ok]
      apply leBits_length
    · cases ok
  · cases ok

@[simp] theorem referenceMerge_fin (pedersen : Pedersen) (level : Level) (left right : Node) :
    referenceMerge pedersen level.val left right = combine pedersen level left right := by
  simp [referenceMerge, level.isLt]

end Zcash.Pools.Sapling.NoteTree
