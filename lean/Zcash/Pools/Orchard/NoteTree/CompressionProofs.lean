module

public import Zcash.Pools.Orchard.NoteTree.Compression
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree

open Zcash.Types Zcash.Encoding.Fields
open Statement (decodeBase encodeBase decodeBase_eq_some_iff encodeBase_value)

@[simp] theorem layer_level (level : Level) : depth - 1 - (layer level).val = level.val := by
  have := level.isLt
  unfold layer
  simp only
  unfold depth at *
  omega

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
    (sourceMessage h left right).length = 520 := by simp [sourceMessage]

@[simp] theorem packedMessage_size (level : Level) (left right : Node) :
    (packedMessage level left right).size = 65 := by simp [packedMessage, appendLE_size]

private theorem getElem_leBits {width value i : Nat} (valid : i < (leBits width value).length) :
    (leBits width value)[i] = value.testBit i :=
  List.getElem_ofFn valid

private theorem leBits_append (hi : BitVec n) (lo : BitVec m) :
    leBits (n + m) (hi ++ lo).toNat = leBits m lo.toNat ++ leBits n hi.toNat := by
  apply List.ext_getElem (by simp [Nat.add_comm])
  intro i left right
  rw [getElem_leBits, List.getElem_append]
  simp only [leBits_length]
  change (hi ++ lo).getLsbD i = _
  rw [BitVec.getLsbD_append]
  split <;> simp only [getElem_leBits, BitVec.getLsbD]

theorem packedBits_readback (level : Level) (left right : Node) :
    leBits 520 (packedBits level left right).toNat = sourceMessage (layer level) left right := by
  unfold packedBits
  rw [leBits_append (childBits right ++ childBits left) (levelBits level),
    leBits_append (childBits right) (childBits left)]
  simp only [sourceMessage, layer_level, childBits, levelBits, BitVec.toNat_ofNatLT, List.append_assoc]

private theorem littleEndian_appendLE (width value : Nat) (bounded : value < 256 ^ width) :
    littleEndianValue (appendLE ByteArray.empty width value) 0 width = value := by
  exact (by simpa only [ByteArray.append_empty, ByteArray.size_empty] using
    (appendLE_spec_with_suffix ByteArray.empty width value ByteArray.empty bounded).2.symm)

set_option exponentiation.threshold 1024 in
theorem packedMessage_readback (level : Level) (left right : Node) :
    unpackMessage (packedMessage level left right) = sourceMessage (layer level) left right := by
  let bits := packedBits level left right
  have size : (2 : Nat) ^ 520 = 256 ^ 65 := Nat.pow_mul 2 8 65
  have bounded : bits.toNat < 256 ^ 65 := size ▸ bits.isLt
  change leBits 520 (littleEndianValue (appendLE ByteArray.empty 65 bits.toNat) 0 65) = _
  rw [littleEndian_appendLE 65 bits.toNat bounded]
  exact packedBits_readback level left right

@[simp] theorem compress_exceptional {sinsemilla : Sinsemilla} {h : Layer} {left right : Node}
    (exception : sinsemilla domain (sourceMessage h left right) = none) :
    compress sinsemilla h left right = exceptional := by simp [compress, exception]

@[simp] theorem referenceMerge_fin (sinsemilla : Sinsemilla) (level : Level) (left right : Node) :
    referenceMerge sinsemilla level.val left right = combine sinsemilla level left right := by
  simp [referenceMerge, level.isLt]

end Zcash.Pools.Orchard.NoteTree
