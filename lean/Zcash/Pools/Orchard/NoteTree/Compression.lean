module

public import Zcash.Pools.Orchard.NoteTree.Spec
public import Zcash.Encoding.Fields.LittleEndian
public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree

open Zcash.Encoding.Fields
open Statement (pallasQ)

@[simp] theorem pallasQ_lt_bits : pallasQ < 2 ^ 255 := by decide

def nodeBytes (node : Node) : ByteArray := appendLE ByteArray.empty 32 node.val

def childBits (node : Node) : BitVec 255 :=
  BitVec.ofNatLT node.val (Nat.lt_trans node.isLt pallasQ_lt_bits)

/-- Numeric concatenation is high field first; the transport writes low bytes
first. The 10-bit level is therefore first on the wire, followed without
padding by the 255-bit left and right children. -/
def levelBits (level : Level) : BitVec 10 :=
  BitVec.ofNatLT level.val (Nat.lt_trans level.isLt (by decide : depth < 2 ^ 10))

def packedBits (level : Level) (left right : Node) : BitVec 520 :=
  (childBits right ++ childBits left) ++ levelBits level

def packedMessage (level : Level) (left right : Node) : ByteArray :=
  appendLE ByteArray.empty 65 (packedBits level left right).toNat

/-- Reading the wire bytes as a width-520 little-endian representative
recovers the exact protocol bit sequence. -/
def unpackMessage (bytes : ByteArray) : List Bool :=
  leBits 520 (littleEndianValue bytes 0 65)

end Zcash.Pools.Orchard.NoteTree
