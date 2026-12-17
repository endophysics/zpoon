module

public import Zcash.Pools.Sapling.NoteTree.Spec
public import Zcash.Encoding.Fields.LittleEndian
public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree

open Zcash.Encoding.Fields

@[simp] theorem jubjubQ_lt_bits : Statement.jubjubQ < 2 ^ 255 := by decide

def nodeBytes (node : Node) : ByteArray := appendLE ByteArray.empty 32 node.val

def childBits (node : Node) : BitVec 255 :=
  BitVec.ofNatLT node.val (Nat.lt_trans node.isLt jubjubQ_lt_bits)

def levelBits (level : Level) : BitVec 6 :=
  BitVec.ofNatLT level.val (Nat.lt_trans level.isLt (by decide : depth < 2 ^ 6))

/-- Concatenation is high field first, serialization low byte first. -/
def packedBits (level : Level) (left right : Node) : BitVec 516 :=
  (childBits right ++ childBits left) ++ levelBits level

def packedMessage (level : Level) (left right : Node) : ByteArray :=
  appendLE ByteArray.empty 65 (packedBits level left right).toNat

/-- The four high bits in the last byte must be zero and are not hashed. -/
def unpackMessage (bytes : ByteArray) : Option (List Bool) :=
  if bytes.size = 65 then
    let value := littleEndianValue bytes 0 65
    if value < 2 ^ 516 then some (leBits 516 value) else none
  else none

end Zcash.Pools.Sapling.NoteTree
