module

public import Zcash.Pools.Orchard.NoteTree.Codec
meta import Zcash.Pools.Orchard.NoteTree.Codec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Codec.Tests

open Zcash.Encoding.Fields (appendLE)
open Zcash.Pools.Orchard.Statement (pallasQ)

private def node (value : Nat) : Node :=
  ⟨value % 65536, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 65536 < pallasQ)⟩

private def raw (bytes : Array UInt8) : ByteArray := ⟨bytes⟩

/-- Independent fixed-width fixtures with two asymmetric low bytes. -/
private def word (low high : UInt8) : ByteArray := raw (#[low, high] ++ Array.replicate 30 0)

private def last : Node := node 0xa281

private def filledUpper (base : Tip Node 1) : (h : Nat) → Tip Node (h + 1)
  | 0 => base
  | h + 1 => .right (node (h + 2)) (filledUpper base h)

private def filledPayload (head : ByteArray) : ByteArray :=
  (List.range 31).foldl (fun out i => out ++ word (UInt8.ofNat (i + 2)) 0) head

-- The two last positions differ in the separated level-zero pair, not the
-- CompactSize count or the upper ommers. Field values are distinct by level.
private def fullBytes : ByteArray :=
  filledPayload (raw #[1, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0] ++
    word 1 0 ++ raw #[1] ++ word 0x81 0xa2 ++ raw #[31])

private def penultimateBytes : ByteArray :=
  filledPayload (raw #[1, 0xfe, 0xff, 0xff, 0xff, 0, 0, 0, 0] ++
    word 0x81 0xa2 ++ raw #[0, 31])

private def leftPad (tip : Tip Node h) : (padding : Nat) → Tip Node (h + padding)
  | 0 => tip
  | k + 1 => .left (leftPad tip k)

private def sparse : Tip Node depth :=
  leftPad (.right (node 4) (.left (.right (node 2) (.left (.leaf last))))) 28

private def sparseBytes : ByteArray :=
  raw #[1, 10, 0, 0, 0, 0, 0, 0, 0] ++ word 0x81 0xa2 ++ raw #[0, 2] ++ word 2 0 ++ word 4 0

private def retained : Tip Node h → List (Nat × Nat) → List (Nat × Nat)
  | .leaf n, out => (0, n.val) :: out
  | .left child, out => retained child out
  | @Tip.right _ level sibling child, out => retained child ((level + 1, sibling.val) :: out)

private def agrees (bytes : ByteArray) (count : Nat) (expected : Tip Node depth) : Bool :=
  encode (some expected) == bytes &&
    match decode bytes with
    | .ok (some actual) => Frontier.count (some actual) == count && retained actual [] == retained expected []
    | _ => false

#guard fullBytes.size == 1067 && agrees fullBytes 4294967296 (filledUpper (.right (node 1) (.leaf last)) 31)
#guard penultimateBytes.size == 1035 && agrees penultimateBytes 4294967295 (filledUpper (.left (.leaf last)) 31)
#guard agrees sparseBytes 11 sparse

private def failure (bytes : ByteArray) : Option Error :=
  match decode bytes with
  | .error error => some error
  | .ok _ => none

private def positionZero := raw #[1, 0, 0, 0, 0, 0, 0, 0, 0]
private def positionOne := raw #[1, 1, 0, 0, 0, 0, 0, 0, 0]
private def positionTwo := raw #[1, 2, 0, 0, 0, 0, 0, 0, 0]

#guard match decode (raw #[0]) with | .ok none => true | _ => false
#guard failure ByteArray.empty == some .zeroLength
#guard failure (raw #[0, 0]) == some .trailingBytes
#guard failure (raw #[2]) == some (.outerTag 2)
#guard failure (raw #[1, 0, 0, 0, 0, 1, 0, 0, 0]) == some (.positionOutOfRange 4294967296)
#guard failure (positionZero ++ word 1 0 ++ raw #[2, 0]) == some (.rightTag 2)
#guard failure (positionZero ++ word 1 0 ++ raw #[0, 0xfd, 0, 0]) == some (.compactSizeTag 253)
#guard failure (positionZero ++ word 1 0 ++ raw #[0, 32]) == some (.ommerCount 0 32)
#guard failure (positionTwo ++ word 1 0 ++ raw #[0, 0]) == some (.ommerCount 1 0)
#guard failure (positionTwo ++ word 1 0 ++ raw #[0, 1]) == some .truncated
#guard failure (positionZero ++ word 1 0 ++ raw #[0, 0] ++ word 2 0) == some .trailingBytes
#guard failure (appendLE positionZero 32 pallasQ ++ raw #[0, 0]) == some .nonCanonicalNode
#guard failure (fullBytes.push 0) == some .tooLarge

-- The raw SDK constructor only sees total ommer count in these examples.
-- Its normalized writer changes the right-member tag, so exact decoding fails.
#guard failure (positionOne ++ word 1 0 ++ raw #[0, 1] ++ word 2 0) == some (.parityMismatch 1 0)
#guard failure (positionTwo ++ word 1 0 ++ raw #[1] ++ word 2 0 ++ raw #[0]) == some (.parityMismatch 2 1)

end Zcash.Pools.Orchard.NoteTree.Codec.Tests
