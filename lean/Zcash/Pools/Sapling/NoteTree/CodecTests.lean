module

public import Zcash.Pools.Sapling.NoteTree.CodecProofs
meta import Zcash.Pools.Sapling.NoteTree.CodecProofs

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree.Codec.Tests

open Zcash.Encoding.Fields (appendLE)
open Zcash.Pools.Orchard.NoteTree (Tip Frontier)
open Zcash.Pools.Sapling.Statement (jubjubQ)

private def node (value : Nat) : Node :=
  ⟨value % 65536, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 65536 < jubjubQ)⟩

private def raw (bytes : Array UInt8) : ByteArray := ⟨bytes⟩
private def word (low high : UInt8) : ByteArray := raw (#[low, high] ++ Array.replicate 30 0)

private def leftPad (tip : Tip Node h) : (padding : Nat) → Tip Node (h + padding)
  | 0 => tip
  | k + 1 => .left (leftPad tip k)

-- Position 10, with upper bits 1 and 3 set, and an absent intervening slot.
private def sparse : Tip Node depth :=
  leftPad (.right (node 4) (.left (.right (node 2) (.left (.leaf (node 0xa281)))))) 28

private def sparseBytes : ByteArray :=
  raw #[1] ++ word 0x81 0xa2 ++ raw #[0, 3, 1] ++ word 2 0 ++ raw #[0, 1] ++ word 4 0

private def fullUpper (base : Tip Node 1) : (h : Nat) → Tip Node (h + 1)
  | 0 => base
  | h + 1 => .right (node (h + 2)) (fullUpper base h)

private def fullBytes : ByteArray :=
  (List.range 31).foldl (fun out i => out ++ raw #[1] ++ word (UInt8.ofNat (i + 2)) 0)
    (raw #[1] ++ word 1 0 ++ raw #[1] ++ word 0x81 0xa2 ++ raw #[31])

private def valid (bytes : ByteArray) (count : Nat) (expected : Tip Node depth) : Bool :=
  encode (some expected) == bytes &&
    match read bytes, decode bytes with
    | .ok (some r), .ok (some d) =>
      Frontier.count (some r) == count && Frontier.count (some d) == count &&
        encode (some r) == bytes && encode (some d) == bytes
    | _, _ => false

#guard encode none == raw #[0, 0, 0]
#guard match decode (raw #[0, 0, 0]) with | .ok none => true | _ => false
#guard valid sparseBytes 11 sparse
#guard fullBytes.size == 1090 && valid fullBytes 4294967296
  (fullUpper (.right (node 1) (.leaf (node 0xa281))) 31)

private def single : ByteArray := raw #[1] ++ word 0x81 0xa2 ++ raw #[0, 0]
private def redundant : ByteArray := raw #[1] ++ word 0x81 0xa2 ++ raw #[0, 2, 0, 0]

-- The first-party Rust reader accepts, but its writer removes, absent slots.
#guard match read redundant with
  | .ok frontier => encode frontier == single
  | _ => false
#guard match decode redundant with | .error .nonCanonical => true | _ => false
#guard match read (raw #[0, 0, 1, 0]) with | .error .invalidEmpty => true | _ => false
#guard match read (raw #[0, 1] ++ word 1 0 ++ raw #[0]) with
  | .error .invalidEmpty => true | _ => false
#guard match read (raw #[2, 0, 0]) with | .error (.invalidOption 2) => true | _ => false
#guard match read (raw #[1, 0]) with | .error .truncated => true | _ => false
#guard match read (raw #[0, 0, 32]) with | .error (.parentCount 32) => true | _ => false
#guard match read (raw #[0, 0, 0, 0]) with | .error .trailingBytes => true | _ => false
#guard match read (appendLE (raw #[1]) 32 jubjubQ ++ raw #[0, 0]) with
  | .error .nonCanonicalNode => true | _ => false

end Zcash.Pools.Sapling.NoteTree.Codec.Tests
