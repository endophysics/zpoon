module

public import Zcash.Pools.Sapling.NoteTree.CodecSpec
public import Zcash.Encoding.Fields.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree.Codec

open Zcash.Encoding.Fields
open Zcash.Pools.Orchard.NoteTree (Tip Frontier)
open Zcash.Pools.Sapling.Statement (jubjubQ)

/-- Failures describe the supplied cache representation, not block validity. -/
inductive Error where
  | truncated
  | invalidOption (tag : Nat)
  | nonCanonicalNode
  | parentCount (count : Nat)
  | invalidEmpty
  | trailingBytes
  | nonCanonical
  deriving Repr, DecidableEq

def appendOption (out : ByteArray) : Option Node → ByteArray
  | none => appendLE out 1 0
  | some node => appendLE (appendLE out 1 1) 32 node.val

def appendSlots (out : ByteArray) (parents : List (Option Node)) : ByteArray :=
  parents.foldl appendOption out

/-- The selected writer removes all and only redundant absent upper slots. -/
def encode : Frontier Node depth → ByteArray
  | none => appendLE (appendOption (appendOption ByteArray.empty none) none) 1 0
  | some tip =>
    let (left, right) := match bottom tip with
      | .even leaf => (leaf, none)
      | .odd left right => (left, some right)
    let parents := shortestSlots tip
    let out := appendOption (appendOption ByteArray.empty (some left)) right
    appendSlots (appendLE out 1 parents.length) parents

def readNat (width : Nat) (cursor : Cursor) : Except Error (Nat × Cursor) :=
  (readLE width cursor).mapError fun _ => .truncated

def readOption (cursor : Cursor) : Except Error (Option Node × Cursor) := do
  let (tag, afterTag) ← readNat 1 cursor
  if tag = 0 then pure (none, afterTag)
  else if tag = 1 then
    let (value, next) ← readNat 32 afterTag
    if valid : value < jubjubQ then pure (some ⟨value, valid⟩, next)
    else throw .nonCanonicalNode
  else throw (.invalidOption tag)

def readSlots : Nat → Cursor → Except Error (List (Option Node) × Cursor)
  | 0, cursor => .ok ([], cursor)
  | n + 1, cursor => do
    let (slot, after) ← readOption cursor
    let (rest, next) ← readSlots n after
    pure (slot :: rest, next)

def readFrontier (cursor : Cursor) : Except Error (Frontier Node depth × Cursor) := do
  let (left, afterLeft) ← readOption cursor
  let (right, afterRight) ← readOption afterLeft
  -- A canonical CompactSize under 32 necessarily has the one-byte form.
  let (count, afterCount) ← readNat 1 afterRight
  if count ≥ depth then throw (.parentCount count)
  else do
    let (parents, next) ← readSlots count afterCount
    match left with
    | none =>
      if right.isNone && count == 0 then pure (none, next) else throw .invalidEmpty
    | some leaf =>
      let base := match right with
        | none => Bottom.tip (.even leaf)
        | some node => Bottom.tip (.odd leaf node)
      pure (some (assemble base parents (depth - 1)), next)

/-- The native reader accepts extra absent upper slots on an occupied tree. -/
def read (bytes : ByteArray) : Except Error (Frontier Node depth) := do
  let (frontier, next) ← readFrontier (start bytes)
  if next.position = bytes.size then pure frontier else throw .trailingBytes

/-- The maintained cache domain is writer-normalized; earlier import APIs are
not changed. In contrast, `read` exposes the broader adapter reader domain. -/
def decode (bytes : ByteArray) : Except Error (Frontier Node depth) := do
  let frontier ← read bytes
  if encode frontier = bytes then pure frontier else throw .nonCanonical

end Zcash.Pools.Sapling.NoteTree.Codec
