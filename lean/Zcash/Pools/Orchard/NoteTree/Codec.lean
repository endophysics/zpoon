module

public import Zcash.Pools.Orchard.NoteTree.CodecSpec
public import Zcash.Encoding.Fields.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Codec

open Zcash.Encoding.Fields
open Statement (pallasQ)

/-- Local cache-format failures, not candidate consensus-rule rejections. -/
inductive Error where
  | zeroLength
  | tooLarge
  | truncated
  | outerTag (tag : Nat)
  | rightTag (tag : Nat)
  | nonCanonicalNode
  | positionOutOfRange (position : Nat)
  | parityMismatch (position tag : Nat)
  | compactSizeTag (tag : Nat)
  | ommerCount (expected actual : Nat)
  | trailingBytes
  deriving Repr, DecidableEq

def appendBottom (out : ByteArray) : Bottom → ByteArray
  | .even leaf => appendLE (appendLE out 32 leaf.val) 1 0
  | .odd left right => appendLE (appendLE (appendLE out 32 left.val) 1 1) 32 right.val

def appendUpper (out : ByteArray) : {h : Nat} → Tip Node (h + 1) → ByteArray
  | 0, _ => out
  | _ + 1, .left child => appendUpper out child
  | _ + 1, .right sibling child => appendLE (appendUpper out child) 32 sibling.val

/-- Total because the depth-indexed tip already enforces position, field and
ommer geometry. The writer emits into a single byte buffer. -/
def encode : Frontier Node depth → ByteArray
  | none => appendLE ByteArray.empty 1 0
  | some tip =>
      let base := bottom tip
      let count := upperCount tip
      let out := ByteArray.emptyWithCapacity (43 + 32 * (base.parity + count))
      let out := appendLE (appendLE out 1 1) 8 tip.position
      let out := appendBottom out base
      appendUpper (appendLE out 1 count) tip

def readNat (width : Nat) (cursor : Cursor) : Except Error (Nat × Cursor) :=
  (readLE width cursor).mapError fun _ => .truncated

def readNode (cursor : Cursor) : Except Error (Node × Cursor) := do
  let (value, next) ← readNat 32 cursor
  if bounded : value < pallasQ then
    pure (⟨value, bounded⟩, next)
  else
    throw .nonCanonicalNode

def readBottom (position : Nat) (cursor : Cursor) : Except Error (Bottom × Cursor) := do
  let (left, afterLeft) ← readNode cursor
  let (tag, afterTag) ← readNat 1 afterLeft
  if tag = 0 then
    if position % 2 = 0 then pure (.even left, afterTag)
    else throw (.parityMismatch position tag)
  else if tag = 1 then
    if position % 2 = 1 then
      let (right, next) ← readNode afterTag
      pure (.odd left right, next)
    else throw (.parityMismatch position tag)
  else
    throw (.rightTag tag)

/-- Descend from the highest bit of the upper position; consume a field only
on the ascent from a right child. No ommer vector or byte slices are allocated. -/
def readUpper (base : Tip Node 1) : (h pos : Nat) → Cursor →
    Except Error (Tip Node (h + 1) × Cursor)
  | 0, _, cursor => .ok (base, cursor)
  | h + 1, pos, cursor =>
      if capacity h ≤ pos then do
        let (child, afterChild) ← readUpper base h (pos - capacity h) cursor
        let (sibling, next) ← readNode afterChild
        pure (.right sibling child, next)
      else do
        let (child, next) ← readUpper base h pos cursor
        pure (.left child, next)

def readOccupied (h : Nat) (cursor : Cursor) : Except Error (Tip Node (h + 1) × Cursor) := do
  let (position, afterPos) ← readNat 8 cursor
  if capacity (h + 1) ≤ position then .error (.positionOutOfRange position)
  else do
    let (base, afterBottom) ← readBottom position afterPos
    let (count, afterCount) ← readNat 1 afterBottom
    let expected := upperBits h (position / 2)
    if 253 ≤ count then .error (.compactSizeTag count)
    else if count ≠ expected then .error (.ommerCount expected count)
    else readUpper base.tip h (position / 2) afterCount

def readFrontier (cursor : Cursor) : Except Error (Frontier Node depth × Cursor) := do
  let (tag, next) ← readNat 1 cursor
  if tag = 0 then pure (none, next)
  else if tag = 1 then
    let (tip, next) ← readOccupied (depth - 1) next
    pure (some tip, next)
  else
    throw (.outerTag tag)

/-- Check the fixed depth bound before reading a node or looking at a claimed
vector count, and require exact consumption of the input. -/
def decode (bytes : ByteArray) : Except Error (Frontier Node depth) :=
  if bytes.size = 0 then .error .zeroLength
  else if maxBytes < bytes.size then .error .tooLarge
  else do
    let (frontier, next) ← readFrontier (start bytes)
    if next.position = bytes.size then .ok frontier
    else .error .trailingBytes

end Zcash.Pools.Orchard.NoteTree.Codec
