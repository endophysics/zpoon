module

public import Zcash.Types
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Orchard.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree

open Zcash.Types Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Pools.Orchard.NoteTree (Tip Frontier)

def depth : Nat := 29

def capacity : Nat := 2 ^ depth

/-- An empty tree or the typed rightmost path. The path stores exactly one
left sibling at each level where the rightmost occupied position turns right. -/
abbrev Tree := Frontier Hash32 depth

/-- Failures in a supplied representation are separate from physical capacity. -/
inductive Error where
  | truncated
  | invalidOption (tag : Nat)
  | parentCount (count : Nat)
  | invalidEmpty
  | trailingBytes
  | countMismatch
  | rootMismatch
  | capacity
  deriving Repr, DecidableEq

namespace Codec

/-- The two independently tagged leaf slots of an occupied tree. -/
inductive Bottom where
  | even (leaf : Hash32)
  | odd (left right : Hash32)
  deriving Repr, DecidableEq

def Bottom.tip : Bottom → Tip Hash32 1
  | .even leaf => .left (.leaf leaf)
  | .odd left right => .right left (.leaf right)

def Bottom.left : Bottom → Hash32
  | .even leaf | .odd leaf _ => leaf

def Bottom.right : Bottom → Option Hash32
  | .even _ => none
  | .odd _ node => some node

def Bottom.ofLeaves (left : Hash32) : Option Hash32 → Bottom
  | none => .even left
  | some right => .odd left right

/-- Descend from the highest level collecting increasing-level parent slots.
Skip only the initial absent upper levels. The result shares its accumulated
suffix at every recursive step; it needs no reversal or repeated append. -/
def parts : {h : Nat} → Tip Hash32 (h + 1) → List (Option Hash32) →
    Bottom × List (Option Hash32)
  | 0, .left (.leaf leaf), parents => (.even leaf, parents)
  | 0, .right left (.leaf right), parents => (.odd left right, parents)
  | _ + 1, .left child, [] => parts child []
  | _ + 1, .left child, parent :: rest => parts child (none :: parent :: rest)
  | _ + 1, .right sibling child, parents => parts child (some sibling :: parents)

/-- Inverse geometry. Missing high slots are absent, as are explicit `none`s. -/
def assemble (base : Tip Hash32 1) (parents : List (Option Hash32)) :
    (h : Nat) → Tip Hash32 (h + 1)
  | 0 => base
  | h + 1 =>
    let child := assemble base parents h
    match parents[h]? with
    | some (some node) => .right node child
    | _ => .left child

def occupied (left : Hash32) (right : Option Hash32) (parents : List (Option Hash32)) : Tree :=
  some (assemble (Bottom.ofLeaves left right).tip parents (depth - 1))

def appendOption (out : ByteArray) : Option Hash32 → ByteArray
  | none => appendLE out 1 0
  | some node => Hash32.appendWireBytes (appendLE out 1 1) node

def appendSlots (out : ByteArray) (parents : List (Option Hash32)) : ByteArray :=
  parents.foldl appendOption out

def writeOccupied (base : Bottom) (parents : List (Option Hash32)) : ByteArray :=
  let out := appendOption (appendOption ByteArray.empty (some base.left)) base.right
  appendSlots (appendLE out 1 parents.length) parents

def readNat (width : Nat) (cursor : Cursor) : Except Error (Nat × Cursor) :=
  (readLE width cursor).mapError fun _ => .truncated

def readOption (cursor : Cursor) : Except Error (Option Hash32 × Cursor) := do
  let (tag, afterTag) ← readNat 1 cursor
  if tag = 0 then pure (none, afterTag)
  else if tag = 1 then
    let (node, next) ← (readHash32 afterTag).mapError fun _ => .truncated
    pure (some node, next)
  else throw (.invalidOption tag)

def readSlots : Nat → Cursor → Except Error (List (Option Hash32) × Cursor)
  | 0, cursor => .ok ([], cursor)
  | n + 1, cursor => do
    let (slot, after) ← readOption cursor
    let (rest, next) ← readSlots n after
    pure (slot :: rest, next)

def start (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
def finish (bytes : ByteArray) : Cursor := ⟨bytes, bytes.size, bytes.size⟩

/-- CDataStream geometry, not `write_frontier_v1`. Any canonical CompactSize
below 29 is a single byte. Every 32-byte node is admitted. -/
def readFrontier (cursor : Cursor) : Except Error (Tree × Cursor) := do
  let (left, afterLeft) ← readOption cursor
  let (right, afterRight) ← readOption afterLeft
  let (n, afterCount) ← readNat 1 afterRight
  if n ≥ depth then throw (.parentCount n)
  else do
    let (parents, next) ← readSlots n afterCount
    match left with
    | none =>
      if right.isNone && n == 0 then pure (none, next) else throw .invalidEmpty
    | some leaf => pure (occupied leaf right parents, next)

end Codec

open Codec

/-- The selected canonical writer omits every absent slot above the last
present parent. Parsing does not require this shortest form. -/
def encode : Tree → ByteArray
  | none => appendLE (appendOption (appendOption ByteArray.empty none) none) 1 0
  | some tip =>
    let (base, parents) := parts tip []
    writeOccupied base parents

/-- The first-party Rust adapter admits redundant absent upper slots on an
occupied tree. The entire cache must have been consumed. -/
def read (bytes : ByteArray) : Except Error Tree := do
  let (tree, next) ← readFrontier (start bytes)
  if next.position = bytes.size then pure tree else throw .trailingBytes

end Zcash.Pools.Sprout.NoteTree
