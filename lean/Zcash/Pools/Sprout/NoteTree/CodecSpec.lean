module

public import Zcash.Pools.Sprout.NoteTree.Codec

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree.Codec

open Zcash.Types Zcash.Encoding.Fields Zcash.Encoding.Words
/-- A mathematical projection of the two lower leaf slots of an occupied tree. -/
def Bottom.left : Bottom → Hash32
  | .even leaf | .odd leaf _ => leaf

def Bottom.right : Bottom → Option Hash32
  | .even _ => none
  | .odd _ node => some node

def Bottom.ofLeaves (left : Hash32) : Option Hash32 → Bottom
  | none => .even left
  | some right => .odd left right

def occupied (left : Hash32) (right : Option Hash32) (parents : List (Option Hash32)) : Tree :=
  some (assemble (Bottom.ofLeaves left right).tip parents (depth - 1))

/-- The raw node alphabet is all `Hash32`, without a field bound. -/
inductive OptionBytes : Option Hash32 → Cursor → Cursor → Prop where
  | absent : LESpec 1 cursor 0 next → OptionBytes none cursor next
  | present : LESpec 1 cursor 1 afterTag → Hash32WireSpec afterTag node next →
      OptionBytes (some node) cursor next

inductive SlotsBytes : List (Option Hash32) → Cursor → Cursor → Prop where
  | nil : SlotsBytes [] cursor cursor
  | cons : OptionBytes slot cursor after → SlotsBytes rest after next →
      SlotsBytes (slot :: rest) cursor next

/-- Wire grammar and interpretation on an exact cursor interval. A nonempty
reader vector may include redundant absent upper slots; empty trees may not. -/
inductive FrontierBytes : Tree → Cursor → Cursor → Prop where
  | empty : OptionBytes none first a → OptionBytes none a b →
      LESpec 1 b 0 last → FrontierBytes none first last
  | occupied {parents : List (Option Hash32)} :
      parents.length < depth → OptionBytes (some left) first a → OptionBytes right a b →
      LESpec 1 b parents.length c → SlotsBytes parents c last →
      FrontierBytes (Codec.occupied left right parents) first last

def Readable (bytes : ByteArray) (tree : Tree) : Prop :=
  FrontierBytes tree (start bytes) (finish bytes)

/-- Independent writer form: no absent slot after the highest present slot.
The empty encoding has exactly two absent leaves and a zero parent count. -/
inductive CanonicalBytes : Tree → Cursor → Cursor → Prop where
  | empty : OptionBytes none first a → OptionBytes none a b →
      LESpec 1 b 0 last → CanonicalBytes none first last
  | occupied {parents : List (Option Hash32)} :
      (parents.getLast? = none ∨ ∃ node, parents.getLast? = some (some node)) →
      parents.length < depth → OptionBytes (some left) first a → OptionBytes right a b →
      LESpec 1 b parents.length c → SlotsBytes parents c last →
      CanonicalBytes (Codec.occupied left right parents) first last

def Canonical (bytes : ByteArray) (tree : Tree) : Prop :=
  CanonicalBytes tree (start bytes) (finish bytes)

end Zcash.Pools.Sprout.NoteTree.Codec
