module

public import Zcash.Encoding.Words.Spec
public import Zcash.Pools.Orchard.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree.Codec

open Zcash.Types Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Pools.Orchard.NoteTree (Tip Frontier)

/-- Interpret the source slots independently of the parser and its `Bottom`
representation. At each height a present slot is a completed left subtree;
both an absent slot and the end of the vector mean an empty right subtree. -/
def sourcePath (left : Hash32) (right : Option Hash32) (parents : List (Option Hash32)) :
    (h : Nat) → Tip Hash32 (h + 1)
  | 0 => match right with
    | none => .left (.leaf left)
    | some node => .right left (.leaf node)
  | h + 1 =>
    let child := sourcePath left right parents h
    match parents[h]? with
    | some (some node) => .right node child
    | _ => .left child

def occupied (left : Hash32) (right : Option Hash32) (parents : List (Option Hash32)) :
    Frontier Hash32 29 :=
  some (sourcePath left right parents 28)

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
inductive FrontierBytes : Frontier Hash32 29 → Cursor → Cursor → Prop where
  | empty : OptionBytes none first a → OptionBytes none a b →
      LESpec 1 b 0 last → FrontierBytes none first last
  | occupied {parents : List (Option Hash32)} :
      parents.length < 29 → OptionBytes (some left) first a → OptionBytes right a b →
      LESpec 1 b parents.length c → SlotsBytes parents c last →
      FrontierBytes (Codec.occupied left right parents) first last

def Readable (bytes : ByteArray) (tree : Frontier Hash32 29) : Prop :=
  FrontierBytes tree ⟨bytes, 0, bytes.size⟩ ⟨bytes, bytes.size, bytes.size⟩

/-- Independent writer form: no absent slot after the highest present slot.
The empty encoding has exactly two absent leaves and a zero parent count. -/
inductive CanonicalBytes : Frontier Hash32 29 → Cursor → Cursor → Prop where
  | empty : OptionBytes none first a → OptionBytes none a b →
      LESpec 1 b 0 last → CanonicalBytes none first last
  | occupied {parents : List (Option Hash32)} :
      (parents.getLast? = none ∨ ∃ node, parents.getLast? = some (some node)) →
      parents.length < 29 → OptionBytes (some left) first a → OptionBytes right a b →
      LESpec 1 b parents.length c → SlotsBytes parents c last →
      CanonicalBytes (Codec.occupied left right parents) first last

def Canonical (bytes : ByteArray) (tree : Frontier Hash32 29) : Prop :=
  CanonicalBytes tree ⟨bytes, 0, bytes.size⟩ ⟨bytes, bytes.size, bytes.size⟩

end Zcash.Pools.Sprout.NoteTree.Codec
