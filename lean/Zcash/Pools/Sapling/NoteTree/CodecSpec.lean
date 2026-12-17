module

public import Zcash.Pools.Sapling.NoteTree.Spec
public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree.Codec

open Zcash.Encoding.Fields
open Zcash.Pools.Orchard.NoteTree (Tip Frontier)

/-- The two separately serialized leaf slots of a nonempty frontier. -/
inductive Bottom where
  | even (leaf : Node)
  | odd (left right : Node)
  deriving Repr, DecidableEq

def Bottom.tip : Bottom → Tip Node 1
  | .even leaf => .left (.leaf leaf)
  | .odd left right => .right left (.leaf right)

def bottom : {h : Nat} → Tip Node (h + 1) → Bottom
  | 0, .left (.leaf leaf) => .even leaf
  | 0, .right left (.leaf right) => .odd left right
  | _ + 1, .left child => bottom child
  | _ + 1, .right _ child => bottom child

/-- One slot per level, in increasing level order. Absent levels remain
explicit until the writer removes only the trailing absent slots. -/
def slots : {h : Nat} → Tip Node (h + 1) → List (Option Node)
  | 0, _ => []
  | _ + 1, .left child => slots child ++ [none]
  | _ + 1, .right sibling child => slots child ++ [some sibling]

def shortestSlots (tip : Tip Node (h + 1)) : List (Option Node) :=
  ((slots tip).reverse.dropWhile Option.isNone).reverse

/-- Inverse geometry, padding missing upper slots with absent levels. -/
def assemble (base : Tip Node 1) (parents : List (Option Node)) :
    (h : Nat) → Tip Node (h + 1)
  | 0 => base
  | h + 1 =>
    let child := assemble base parents h
    match parents[h]? with
    | some (some node) => .right node child
    | _ => .left child

def start (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
def finish (bytes : ByteArray) : Cursor := ⟨bytes, bytes.size, bytes.size⟩

def NodeBytes (node : Node) (cursor next : Cursor) : Prop :=
  LESpec 32 cursor node.val next

inductive OptionBytes : Option Node → Cursor → Cursor → Prop where
  | absent : LESpec 1 cursor 0 next → OptionBytes none cursor next
  | present : LESpec 1 cursor 1 afterTag → NodeBytes node afterTag next →
      OptionBytes (some node) cursor next

inductive SlotsBytes : List (Option Node) → Cursor → Cursor → Prop where
  | nil : SlotsBytes [] cursor cursor
  | cons : OptionBytes slot cursor after → SlotsBytes rest after next →
      SlotsBytes (slot :: rest) cursor next

/-- Selected first-party Rust reader. Empty trees must have no right leaf and
no parent slots. Nonempty trees admit extra absent slots, but never 32 slots.
The terminal cursor is exact; no trailing bytes are accepted. -/
inductive Readable (bytes : ByteArray) : Frontier Node depth → Prop where
  | empty {a b : Cursor} : OptionBytes none (start bytes) a →
      OptionBytes none a b → LESpec 1 b 0 (finish bytes) → Readable bytes none
  | occupied {left : Node} {right : Option Node} {parents : List (Option Node)}
      {a b c : Cursor} : parents.length < depth →
      OptionBytes (some left) (start bytes) a → OptionBytes right a b →
      LESpec 1 b parents.length c → SlotsBytes parents c (finish bytes) →
      Readable bytes (some (assemble (match right with
        | none => Bottom.tip (.even left)
        | some node => Bottom.tip (.odd left node)) parents (depth - 1)))

/-- Writer normal form: the Rust reader's domain restricted to the shortest
extent, i.e. no absent slot after its final present parent. -/
inductive Format (bytes : ByteArray) : Frontier Node depth → Prop where
  | empty {a b : Cursor} : OptionBytes none (start bytes) a →
      OptionBytes none a b → LESpec 1 b 0 (finish bytes) → Format bytes none
  | occupied {tip : Tip Node depth} {a b c : Cursor} :
      OptionBytes (some (match bottom tip with | .even l => l | .odd l _ => l)) (start bytes) a →
      OptionBytes (match bottom tip with | .even _ => none | .odd _ r => some r) a b →
      LESpec 1 b (shortestSlots tip).length c →
      SlotsBytes (shortestSlots tip) c (finish bytes) → Format bytes (some tip)

end Zcash.Pools.Sapling.NoteTree.Codec
