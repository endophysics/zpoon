module

public import Zcash.Pools.Orchard.NoteTree.Spec
public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Codec

open Zcash.Encoding.Fields

/-- The SDK frontier-v1 format stores the level-zero pair separately from the
upper ommers. In the odd case the first field is the left sibling, not the tip. -/
inductive Bottom where
  | even (leaf : Node)
  | odd (left right : Node)
  deriving Repr

def Bottom.tip : Bottom → Tip Node 1
  | .even leaf => .left (.leaf leaf)
  | .odd left right => .right left (.leaf right)

def Bottom.parity : Bottom → Nat
  | .even _ => 0
  | .odd _ _ => 1

def bottom : {h : Nat} → Tip Node (h + 1) → Bottom
  | 0, .left (.leaf leaf) => .even leaf
  | 0, .right left (.leaf leaf) => .odd left leaf
  | _ + 1, .left child => bottom child
  | _ + 1, .right _ child => bottom child

/-- Number of past siblings at levels strictly above level zero. -/
def upperCount : {h : Nat} → Tip Node (h + 1) → Nat
  | 0, _ => 0
  | _ + 1, .left child => upperCount child
  | _ + 1, .right _ child => upperCount child + 1

/-- Number of occupied bits among the low `h` bits of the upper position
(the original position divided by two). A comparison against `2^h` reads the
high bit when the argument is bounded by `2^(h+1)`. -/
def upperBits : Nat → Nat → Nat
  | 0, _ => 0
  | h + 1, pos =>
    if capacity h ≤ pos then upperBits h (pos - capacity h) + 1 else upperBits h pos

/-- Zebra `Node::HashSer` uses a canonical little-endian Pallas base element. -/
def NodeBytes (node : Node) (cursor next : Cursor) : Prop := LESpec 32 cursor node.val next

/-- `Optional` uses a literal 0/1 byte, and `write_nonempty_frontier_v1` uses
its `Some` branch exactly at odd positions. -/
def BottomBytes : Bottom → Cursor → Cursor → Prop
  | .even leaf, cursor, next =>
      ∃ afterLeaf, NodeBytes leaf cursor afterLeaf ∧ LESpec 1 afterLeaf 0 next
  | .odd left right, cursor, next =>
      ∃ afterLeft afterTag, NodeBytes left cursor afterLeft ∧
        LESpec 1 afterLeft 1 afterTag ∧ NodeBytes right afterTag next

/-- The completed left siblings at the set position bits above level zero,
serialized in increasing level order. A left turn contributes no field. -/
def UpperBytes : {h : Nat} → Tip Node (h + 1) → Cursor → Cursor → Prop
  | 0, _, cursor, next => cursor = next
  | _ + 1, .left child, cursor, next => UpperBytes child cursor next
  | _ + 1, .right sibling child, cursor, next =>
      ∃ afterChild, UpperBytes child cursor afterChild ∧ NodeBytes sibling afterChild next

def start (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
def finish (bytes : ByteArray) : Cursor := ⟨bytes, bytes.size, bytes.size⟩

/-- Exact operational cache format: zcash_primitives 0.31.0 `write_frontier_v1`,
incrementalmerkletree 0.9.0 frontier geometry, zcash_encoding 0.5.0
`Optional`/`Vector`, and Zebra's Orchard `HashSer`. This is not the legacy RPC
format or a transaction-wire rule. Width one is the unique CompactSize width
for the 0–31 upper ommers. The exact endpoint and level-zero parity implement
native exact consumption plus writer normalization, not merely SDK reader success. -/
inductive Format (bytes : ByteArray) : Frontier Node depth → Prop where
  | empty : LESpec 1 (start bytes) 0 (finish bytes) → Format bytes none
  | occupied {tip : Tip Node depth} {afterTag afterPos afterBottom afterCount : Cursor} :
      LESpec 1 (start bytes) 1 afterTag →
      LESpec 8 afterTag tip.position afterPos →
      BottomBytes (bottom tip) afterPos afterBottom →
      LESpec 1 afterBottom (upperCount tip) afterCount →
      UpperBytes tip afterCount (finish bytes) → Format bytes (some tip)

/-- 1 outer tag + 8 position bytes + 1 right tag + 1 CompactSize byte +
33 field elements (the pair and all 31 upper ommers at position 0xffffffff). -/
def maxBytes : Nat := 1 + 8 + 1 + 1 + 32 * (depth + 1)

end Zcash.Pools.Orchard.NoteTree.Codec
