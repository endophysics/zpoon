module

public import Zcash.Pools.Orchard.Statement.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree

/-- The node is the same canonical Pallas base element as a statement's
`cmx`. It carries no curve-point preimage or circuit witness. -/
abbrev Node := Statement.BaseField

def depth : Nat := 32

def capacity (height : Nat) : Nat := 2 ^ height

/-- Level 0 combines leaves. Layer 0 combines the two root children. -/
abbrev Level := Fin depth
abbrev Layer := Fin depth

def layer (level : Level) : Layer :=
  ⟨depth - 1 - level.val, by have := level.isLt; unfold depth at *; omega⟩

def uncommitted : Node := ⟨2, by decide⟩
def exceptional : Node := ⟨0, by decide⟩

def domain : String := "z.cash:Orchard-MerkleCRH"

def leBits (width value : Nat) : List Bool :=
  List.ofFn fun i : Fin width => value.testBit i.val

/-- `orchardmerklecrh`: the fields are not individually byte-aligned. -/
def sourceMessage (h : Layer) (left right : Node) : List Bool :=
  leBits 10 (depth - 1 - h.val) ++ leBits 255 left.val ++ leBits 255 right.val

/-- A named mathematical interpretation of the selected primitive. `none`
is the mathematical exceptional result, not a transport failure. -/
abbrev Sinsemilla := String → List Bool → Option Node

def compress (sinsemilla : Sinsemilla) (h : Layer) (left right : Node) : Node :=
  (sinsemilla domain (sourceMessage h left right)).getD exceptional

def combine (sinsemilla : Sinsemilla) (level : Level) (left right : Node) : Node :=
  compress sinsemilla (layer level) left right

/-- Total only outside the reference tree's explicitly bounded use of levels;
the executable per-node call itself carries `Fin depth`, with no fallback. -/
def referenceMerge (sinsemilla : Sinsemilla) (level : Nat) (left right : Node) : Node :=
  if h : level < depth then combine sinsemilla ⟨level, h⟩ left right else uncommitted

/-- Every compression call carries its semantic role and bounded level. -/
structure Call (α ρ : Type) (d : Nat) where
  role : ρ
  level : Fin d
  left : α
  right : α
  deriving DecidableEq

/-- The source tree over ordered leaves, independent of any frontier. At
height `h` this describes the interval of width `2^h` at the supplied
origin. The next `2^(h-1)` positions form the left child; unfilled
positions use the prescribed leaf. This definition is not executed by
validation. -/
def interval (merge : Nat → α → α → α) (unfilled : α) : Nat → List α → α
  | 0, leaves => leaves.headD unfilled
  | h + 1, leaves => merge h
      (interval merge unfilled h (leaves.take (capacity h)))
      (interval merge unfilled h (leaves.drop (capacity h)))

/-- The nonempty rightmost path. `left` means that the entire right sibling
is unfilled; `right` stores precisely the completed left sibling. -/
inductive Tip (α : Type) : Nat → Type where
  | leaf : α → Tip α 0
  | left : Tip α h → Tip α (h + 1)
  | right : α → Tip α h → Tip α (h + 1)
  deriving Repr

abbrev Frontier (α : Type) (height : Nat) := Option (Tip α height)

def Tip.position : Tip α h → Nat
  | .leaf _ => 0
  | .left child => child.position
  | @Tip.right _ h _ child => capacity h + child.position

def Frontier.count : Frontier α h → Nat
  | none => 0
  | some tip => tip.position + 1

/-- Stored left siblings summarize *complete* prefixes at their own height.
The final leaf remains explicit, even when equal to another leaf or `2`. -/
inductive Tip.Represents (merge : Nat → α → α → α) (unfilled : α) :
    Tip α h → List α → Prop where
  | leaf (value : α) : Represents merge unfilled (.leaf value) [value]
  | left : Represents merge unfilled child leaves → Represents merge unfilled (.left child) leaves
  | right {h : Nat} {child : Tip α h} {earlier later : List α} :
      earlier.length = capacity h → Represents merge unfilled child later →
      Represents merge unfilled (.right (interval merge unfilled h earlier) child) (earlier ++ later)

def Represents (merge : Nat → α → α → α) (unfilled : α) :
    Frontier α h → List α → Prop
  | none, leaves => leaves = []
  | some tip, leaves => tip.Represents merge unfilled leaves

end Zcash.Pools.Orchard.NoteTree
