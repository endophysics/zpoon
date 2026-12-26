module

public import Zcash.Pools.Orchard.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Witness

/-- Siblings are ordered from the selected leaf toward the root. The index
alone determines child order; the path has no separately supplied directions. -/
structure Path (α : Type) where
  leaf : α
  siblings : List α
  root : α
  index : Nat
  deriving Repr, DecidableEq

/-- Read the sibling intervals of the independent padded reference tree.
At each split retain the selected half and take the reference root of the
opposite half; positions in the right half become local to that half. This
is a specification, not how the retained query obtains the roots. -/
def referenceSiblings (merge : Nat → α → α → α) (unfilled : α) :
    Nat → List α → Nat → List α
  | 0, _, _ => []
  | h + 1, leaves, i =>
    let left := leaves.take (capacity h)
    let right := leaves.drop (capacity h)
    if i < capacity h then
      referenceSiblings merge unfilled h left i ++ [interval merge unfilled h right]
    else
      referenceSiblings merge unfilled h right (i - capacity h) ++ [interval merge unfilled h left]

/-- Source-relative canonical inclusion, not a binding claim about a digest
or an authentication claim about an independently supplied path. -/
structure Inclusion (merge : Nat → α → α → α) (unfilled : α) (d : Nat)
    (leaves : List α) (i : Nat) (path : Path α) : Prop where
  index : path.index = i
  strict : i < leaves.length
  withinCapacity : leaves.length ≤ capacity d
  leaf : leaves[i]? = some path.leaf
  siblings : path.siblings = referenceSiblings merge unfilled d leaves i
  root : path.root = interval merge unfilled d leaves

end Zcash.Pools.Orchard.NoteTree.Witness
