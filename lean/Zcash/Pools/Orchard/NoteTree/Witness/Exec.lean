module

public import Zcash.Pools.Orchard.NoteTree.Witness.Spec
public import Zcash.Pools.Orchard.NoteTree.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree.Witness

/-- A populated subtree retains its children and cached root. Empty subtrees
have no descendants in the store, and all use the same height-indexed table. -/
inductive Tree (α : Type) : Nat → Type where
  | empty : Tree α h
  | leaf : α → Tree α 0
  | fork : α → Tree α h → Tree α h → Tree α (h + 1)

/-- The selected depth is part of the type. The tree and padding table are
immutable, so retained cuts share subtrees that were not changed. -/
structure Store (α : Type) (d : Nat) where
  tree : Tree α d
  emptyRoots : EmptyRoots α d
  count : Nat
  bound : count ≤ capacity d

def Tree.root (tree : Tree α h) (empty : EmptyRoots α h) : α :=
  match tree with
  | .empty => empty.root
  | .leaf value | .fork value _ _ => value

def Store.root (store : Store α d) : α := store.tree.root store.emptyRoots

def Tree.left : Tree α (h + 1) → Tree α h
  | .empty => .empty
  | .fork _ left _ => left

def Tree.right : Tree α (h + 1) → Tree α h
  | .empty => .empty
  | .fork _ _ right => right

/-- One write at a known position. Each positive-height step descends into
exactly one child, reads the other's cached root, and calls `merge` once.
At height `h` this reconstructs `h` forks and one explicit leaf, with
exactly `h` compressions. It does not traverse any sibling; empty roots
come from the shared table. `append` writes at the checked leaf count. -/
def Tree.put (merge : Nat → α → α → α) :
    {h : Nat} → EmptyRoots α h → Tree α h → Nat → α → Tree α h
  | 0, _, _, _, value => .leaf value
  | h + 1, .fork _ lower, tree, i, value =>
    let width := 1 <<< h
    if i < width then
      let left := put merge lower tree.left i value
      let right := tree.right
      .fork (merge h (left.root lower) (right.root lower)) left right
    else
      let left := tree.left
      let right := put merge lower tree.right (i - width) value
      .fork (merge h (left.root lower) (right.root lower)) left right

/-- Visits one node per level and makes no compression calls. Prepending
siblings on descent already puts them in leaf-to-root order. -/
def Tree.read : {h : Nat} → EmptyRoots α h → Tree α h → Nat → List α → Option (α × List α)
  | _, _, .empty, _, _ => none
  | 0, _, .leaf value, _, siblings => some (value, siblings)
  | h + 1, .fork _ lower, .fork _ left right, i, siblings =>
    let width := 1 <<< h
    if i < width then
      read lower left i (right.root lower :: siblings)
    else
      read lower right (i - width) (left.root lower :: siblings)

/-- The count check excludes padded positions even if their node values
coincide with values of actual leaves. -/
def lookup (store : Store α d) (i : Nat) : Option (Path α) := do
  if i < store.count then
    let (leaf, siblings) ← store.tree.read store.emptyRoots i []
    pure ⟨leaf, siblings, store.root, i⟩
  else none

def Store.push (merge : Nat → α → α → α) (store : Store α d) (value : α)
    (space : store.count < capacity d) : Store α d :=
  ⟨Tree.put merge store.emptyRoots store.tree store.count value,
    store.emptyRoots, store.count + 1, space⟩

def appendSteps (merge : Nat → α → α → α) (store : Store α d) :
    (extra : List α) → store.count + extra.length ≤ capacity d → Store α d
  | [], _ => store
  | value :: more, bound =>
    appendSteps merge (store.push merge value (by simp at bound; omega)) more
      (by simp [Store.push] at bound ⊢; omega)

/-- Reject an oversized batch before copying nodes or invoking compression.
For a fitting batch there is one path copy per leaf, using the old store
and sharing the empty-root table. -/
def append (merge : Nat → α → α → α) (store : Store α d) (extra : List α) : Option (Store α d) :=
  if bound : store.count + extra.length ≤ capacity d then some (appendSteps merge store extra bound)
  else none

/-- At initialization only, compute all empty subtree roots with one
compression per positive height. There is no allocation proportional to
capacity. -/
def empty (merge : Nat → α → α → α) (unfilled : α) (d : Nat) : Store α d :=
  let emptyRoots := Plan.eval (fun l : Fin d => merge l.val)
    (EmptyRoots.build () unfilled d (Nat.le_refl d))
  ⟨.empty, emptyRoots, 0, Nat.zero_le _⟩

/-- Precheck capacity before initializing even the empty-root table. -/
def build (merge : Nat → α → α → α) (unfilled : α) (d : Nat) (leaves : List α) : Option (Store α d) :=
  if bound : leaves.length ≤ capacity d then
    some (appendSteps merge (empty merge unfilled d) leaves (Nat.zero_add _ ▸ bound))
  else none

def Path.reconstruct (merge : Nat → α → α → α) : Nat → Nat → α → List α → Option α
  | 0, _, leaf, [] => some leaf
  | h + 1, i, leaf, sibling :: rest =>
    let width := 1 <<< h
    if i < width then
      (reconstruct merge h i leaf rest).map fun left => merge h left sibling
    else
      (reconstruct merge h (i - width) leaf rest).map fun right => merge h sibling right
  | _, _, _, _ => none

/-- A low-level root-equation computation. This checks depth and index
geometry, not membership in any source history. Compare the result to the
chosen root to check the equation. -/
def Path.recomputeRoot (merge : Nat → α → α → α) (d : Nat) (path : Path α) : Option α :=
  if path.index < (1 <<< d) then Path.reconstruct merge d path.index path.leaf path.siblings.reverse
  else none

end Zcash.Pools.Orchard.NoteTree.Witness
