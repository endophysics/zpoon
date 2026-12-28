module

public import Zcash.Pools.Sprout.NoteTree.Codec
public import Zcash.Pools.Sprout.NoteTree.Compression
public import Zcash.Pools.Orchard.NoteTree.Exec

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree

open Zcash.Types
open Zcash.Pools.Orchard.NoteTree (EmptyRoots Plan Frontier appendMany)

/-- The Sprout uncommitted position is the all-zero raw node. -/
def uncommitted : Hash32 := 0

def empty : Tree := none

def count (tree : Tree) : Nat := Frontier.count tree

/-- The layer parameter of `MerkleCRH^Sprout` has no effect. -/
def merge (_level : Fin depth) : Hash32 → Hash32 → Hash32 := compress

/-- Closed table shared across root computations. Each level derives from
its predecessor using exactly the same compression as occupied subtrees. -/
def emptyRoots : EmptyRoots Hash32 depth :=
  Plan.eval merge (EmptyRoots.build () uncommitted depth (Nat.le_refl _))

def root (tree : Tree) : Hash32 :=
  Plan.eval merge (Frontier.root () emptyRoots tree)

/-- Check the claimed geometry and raw root of one supplied cache. This does
not authenticate the cache's ancestry. -/
def checked (claimedRoot : Hash32) (frontier : ByteArray) (leafCount : Nat) : Except Error Tree := do
  let tree ← read frontier
  if count tree ≠ leafCount then throw .countMismatch
  else if root tree ≠ claimedRoot then throw .rootMismatch
  else pure tree

/-- Local base check for the original-byte supported route. It derives the
root from the fixed empty tree, not from a native result or a profile label. -/
def emptyMatches (claimedRoot : Hash32) (frontier : ByteArray) : Bool :=
  decide (claimedRoot = root empty) && decide (frontier = encode empty)

/-- Capacity is checked before performing carries. Intermediate roots are not
computed or materialized; each append changes only its rightmost path. -/
def append (tree : Tree) (leaves : List Hash32) : Except Error Tree :=
  match Plan.eval merge (appendMany (fun _ => ()) tree leaves) with
  | none => .error .capacity
  | some next => .ok next

end Zcash.Pools.Sprout.NoteTree
