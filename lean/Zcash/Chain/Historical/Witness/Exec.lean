module

public import Zcash.Chain.Historical.Witness.Spec
public import Zcash.Chain.Historical.Witness.IntervalExec
public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Pools.Orchard.NoteTree.Witness.Exec

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Validation.Historical Zcash.Types
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.NoteTree (Node Sinsemilla depth uncommitted referenceMerge)
open Zcash.Pools.Orchard.Statement (decodeBase)
open ShieldedHistory
open CheckedHistory (AcceptedOccurrence)
open ActionAuthorization (Pool)

variable {s : Sinsemilla}

def current (s : Sinsemilla) (pool : Pool) (path : Branch.Path) : Scope s :=
  ⟨path.state.profile, pool, Branch.occurrences path⟩

/-- No clamping: in particular an unavailable cut cannot yield an empty proof. -/
def Scope.select (scope : Scope s) (k : Nat) : Option (Scope s) :=
  if k ≤ scope.cut then some { scope with blocks := scope.blocks.take k } else none

def Scope.interval (scope : Scope s) (a b : Nat) (key : Hash32) :=
  query scope.pool scope.blocks a b key

/-- Transport a checked certificate, not raw request metadata. Only the exact
prefix ending at `b` is needed. No nullifier scan or digest test occurs. -/
def transport (left right : Scope s) {a b key}
    (cert : Certificate left.pool left.blocks a b key) : Option (Certificate right.pool right.blocks a b key) :=
  if same : Shared left right b then
    some ⟨cert.absent.1, same.2.2.2.1, by
      intro i block lo hi found
      have eq := congrArg (fun xs => xs[i]?) same.2.2.2.2
      simp only [List.getElem?_take_of_lt hi] at eq
      rw [← same.2.1]
      exact cert.absent.2.2 i block lo hi (eq.trans found)⟩
  else none

abbrev Snapshot := NoteTree.Witness.Store Node depth

def seed (s : Sinsemilla) : Snapshot := NoteTree.Witness.empty (referenceMerge s) uncommitted depth

/-- Only use canonical encoded commitments. A malformed supplied occurrence,
like a batch over capacity, cannot publish a partially updated snapshot. -/
def extend (s : Sinsemilla) (pool : Pool) (tree : Snapshot) (extra : List AcceptedOccurrence) : Option Snapshot := do
  let leaves ← (commitments pool extra).mapM decodeBase
  NoteTree.Witness.append (referenceMerge s) tree leaves

def push (s : Sinsemilla) (pool : Pool) (tree : Snapshot) (next : AcceptedOccurrence) : Option Snapshot :=
  extend s pool tree [next]

def rebuild (s : Sinsemilla) (pool : Pool) (blocks : List AcceptedOccurrence) : Option Snapshot := do
  let leaves ← (commitments pool blocks).mapM decodeBase
  NoteTree.Witness.build (referenceMerge s) uncommitted depth leaves

/-- Low-level supplied-store read. `rebuild ... = some tree` or the retained
observer invariant is required, not just equality of counts/roots. -/
def locate (scope : Scope s) (tree : Snapshot) (i : Nat) : Option Located := do
  let path ← NoteTree.Witness.lookup tree i
  let event ← (events scope.pool scope.blocks)[i]?
  return ⟨event, path⟩

/-- This is a persistent source cursor, not a cryptographic proof object. -/
structure Tracked (s : Sinsemilla) where
  scope : Scope s
  tree : Snapshot
  witness : Located

def track (scope : Scope s) (i : Nat) : Option (Tracked s) := do
  let tree ← rebuild s scope.pool scope.blocks
  return ⟨scope, tree, ← locate scope tree i⟩

/-- Validate an untrusted occurrence and path against the exact selected
original source, including every sibling. No digest-only admission. -/
def recheck (scope : Scope s) (i : Nat) (offered : Located) : Bool :=
  (track scope i).any fun expected => decide (expected.witness = offered)

/-- Refresh an existing position. Only `extra` is decoded/inserted. Keep the
original event, read the updated path in 32 steps, and extend the source
spine. The controller observer instead shares checkpoint tails. -/
def Tracked.update (old : Tracked s) (extra : List AcceptedOccurrence) : Option (Tracked s) := do
  let tree ← extend s old.scope.pool old.tree extra
  let path ← NoteTree.Witness.lookup tree old.witness.path.index
  return ⟨{ old.scope with blocks := old.scope.blocks ++ extra }, tree, ⟨old.witness.event, path⟩⟩

/-- A new creation's position is relative to the prior *actual* leaf count. -/
def Tracked.added (old : Tracked s) (extra : List AcceptedOccurrence) (offset : Nat) : Option (Tracked s) := do
  let tree ← extend s old.scope.pool old.tree extra
  let scope := { old.scope with blocks := old.scope.blocks ++ extra }
  return ⟨scope, tree, ← locate scope tree (old.tree.count + offset)⟩

end Zcash.Chain.Historical.Witness
