module

public import Zcash.Chain.Historical.Witness.Exec
public import Zcash.Chain.Historical.Witness.ObserverExec

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Validation.Historical Zcash.Types
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open ActionAuthorization (Pool)

/-- Use one instance per pool, tied to the same controller. Genesis and every
published occurrence after it have their own persistent tree checkpoint. -/
abbrev Retained (s : Sinsemilla) (pool : Pool) (owner : Nat) (c : Branch.Controller) :=
  Observer.Store (s, pool) owner (seed s) (push s pool) c

variable {s : Sinsemilla} {pool : Pool} {owner : Nat} {c : Branch.Controller}

def retain (s : Sinsemilla) (pool : Pool) (owner : Nat) (c : Branch.Controller) :
    Option (Retained s pool owner c) := Observer.build (s, pool) owner (seed s) (push s pool) c

/-- `none` is unavailable data. Absence and presence are only answers on a
successfully selected cut. No result or failure alters the controller. -/
structure View (s : Sinsemilla) where
  scope : Scope s
  tree : Snapshot

def view (store : Retained s pool owner c) (k : Nat) : Option (View s) := do
  let tree ← Observer.select store k
  let scope ← (current s pool c.active).select k
  return ⟨scope, tree⟩

def View.atPosition (v : View s) (i : Nat) : Option (Tracked s) := do
  return ⟨v.scope, v.tree, ← locate v.scope v.tree i⟩

/-- A raw interval answer has a proof indexed by the exact list. This wrapper
also indexes that answer by the selected deployment and fixed interpretation. -/
structure Answer (scope : Scope s) (a b : Nat) (key : Hash32) where
  result : IntervalResult scope.pool scope.blocks a b key

def View.interval (v : View s) (a b : Nat) (key : Hash32) : Answer v.scope a b key :=
  ⟨v.scope.interval a b key⟩

/-- The selected position and scope are checked before using its snapshot.
Session identity is a local capability; it is not derived from a root. -/
def liveView (store : Retained s pool owner c) (key : Observer.LiveHandle (s, pool)) : Option (View s) :=
  if Observer.live store key then view store key.cut else none

end Zcash.Chain.Historical.Witness
