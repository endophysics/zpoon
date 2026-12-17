module

public import Zcash.Block.Supported.Spec

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeOccurrences

open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Orchard
open Zcash.Types (Hash32)

inductive Pool where
  | orchard
  | ironwood
  deriving DecidableEq, Repr

/-- One serialized Action's commitment. The span indexes the retained original
block bytes, not a copied field or a re-encoded transaction. -/
structure Occurrence where
  pool : Pool
  transactionIndex : Nat
  actionIndex : Nat
  cmxSpan : Span
  value : Hash32
  flags : UInt8
  position : Nat
  deriving DecidableEq

/-- Select the owning physical Action component, never the other pool. -/
def component (pool : Pool) : Zcash.Transaction.Supported.View → Option WireV5.View
  | .v5 view => match pool with
    | .orchard => some view.orchard
    | .ironwood => none
  | .v6 view => match pool with
    | .orchard => some view.orchard
    | .ironwood => some view.ironwood
  | _ => none

/-- Three 32-byte fields precede `cmx` in every selected physical Action. -/
def cmxSpan (action : WireV5.Action.View) : Span :=
  ⟨action.span.start + 96, action.span.start + 128⟩

def entry (pool : Pool) (tx index position : Nat) (flags : UInt8)
    (action : WireV5.Action.View) : Occurrence :=
  ⟨pool, tx, index, cmxSpan action, action.cmx, flags, position⟩

/-- The selected component has a tail exactly when it has Actions on the
wire. Retain the complete raw flag byte without selecting enabled Actions. -/
def selected (pool : Pool) (view : Zcash.Transaction.Supported.View) :
    Option (WireV5.View × WireV5.Tail.View) := do
  let view ← component pool view
  let tail ← view.tail
  pure (view, tail)

def actionSites (pool : Pool) (tx : Nat) (flags : UInt8)
    (actions : List WireV5.Action.View) (start : Nat := 0) : List (Nat → Occurrence) :=
  (actions.zipIdx start).map fun (action, index) position => entry pool tx index position flags action

def sourceSites (pool : Pool) (start : Nat)
    (views : List Zcash.Transaction.Supported.View) : List (Nat → Occurrence) :=
  (views.zipIdx start).flatMap fun (view, tx) =>
    match selected pool view with
    | none => []
    | some (bundle, tail) => actionSites pool tx tail.flags bundle.actions

def place (position : Nat) (sites : List (Nat → Occurrence)) : List Occurrence :=
  (sites.zipIdx position).map fun (make, index) => make index

/-- Independently enumerate the original transaction and Action ordinals,
then number the flattened sites starting from the parent count. -/
def orderedSource (pool : Pool) (parentCount : Nat) (view : Zcash.Block.Supported.View) : List Occurrence :=
  place parentCount (sourceSites pool 0 view.transactions)

/-- The two original ordinals select precisely the supplied Action in the
owning serialized component. -/
def OriginalSite (pool : Pool) (view : Zcash.Block.Supported.View)
    (tx index : Nat) (tail : WireV5.Tail.View) (action : WireV5.Action.View) : Prop :=
  ∃ transaction bundle, view.transactions[tx]? = some transaction ∧
    selected pool transaction = some (bundle, tail) ∧ bundle.actions[index]? = some action

end Zcash.Validation.Historical.NoteTreeOccurrences
