module

public import Zcash.Validation.Historical.NoteTreeOccurrenceSpec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeOccurrences

open Zcash.Pools.Orchard

def fromActions (pool : Pool) (tx : Nat) (flags : UInt8) :
    Nat → Nat → List WireV5.Action.View → List Occurrence → List Occurrence
  | _, _, [], rest => rest
  | index, position, action :: actions, rest =>
      entry pool tx index position flags action ::
        fromActions pool tx flags (index + 1) (position + 1) actions rest

def fromViews (pool : Pool) :
    Nat → Nat → List Zcash.Transaction.Supported.View → List Occurrence
  | _, _, [] => []
  | tx, position, view :: views =>
      match selected pool view with
      | none => fromViews pool (tx + 1) position views
      | some (bundle, tail) =>
          fromActions pool tx tail.flags 0 position bundle.actions
            (fromViews pool (tx + 1) (position + bundle.actions.length) views)

/-- Traverse an exact raw block view without projecting identities or native receipts. -/
def fromBlockView (pool : Pool) (parentCount : Nat) (view : Zcash.Block.Supported.View) : List Occurrence :=
  fromViews pool 0 parentCount view.transactions

/-- Flatten the retained original V5/V6 views in transaction and Action
order, assigning consecutive positions beginning at the owning parent count.
Source binding requires the full mixed projection certificate. This function
interprets raw `Hash32` fields only; it performs no Pallas field admission. -/
def fromOriginal (pool : Pool) (parentCount : Nat)
    (projection : MixedBlockProjection.Projection) : List Occurrence :=
  fromBlockView pool parentCount projection.view

end Zcash.Validation.Historical.NoteTreeOccurrences
