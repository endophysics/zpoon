module

public import Zcash.Validation.Historical.SaplingTreeOccurrenceSpec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeOccurrences

/-- Traverse physical output records directly, without intermediate output
records or ordinal-indexed functions. -/
def fromOutputs {α : Type} (tx format : Nat)
    (span : α → Zcash.Encoding.Fields.Span) (value : α → Zcash.Types.Hash32) :
    Nat → Nat → List α → List Occurrence → List Occurrence
  | _, _, [], rest => rest
  | index, position, output :: outputs, rest =>
      ⟨tx, format, index, cmuSpan (span output), value output, position⟩ ::
        fromOutputs tx format span value (index + 1) (position + 1) outputs rest

def fromViews : Nat → Nat → List Zcash.Transaction.Supported.View → List Occurrence
  | _, _, [] => []
  | tx, position, view :: views =>
      match view with
      | .v4 body =>
          fromOutputs tx 4 (·.span) (·.cmu) 0 position body.saplingOutputs
            (fromViews (tx + 1) (position + body.saplingOutputs.length) views)
      | .v5 body =>
          fromOutputs tx 5 (·.span) (·.cmu) 0 position body.sapling.outputs
            (fromViews (tx + 1) (position + body.sapling.outputs.length) views)
      | .v6 body =>
          fromOutputs tx 6 (·.span) (·.cmu) 0 position body.sapling.outputs
            (fromViews (tx + 1) (position + body.sapling.outputs.length) views)
      | _ => fromViews (tx + 1) position views

/-- The executable stream preserves transaction and output order and assigns
positions from the selected parent's count. -/
def fromBlockView (parentCount : Nat) (view : Zcash.Block.Supported.View) : List Occurrence :=
  fromViews 0 parentCount view.transactions

def fromOriginal (parentCount : Nat) (projection : MixedBlockProjection.Projection) : List Occurrence :=
  fromBlockView parentCount projection.view

end Zcash.Validation.Historical.SaplingTreeOccurrences
