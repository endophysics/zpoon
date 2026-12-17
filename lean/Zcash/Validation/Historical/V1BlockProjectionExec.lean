module

public import Zcash.Block.V1.Exec
public import Zcash.Validation.Historical.V1BlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V1BlockProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.BlockProjection

/-- Projection failures retain the stage at which they arose.  A wire failure
never becomes a native disagreement, and a historical ordinal bound is not a
V1 grammar failure. -/
inductive Error where
  | wire (error : Zcash.Block.V1.Error)
  | outputOrdinalRange (index : Nat)
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Tail-recursive projection of an already framed transaction sequence.  The
reversed accumulator preserves wire order at one final reverse, and each
field constructor consumes the exact shared restricted cursor without parsing
or copying its source bytes. -/
def projectTransactionsLoop (digests : Digests) : Nat → List Zcash.Transaction.V1.View →
    List Zcash.Validation.Historical.Transaction →
    Except Error (List Zcash.Validation.Historical.Transaction)
  | _, [], reversed => pure reversed.reverse
  | index, view :: views, reversed =>
      if bounded : view.outputs.length ≤ UInt32.size then
        projectTransactionsLoop digests (index + 1) views
          (Zcash.Validation.Historical.V1Projection.fields digests.transactionId
            (restrictedCursor view) view bounded :: reversed)
      else
        throw (.outputOrdinalRange index)

/-- Project every already-framed transaction in its original wire order. -/
def projectTransactions (digests : Digests) (index : Nat) (views : List Zcash.Transaction.V1.View) :
    Except Error (List Zcash.Validation.Historical.Transaction) :=
  projectTransactionsLoop digests index views []

/-- Derive a prefix block record and retain the framing view and exact endpoint.
All source boundaries come from the all-V1 block decoder. -/
def decodePrefix (digests : Digests) (cursor : Cursor) :
    Except Error ((Zcash.Primitives.Historical.Block × Zcash.Block.V1.View) × Cursor) := do
  let (view, next) ← (Zcash.Block.V1.decodePrefix cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure ((fields digests view transactions, view), next)

/-- Derive an exact whole-record projection from the supplied bounded payload. -/
def decodeExact (digests : Digests) (cursor : Cursor) :
    Except Error (Zcash.Primitives.Historical.Block × Zcash.Block.V1.View) := do
  let view ← (Zcash.Block.V1.decodeExact cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure (fields digests view transactions, view)

/-- Compare the complete supplied native record against the independently
Lean-derived record.  The returned value is always the derived record. -/
def check (digests : Digests) (cursor : Cursor) (native : Zcash.Primitives.Historical.Block) :
    Except Error Zcash.Primitives.Historical.Block := do
  let (block, _) ← decodeExact digests cursor
  if native = block then pure block else throw .nativeMismatch

end Zcash.Validation.Historical.V1BlockProjection
