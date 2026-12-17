module

public import Zcash.Block.Legacy.Exec
public import Zcash.Validation.Historical.LegacyBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.LegacyBlockProjection

open Zcash.Encoding.Fields (Cursor)

/-- Projection failures retain the stage at which they arose. -/
inductive Error where
  | wire (error : Zcash.Block.Legacy.Error)
  | outputOrdinalRange (index : Nat)
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Tail-recursive projection preserves wire order with one final reverse. Each
constructor consumes its exact shared restricted cursor without copying source
bytes. -/
def projectTransactionsLoop (digests : Digests) : Nat → List Zcash.Transaction.Legacy.View →
    List Zcash.Validation.Historical.Transaction →
    Except Error (List Zcash.Validation.Historical.Transaction)
  | _, [], reversed => pure reversed.reverse
  | index, view :: views, reversed =>
      if bounded : view.outputs.length ≤ UInt32.size then
        projectTransactionsLoop digests (index + 1) views
          (Zcash.Validation.Historical.LegacyProjection.fields digests.transactionId
            (restrictedCursor view) view bounded :: reversed)
      else
        throw (.outputOrdinalRange index)

/-- Project every already-framed transaction in original wire order. -/
def projectTransactions (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.Legacy.View) :
    Except Error (List Zcash.Validation.Historical.Transaction) :=
  projectTransactionsLoop digests index views []

/-- Derive a prefix block record and retain the framing view and exact endpoint.
All boundaries originate in the mixed block decoder. -/
def decodePrefix (digests : Digests) (cursor : Cursor) :
    Except Error ((Zcash.Primitives.Historical.Block × Zcash.Block.Legacy.View) × Cursor) := do
  let (view, next) ← (Zcash.Block.Legacy.decodePrefix cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure ((Zcash.Validation.Historical.BlockProjection.fields digests view transactions, view), next)

/-- Derive an exact whole-record projection from the supplied bounded payload. -/
def decodeExact (digests : Digests) (cursor : Cursor) :
    Except Error (Zcash.Primitives.Historical.Block × Zcash.Block.Legacy.View) := do
  let view ← (Zcash.Block.Legacy.decodeExact cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure (Zcash.Validation.Historical.BlockProjection.fields digests view transactions, view)

/-- Compare the complete supplied native record against the independently
Lean-derived record. The returned record is always that derived record. -/
def check (digests : Digests) (cursor : Cursor) (native : Zcash.Primitives.Historical.Block) :
    Except Error Zcash.Primitives.Historical.Block := do
  let (block, _) ← decodeExact digests cursor
  if native = block then pure block else throw .nativeMismatch

end Zcash.Validation.Historical.LegacyBlockProjection
