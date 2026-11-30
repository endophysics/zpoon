import Zcash.Block.Supported.Exec
import Zcash.Validation.Historical.SupportedBlockProjectionSpec

namespace Zcash.Validation.Historical.SupportedBlockProjection

open Zcash.Encoding.Fields (Cursor)

inductive Error where
  | wire (error : Zcash.Block.Supported.Error)
  | outputOrdinalRange (index : Nat)
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Tail-recursive projection preserves wire order with one final reverse and
uses each transaction's shared restricted cursor without copying source bytes. -/
def projectTransactionsLoop (digests : Digests) : Nat → List Zcash.Transaction.Supported.View →
    List Zcash.Validation.Historical.Transaction →
    Except Error (List Zcash.Validation.Historical.Transaction)
  | _, [], reversed => pure reversed.reverse
  | index, view :: views, reversed =>
      if bounded : view.outputs.length ≤ UInt32.size then
        projectTransactionsLoop digests (index + 1) views
          (Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
            (restrictedCursor view) view bounded :: reversed)
      else
        throw (.outputOrdinalRange index)

/-- Project every framed transaction in original wire order. -/
def projectTransactions (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.Supported.View) :
    Except Error (List Zcash.Validation.Historical.Transaction) :=
  projectTransactionsLoop digests index views []

/-- Derive a prefix block record while retaining the grammar's exact endpoint. -/
def decodePrefix (digests : Digests) (cursor : Cursor) :
    Except Error ((Zcash.Primitives.Historical.Block × Zcash.Block.Supported.View) × Cursor) := do
  let (view, next) ← (Zcash.Block.Supported.decodePrefix cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure ((Zcash.Validation.Historical.BlockProjection.fields digests view transactions, view), next)

/-- Derive an exact whole-record projection from one bounded supported payload. -/
def decodeExact (digests : Digests) (cursor : Cursor) :
    Except Error (Zcash.Primitives.Historical.Block × Zcash.Block.Supported.View) := do
  let view ← (Zcash.Block.Supported.decodeExact cursor).mapError Error.wire
  let transactions ← projectTransactions digests 0 view.transactions
  pure (Zcash.Validation.Historical.BlockProjection.fields digests view transactions, view)

/-- Compare the complete supplied native record to the independently derived
record, returning only the latter on agreement. -/
def check (digests : Digests) (cursor : Cursor) (native : Zcash.Primitives.Historical.Block) :
    Except Error Zcash.Primitives.Historical.Block := do
  let (block, _) ← decodeExact digests cursor
  if native = block then pure block else throw .nativeMismatch

end Zcash.Validation.Historical.SupportedBlockProjection
