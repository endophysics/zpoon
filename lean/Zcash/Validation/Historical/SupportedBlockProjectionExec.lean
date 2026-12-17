module

public import Zcash.Block.Supported.Exec
public import Zcash.Validation.Historical.SupportedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedBlockProjection

open Zcash.Encoding.Fields (Cursor)

inductive Error where
  | wire (error : Zcash.Block.Supported.Error)
  | unsupportedIdentity (index : Nat)
  | outputOrdinalRange (index : Nat)
  | nativeMismatch
  deriving DecidableEq, Repr

/-- The first represented transaction outside the pre-V5 identity domain. -/
def firstUnsupportedIdentity : Nat → List Zcash.Transaction.Supported.View → Option Nat
  | _, [] => none
  | index, view :: views =>
      if Zcash.Transaction.Identity.PreV5.IdentityDomain view then
        firstUnsupportedIdentity (index + 1) views
      else
        some index

/-- Tail-recursive projection preserves wire order with one final reverse and
uses each transaction's shared restricted cursor without copying source bytes. -/
def projectTransactionsLoop (digests : Digests) : Nat → List Zcash.Transaction.Supported.View →
    List Zcash.Validation.Historical.Transaction →
    Except Error (List Zcash.Validation.Historical.Transaction)
  | _, [], reversed => pure reversed.reverse
  | index, view :: views, reversed =>
      if domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view then
        if bounded : view.outputs.length ≤ UInt32.size then
          projectTransactionsLoop digests (index + 1) views
            (Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
              (restrictedCursor view) view domain bounded :: reversed)
        else
          throw (.outputOrdinalRange index)
      else
        throw (.unsupportedIdentity index)

/-- Project every framed transaction in original wire order. The domain scan
precedes all digest applications, so an unsupported later occurrence never
produces a partial legacy projection. -/
def projectTransactions (digests : Digests) (index : Nat)
    (views : List Zcash.Transaction.Supported.View) :
    Except Error (List Zcash.Validation.Historical.Transaction) :=
  match firstUnsupportedIdentity index views with
  | some unsupported => throw (.unsupportedIdentity unsupported)
  | none => projectTransactionsLoop digests index views []

/-- Project an already framed pre-V5 block view without decoding it again. -/
def fromView (digests : Digests) (view : Zcash.Block.Supported.View) :
    Except Error Zcash.Primitives.Historical.Block := do
  let transactions ← projectTransactions digests 0 view.transactions
  pure (Zcash.Validation.Historical.BlockProjection.fields digests view transactions)

/-- Derive a prefix block record while retaining the grammar's exact endpoint. -/
def decodePrefix (digests : Digests) (cursor : Cursor) :
    Except Error ((Zcash.Primitives.Historical.Block × Zcash.Block.Supported.View) × Cursor) := do
  let (view, next) ← (Zcash.Block.Supported.decodePrefix cursor).mapError Error.wire
  let block ← fromView digests view
  pure ((block, view), next)

/-- Derive an exact whole-record projection from one bounded supported payload. -/
def decodeExact (digests : Digests) (cursor : Cursor) :
    Except Error (Zcash.Primitives.Historical.Block × Zcash.Block.Supported.View) := do
  let view ← (Zcash.Block.Supported.decodeExact cursor).mapError Error.wire
  let block ← fromView digests view
  pure (block, view)

/-- Compare the complete supplied native record to the independently derived
record, returning only the latter on agreement. -/
def check (digests : Digests) (cursor : Cursor) (native : Zcash.Primitives.Historical.Block) :
    Except Error Zcash.Primitives.Historical.Block := do
  let (block, _) ← decodeExact digests cursor
  if native = block then pure block else throw .nativeMismatch

end Zcash.Validation.Historical.SupportedBlockProjection
