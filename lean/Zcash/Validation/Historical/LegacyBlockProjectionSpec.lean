module

public import Zcash.Block.Legacy.Spec
public import Zcash.Validation.Historical.BlockProjectionSpec
public import Zcash.Validation.Historical.LegacyProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.LegacyBlockProjection

open Zcash.Encoding.Fields (Cursor)

/-- Reuse the separately named raw-block, header, and transaction digest roles
across historical projections. Callers supply the appropriate functions and
assumptions about their correctness; the source bindings establish the original
bytes passed to each role. -/
abbrev Digests := Zcash.Validation.Historical.BlockProjection.Digests

/-- Restrict a transaction prefix view to the endpoint independently established
by block framing. This is the only cursor used for transaction size and digest
input. -/
def restrictedCursor (view : Zcash.Transaction.Legacy.View) : Cursor :=
  { view.cursor with limit := view.span.stop }

/-- Preserve the tagged transaction view while replacing its source cursor with
the exact block-framed extent. -/
def restrictedView (view : Zcash.Transaction.Legacy.View) : Zcash.Transaction.Legacy.View :=
  view.withCursor (restrictedCursor view)

/-- The pure per-transaction projection branch used by execution. The
historical output-ordinal capacity remains outside the transaction grammar. -/
def ProjectedTransaction (digests : Digests) (view : Zcash.Transaction.Legacy.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  ∃ bounded : view.outputs.length ≤ UInt32.size,
    transaction = Zcash.Validation.Historical.LegacyProjection.fields digests.transactionId
      (restrictedCursor view) view bounded

/-- Ordered execution-level projection branches, before block framing has
supplied the exact restricted source relation. -/
inductive ProjectedTransactions (digests : Digests) :
    List Zcash.Transaction.Legacy.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : ProjectedTransactions digests [] []
  | cons {view views transaction transactions} :
      ProjectedTransaction digests view transaction →
      ProjectedTransactions digests views transactions →
      ProjectedTransactions digests (view :: views) (transaction :: transactions)

/-- Exact source and historical-field derivation for one block-framed legacy
transaction. -/
def TransactionField (digests : Digests) (view : Zcash.Transaction.Legacy.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  Zcash.Transaction.Legacy.ViewWireSpec (restrictedCursor view) (restrictedView view)
      { restrictedCursor view with position := (restrictedCursor view).limit } ∧
    ProjectedTransaction digests view transaction

/-- Ordered complete projection of every block-framed legacy transaction.
Repeated values remain distinct entries at their original indices. -/
inductive TransactionFields (digests : Digests) :
    List Zcash.Transaction.Legacy.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : TransactionFields digests [] []
  | cons {view views transaction transactions} :
      TransactionField digests view transaction →
      TransactionFields digests views transactions →
      TransactionFields digests (view :: views) (transaction :: transactions)

/-- Independent prefix derivation from the mixed legacy block grammar. Native
parsing is intentionally absent; `check` performs only a complete equality
comparison against these fields. -/
def SourceLegacyBlockFieldsPrefix (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Legacy.View)
    (next : Cursor) : Prop :=
  Zcash.Block.Legacy.ViewWireSpec cursor view next ∧
    TransactionFields digests view.transactions block.transactions ∧
    block = Zcash.Validation.Historical.BlockProjection.fields digests view block.transactions

/-- Exact whole-record form of the independent mixed-block field derivation. -/
def SourceLegacyBlockFields (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Legacy.View) : Prop :=
  SourceLegacyBlockFieldsPrefix digests cursor block view
    { cursor with position := cursor.limit }

/-- The independent exact derivation when the caller need not retain the source
view. -/
def SourceLegacyBlock (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) : Prop :=
  ∃ view, SourceLegacyBlockFields digests cursor block view

end Zcash.Validation.Historical.LegacyBlockProjection
