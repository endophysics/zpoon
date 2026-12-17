module

public import Zcash.Block.Supported.Spec
public import Zcash.Validation.Historical.BlockProjectionSpec
public import Zcash.Validation.Historical.SupportedProjectionSpec
public import Zcash.Transaction.Identity.PreV5.Spec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedBlockProjection

open Zcash.Encoding.Fields (Cursor)

/-- Reuse the common raw-block, header, and transaction digest roles. -/
abbrev Digests := Zcash.Validation.Historical.BlockProjection.Digests

/-- The one grammar-derived extent used for each transaction's exact source,
recorded size, and transaction-ID preimage. -/
def restrictedCursor (view : Zcash.Transaction.Supported.View) : Cursor :=
  { view.cursor with limit := view.span.stop }

/-- Preserve the tagged view while replacing only its enclosing source extent. -/
def restrictedView (view : Zcash.Transaction.Supported.View) : Zcash.Transaction.Supported.View :=
  view.withCursor (restrictedCursor view)

/-- One pure per-transaction pre-V5 historical projection, retaining the
explicit output-ordinal capacity outside the transaction grammar. -/
def ProjectedTransaction (digests : Digests) (view : Zcash.Transaction.Supported.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  ∃ domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view,
    ∃ bounded : view.outputs.length ≤ UInt32.size,
      transaction = Zcash.Validation.Historical.SupportedProjection.fields digests.transactionId
        (restrictedCursor view) view domain bounded

/-- Ordered execution-level projection branches before framing supplies the
exact restricted source relation. -/
inductive ProjectedTransactions (digests : Digests) :
    List Zcash.Transaction.Supported.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : ProjectedTransactions digests [] []
  | cons {view views transaction transactions} :
      ProjectedTransaction digests view transaction →
      ProjectedTransactions digests views transactions →
      ProjectedTransactions digests (view :: views) (transaction :: transactions)

/-- Exact source and historical-field derivation for one block-framed selected
transaction. -/
def TransactionField (digests : Digests) (view : Zcash.Transaction.Supported.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  Zcash.Transaction.Supported.ViewWireSpec (restrictedCursor view) (restrictedView view)
      { restrictedCursor view with position := (restrictedCursor view).limit } ∧
    ProjectedTransaction digests view transaction

/-- Ordered complete projection of every block-framed selected transaction. -/
inductive TransactionFields (digests : Digests) :
    List Zcash.Transaction.Supported.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : TransactionFields digests [] []
  | cons {view views transaction transactions} :
      TransactionField digests view transaction →
      TransactionFields digests views transactions →
      TransactionFields digests (view :: views) (transaction :: transactions)

/-- Independent prefix derivation from the supported block grammar.  Native
parsing appears only as an optional later equality comparison. -/
def SourceSupportedBlockFieldsPrefix (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View)
    (next : Cursor) : Prop :=
  Zcash.Block.Supported.ViewWireSpec cursor view next ∧
    TransactionFields digests view.transactions block.transactions ∧
    block = Zcash.Validation.Historical.BlockProjection.fields digests view block.transactions

/-- Exact whole-record independent derivation from the supported block grammar. -/
def SourceSupportedBlockFields (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View) : Prop :=
  SourceSupportedBlockFieldsPrefix digests cursor block view
    { cursor with position := cursor.limit }

/-- Exact independent derivation when the caller does not retain the source
view. -/
def SourceSupportedBlock (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) : Prop :=
  ∃ view, SourceSupportedBlockFields digests cursor block view

end Zcash.Validation.Historical.SupportedBlockProjection
