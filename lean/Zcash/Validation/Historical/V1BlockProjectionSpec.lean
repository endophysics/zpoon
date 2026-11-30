import Zcash.Block.V1.Spec
import Zcash.Primitives.Historical
import Zcash.Validation.Historical.V1ProjectionSpec

namespace Zcash.Validation.Historical.V1BlockProjection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Types

/-- Separately named digest roles.  Their implementation is external to this
source derivation; each receives only its declared original-byte domain. -/
structure Digests where
  rawSha256 : ByteArray → Hash32
  headerId : ByteArray → Hash32
  transactionId : ByteArray → Hash32

/-- Restrict a transaction prefix view to the extent established by block
framing.  This is the one extent used by both the source relation and runtime
projection, so no later transaction can enter a transaction digest or size. -/
def restrictedCursor (view : Zcash.Transaction.V1.View) : Cursor :=
  { view.cursor with limit := view.span.stop }

/-- The exact-view form of a framed prefix transaction.  Its fields and spans
are retained; only its enclosing limit is cut to the proven endpoint. -/
def restrictedView (view : Zcash.Transaction.V1.View) : Zcash.Transaction.V1.View :=
  { view with cursor := restrictedCursor view }

/-- The original consumed block payload, including its header, count, and all
framed transactions, at any backing-array offset. -/
def originalBlockBytes (view : Zcash.Block.V1.View) : ByteArray :=
  let bytes := view.cursor.bytes
  if view.span.start = 0 ∧ view.span.stop = bytes.size then bytes
  else view.span.extract bytes

/-- The original complete header bytes, excluding the block transaction count. -/
def originalHeaderBytes (view : Zcash.Header.Wire.View) : ByteArray :=
  view.span.extract view.cursor.bytes

/-- The pure per-transaction projection branch used by execution.  It keeps
the historical output-ordinal bound explicit without adding it to the raw V1
grammar. -/
def ProjectedTransaction (digests : Digests) (view : Zcash.Transaction.V1.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  ∃ bounded : view.outputs.length ≤ UInt32.size,
    transaction = Zcash.Validation.Historical.V1Projection.fields digests.transactionId
      (restrictedCursor view) view bounded

/-- Ordered execution-level projection branches, before the block grammar has
supplied the exact restricted source relation. -/
inductive ProjectedTransactions (digests : Digests) :
    List Zcash.Transaction.V1.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : ProjectedTransactions digests [] []
  | cons {view views transaction transactions} :
      ProjectedTransaction digests view transaction →
      ProjectedTransactions digests views transactions →
      ProjectedTransactions digests (view :: views) (transaction :: transactions)

/-- Exact source and historical-field derivation for one framed transaction. -/
def TransactionField (digests : Digests) (view : Zcash.Transaction.V1.View)
    (transaction : Zcash.Validation.Historical.Transaction) : Prop :=
  Zcash.Transaction.V1.ViewWireSpec (restrictedCursor view) (restrictedView view)
      { restrictedCursor view with position := (restrictedCursor view).limit } ∧
    ProjectedTransaction digests view transaction

/-- Ordered complete projection of each framed transaction.  Repeated values
remain distinct entries, preserving their original positions and indices. -/
inductive TransactionFields (digests : Digests) :
    List Zcash.Transaction.V1.View → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : TransactionFields digests [] []
  | cons {view views transaction transactions} :
      TransactionField digests view transaction →
      TransactionFields digests views transactions →
      TransactionFields digests (view :: views) (transaction :: transactions)

/-- Pure construction of every retained historical block field from an already
framed header and ordered projected transactions. -/
def fields (digests : Digests) (view : Zcash.Block.V1.View)
    (transactions : List Zcash.Validation.Historical.Transaction) :
    Zcash.Primitives.Historical.Block :=
  let raw := originalBlockBytes view
  { rawSha256 := digests.rawSha256 raw
    hash := digests.headerId (originalHeaderBytes view.header)
    parentHash := view.header.parentHash
    version := Zcash.Header.Wire.signedVersion view.header.rawVersion
    time := view.header.time.toNat
    nBits := view.header.nBits.toNat
    merkleRoot := view.header.merkleRoot
    commitment := view.header.commitment
    rawSize := raw.size
    transactions }

/-- Independent prefix derivation from the all-V1 block grammar.  Native
parsing is intentionally absent: the complete native record is compared only
by `check`. -/
def SourceV1BlockFieldsPrefix (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View)
    (next : Cursor) : Prop :=
  Zcash.Block.V1.ViewWireSpec cursor view next ∧
    TransactionFields digests view.transactions block.transactions ∧
    block = fields digests view block.transactions

/-- Exact whole-record form of the independent block-field derivation. -/
def SourceV1BlockFields (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View) : Prop :=
  SourceV1BlockFieldsPrefix digests cursor block view
    { cursor with position := cursor.limit }

/-- The independent exact derivation when the caller need not retain the
source view. -/
def SourceV1Block (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) : Prop :=
  ∃ view, SourceV1BlockFields digests cursor block view

end Zcash.Validation.Historical.V1BlockProjection
