module

public import Zcash.Block.Supported.Spec
public import Zcash.Commitments.AuthorizationMerkle.Spec
public import Zcash.Primitives.Sha256.Spec
public import Zcash.Transaction.Identity.PreV5.Spec
public import Zcash.Validation.Historical.BlockProjectionSpec
public import Zcash.Validation.Historical.SupportedBlockProjectionSpec
public import Zcash.Validation.Historical.V5ComputedProjectionSpec
public import Zcash.Validation.Historical.V6ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Types (Hash32)

/-- The `uint256` value obtained by reading a raw SHA digest in its ordinary
big-endian byte order. This remains a byte-level convention, independent of
any `Hash32` wire conversion. -/
def rawDigestValue (digest : Zcash.Primitives.Sha256.Digest) : Nat :=
  digest.val.data.foldl (fun value byte => value * 256 + byte.toNat) 0

/-- The 32 raw digest bytes in the little-endian wire order of their
big-endian numeric value. -/
def reversedDigestBytes (digest : Zcash.Primitives.Sha256.Digest) : ByteArray :=
  ByteArray.mk digest.val.data.reverse

/-- Ordinary fixed-width raw SHA hexadecimal, defined directly from the
big-endian raw-byte value rather than from either `Hash32` role. -/
def rawDigestHex (digest : Zcash.Primitives.Sha256.Digest) : String :=
  Hash32.displayHexNat (rawDigestValue digest)

/-- The normal `uint256` conversion for a raw digest used by the SHA256d
header-identity role. -/
def digestWireValue (digest : Zcash.Primitives.Sha256.Digest) : Hash32 :=
  digest.toHash32

/-- `rawSha256` is emitted as conventional raw SHA-256 hexadecimal. `Hash32`
uses numeric display order, so install the raw bytes as one big-endian numeric
value without constructing a reversed byte array at runtime. -/
def fingerprintValue (digest : Zcash.Primitives.Sha256.Digest) : Hash32 :=
  BitVec.ofNat 256 (rawDigestValue digest)

/-- The block-header identity is the historical double-SHA identity over the
complete original header, excluding the block transaction count. It retains
the ordinary SHA256d `uint256` wire conversion, not the fingerprint one. -/
def headerIdentity (sha : Zcash.Primitives.Sha256.Interpretation) (bytes : ByteArray) : Hash32 :=
  digestWireValue (sha (sha bytes).val)


structure Projection where
  view : Zcash.Block.Supported.View
  block : Zcash.Primitives.Historical.Block

namespace Projection

def transactionLeaves (projection : Projection) : List Hash32 :=
  projection.block.transactions.map (·.hash)

def authorizationLeavesOf : List Zcash.Transaction.Supported.View →
    List Zcash.Validation.Historical.Transaction → List Hash32
  | [], _ => []
  | _, [] => []
  | .v5 _ :: views, transaction :: transactions =>
      transaction.authDigest.getD Hash32.zero :: authorizationLeavesOf views transactions
  | .v6 _ :: views, transaction :: transactions =>
      transaction.authDigest.getD Hash32.zero :: authorizationLeavesOf views transactions
  | _ :: views, _ :: transactions =>
      Zcash.Commitments.AuthorizationMerkle.preV5Leaf :: authorizationLeavesOf views transactions

/-- Authorization leaves retain occurrence order. On a source-related
projection every V5 or V6 branch is known to contain its computed authorization
commitment; the total fallback exists only for arbitrary, unqualified records. -/
def authorizationLeaves (projection : Projection) : List Hash32 :=
  authorizationLeavesOf projection.view.transactions projection.block.transactions

end Projection

/-- A preflighted occurrence retains both the exact selected view and every
field-admission witness needed before any digest is evaluated. -/
inductive PlannedTransaction where
  | preV5 (view : Zcash.Transaction.Supported.View)
      (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
      (bounded : view.outputs.length ≤ UInt32.size)
  | v5 (view : Zcash.Transaction.V5.View)
      (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
        (Zcash.Validation.Historical.V5Projection.fields view))
  | v6 (view : Zcash.Transaction.V6.View)
      (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
        (Zcash.Validation.Historical.V6Projection.fields view))

namespace PlannedTransaction

def view : PlannedTransaction → Zcash.Transaction.Supported.View
  | .preV5 view _ _ => view
  | .v5 view _ => .v5 view
  | .v6 view _ => .v6 view

end PlannedTransaction

structure Plan where
  view : Zcash.Block.Supported.View
  transactions : List PlannedTransaction

namespace Plan

/-- A plan is framed only when it has exactly one retained planned occurrence
for every original block occurrence, in order and with multiplicity. -/
def Framed (plan : Plan) : Prop :=
  plan.transactions.map PlannedTransaction.view = plan.view.transactions

/-- Assemble all historical header fields from the retained source view while
installing only the supplied, already-derived digest roles and transaction list. -/
def assemble (plan : Plan) (fingerprint headerId : Hash32)
    (transactions : List Zcash.Validation.Historical.Transaction) : Projection :=
  { view := plan.view
    block := Zcash.Validation.Historical.BlockProjection.fields
      { rawSha256 := fun _ => fingerprint
        headerId := fun _ => headerId
        transactionId := fun _ => Hash32.zero }
      plan.view transactions }

end Plan

/-- The independent role relation for every ordered planned occurrence. It does
not mention the mixed executable; each branch names the underlying legacy or
ZIP-244 digest semantics directly. -/
inductive TransactionSource (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) : Nat →
    List PlannedTransaction → List Zcash.Validation.Historical.Transaction → Prop where
  | nil : TransactionSource sha blake index [] []
  | preV5 {index : Nat} {view : Zcash.Transaction.Supported.View}
      {domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view}
      {bounded : view.outputs.length ≤ UInt32.size}
      {transaction : Zcash.Validation.Historical.Transaction}
      {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction} :
      Zcash.Transaction.Identity.PreV5.Identity sha
        (Zcash.Transaction.Identity.PreV5.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)) transaction.hash →
      transaction = Zcash.Validation.Historical.SupportedProjection.fields
        (Zcash.Transaction.Identity.PreV5.identify sha)
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
        view domain bounded →
      TransactionSource sha blake (index + 1) plans transactions →
      TransactionSource sha blake index (.preV5 view domain bounded :: plans)
        (transaction :: transactions)
  | v5 {index : Nat} {view : Zcash.Transaction.V5.View}
      {admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
        (Zcash.Validation.Historical.V5Projection.fields view)}
      {transactionId : Zcash.Transaction.Identity.V5.TxId}
      {authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment}
      {transaction : Zcash.Validation.Historical.Transaction}
      {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction} :
      Zcash.Transaction.Identity.V5.DigestSpec blake view transactionId →
      Zcash.Transaction.AuthorizationCommitment.V5.Spec blake view.cursor view.next view authorization →
      transaction = Zcash.Validation.Historical.V5ComputedProjection.assemble
        (Zcash.Validation.Historical.V5Projection.Scope.ofView index view)
        (Zcash.Validation.Historical.V5Projection.fields view) admission transactionId authorization
        ⟨rfl, rfl, rfl⟩ →
      TransactionSource sha blake (index + 1) plans transactions →
      TransactionSource sha blake index (.v5 view admission :: plans) (transaction :: transactions)
  | v6 {index : Nat} {view : Zcash.Transaction.V6.View}
      {admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
        (Zcash.Validation.Historical.V6Projection.fields view)}
      {transaction : Zcash.Validation.Historical.Transaction}
      {plans : List PlannedTransaction} {transactions : List Zcash.Validation.Historical.Transaction} :
      Zcash.Validation.Historical.V6ComputedProjection.Record blake view.bytes view transaction →
      TransactionSource sha blake (index + 1) plans transactions →
      TransactionSource sha blake index (.v6 view admission :: plans) (transaction :: transactions)

/-- Exact whole-block source relation. It has an independently framed original
block, a one-to-one preflight plan, independently specified identity roles for
every ordinal, and a complete header/transaction assembly. -/
def Source (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor)
    (projection : Projection) : Prop :=
  ∃ plan : Plan, ∃ transactions : List Zcash.Validation.Historical.Transaction,
    Zcash.Block.Supported.ViewWireSpec cursor plan.view
      { cursor with position := cursor.limit } ∧
      plan.Framed ∧
      TransactionSource sha blake 0 plan.transactions transactions ∧
      projection = plan.assemble
        (fingerprintValue (sha
          (Zcash.Validation.Historical.BlockProjection.originalBlockBytes plan.view)))
        (headerIdentity sha
          (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes plan.view.header))
        transactions

end Zcash.Validation.Historical.MixedBlockProjection
