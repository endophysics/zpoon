module

public import Zcash.Transaction.Identity.V6.Spec
public import Zcash.Transaction.AuthorizationCommitment.V6.Spec
public import Zcash.Validation.Historical.V6ProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256 (Interpretation Digest)
open Zcash.Transaction
open Zcash.Validation.Historical.V6Projection

/-- DTO hash fields use the primitive's raw bytes, not a display-order ID. -/
def hash32 (digest : Digest) : Zcash.Types.Hash32 :=
  Zcash.Types.Hash32.ofWireBytes32 digest.val digest.property

/-- The actual transaction, constrained field by field against its original
V6 view. In particular neither digest role is a caller's projection callback. -/
structure Record (hash : Interpretation) (raw : ByteArray) (view : V6.View)
    (tx : Transaction) : Prop where
  admission : DTOAdmission (fields view)
  identity : ∃ id, Zcash.Transaction.Identity.V6.DigestSpec hash view id ∧ tx.hash = hash32 id.raw
  authorization : ∃ auth, Zcash.Transaction.AuthorizationCommitment.V6.DigestSpec hash view auth ∧
    tx.authDigest = some (hash32 auth.raw)
  version : tx.version = Int.ofNat view.version.raw
  overwintered : tx.overwintered = view.version.overwintered
  groupId : tx.versionGroupId = view.groupId.toNat
  branchId : tx.consensusBranchId = some view.branchId.toNat
  lockTime : tx.lockTime = view.lockTime.toNat
  expiryHeight : tx.expiryHeight = view.expiryHeight.toNat
  rawSize : tx.rawSize = view.span.length
  inputs : tx.inputs = sourceTransparentInputs raw view
  outputs : tx.outputs = sourceTransparentOutputs raw view
  joinSplits : tx.joinSplits = []
  saplingBalance : tx.saplingBalance = sourceSaplingBalance view
  saplingSpends : tx.saplingSpends = sourceSaplingSpends view
  saplingCommitments : tx.saplingCommitments = sourceSaplingCommitments view
  orchard : tx.orchard = sourceComponentBundle view.orchard
  ironwood : tx.ironwood = sourceComponentBundle view.ironwood

/-- The raw endpoint consumes exactly the supplied interval. -/
structure ExactComputed (hash : Interpretation) (cursor : Cursor) (view : V6.View)
    (tx : Transaction) : Prop where
  source : V6.ViewWireSpec cursor view { cursor with position := cursor.limit }
  record : Record hash cursor.bytes view tx

/-- A computed selected transaction is bound to the original block and its
actual ordinal. `view` is the original transaction with only its limit
restricted. This relation does not compute a block commitment. -/
structure BlockComputed (hash : Interpretation) (raw : ByteArray) (block : Zcash.Block.Supported.View)
    (index : Nat) (original view : V6.View) (tx : Transaction) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block ⟨raw, raw.size, raw.size⟩
  indexed : block.transactions[index]? = some (.v6 original)
  restricted : view = restrictOccurrence original
  exact : V6.ViewWireSpec view.cursor view view.next
  slice : view.span.extract view.bytes = raw.extract original.span.start original.span.stop
  record : Record hash raw view tx

end Zcash.Validation.Historical.V6ComputedProjection
