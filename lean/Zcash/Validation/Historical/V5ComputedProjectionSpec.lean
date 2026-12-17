module

public import Zcash.Block.Supported.Spec
public import Zcash.Transaction.AuthorizationCommitment.V5.Spec
public import Zcash.Transaction.Identity.V5.Spec
public import Zcash.Validation.Historical.V5ProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Types
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5Projection

/-- The conversion keeps BLAKE2b output bytes in their raw wire order when a
V5 digest is installed into the historical DTO's `Hash32` field. -/
def digestHash32 (digest : Zcash.Primitives.Blake2b256.Digest) : Hash32 :=
  Hash32.ofWireBytes32 digest.1 digest.2

/-- Assemble exactly the V5 contextual fields already retained by `Body`, but
install values computed by the V5 identity and authorization constructions.
There is deliberately no user-supplied digest callback. -/
def assemble (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (transactionId : Zcash.Transaction.Identity.V5.TxId)
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment)
    (_bound : Scope.FromBody scope body) : Transaction :=
  { hash := digestHash32 transactionId.raw
    version := Int.ofNat body.version.raw
    overwintered := body.version.overwintered
    versionGroupId := body.groupId.toNat
    expiryHeight := body.expiryHeight.toNat
    rawSize := body.size
    lockTime := body.lockTime.toNat
    inputs := body.transparentInputs
    outputs := body.transparentOutputs
    outputsBounded := by simpa [Body.transparentOutputs] using admission.outputsBounded
    joinSplits := []
    saplingBalance := body.saplingBalance
    saplingSpends := body.saplingSpends.getD []
    saplingCommitments := body.saplingCommitments
    consensusBranchId := some body.branchId.toNat
    authDigest := some (digestHash32 authorization.raw)
    orchard := body.orchardBundle
    ironwood := none }

/-- Exact, digest-free V5 source extraction plus independently specified TxID
and authorization roles on that same complete source view.  The DTO is only
the assembly of those typed roles and retained body; no executable is named. -/
def RawComputed (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    (cursor : Cursor) (transaction : Transaction) : Prop :=
  ∃ view admission transactionId authorization,
    V5.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
      Zcash.Transaction.Identity.V5.DigestSpec hash view transactionId ∧
        Zcash.Transaction.AuthorizationCommitment.V5.Spec hash cursor
          { cursor with position := cursor.limit } view authorization ∧
          transaction = assemble (Scope.ofView index view) (fields view) admission
            transactionId authorization ⟨rfl, rfl, rfl⟩

/-- A selected V5 occurrence in an exact supported-block source has one source
interval, independently specified digest roles, and one assembly at that same
ordinal. -/
structure BlockComputed (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (raw : ByteArray) (blockView : Zcash.Block.Supported.View) (index : Nat)
    (view : V5.View) (transaction : Transaction) : Prop where
  source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView
    { bytes := raw, position := raw.size, limit := raw.size }
  indexed : blockView.transactions[index]? = some (.v5 view)
  admission : DTOAdmission (fields view)
  roles : ∃ transactionId authorization,
    Zcash.Transaction.Identity.V5.DigestSpec hash view transactionId ∧
      Zcash.Transaction.AuthorizationCommitment.V5.Spec hash view.cursor view.next view authorization ∧
        transaction = assemble (Scope.ofView index view) (fields view) admission
          transactionId authorization ⟨rfl, rfl, rfl⟩

/-- The selected block relation makes the original interval explicit and does
not claim that the surrounding block's transaction list was projected by a
callback. -/
def BlockComputedAt (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (raw : ByteArray) (blockView : Zcash.Block.Supported.View) (index : Nat)
    (transaction : Transaction) : Prop :=
  ∃ view, BlockComputed hash raw blockView index view transaction

end Zcash.Validation.Historical.V5ComputedProjection
