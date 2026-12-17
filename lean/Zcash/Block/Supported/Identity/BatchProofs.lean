module

public import Zcash.Block.Supported.Identity.Batches
public import Zcash.Commitments.TransactionMerkle.BatchProofs

@[expose] public section

namespace Zcash.Block.Supported.Identity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256
open Zcash.Transaction.Identity.PreV5 (identify)
open Zcash.Commitments.TransactionMerkle (reduceBatchesM_truthful)

/-- Truthful individual SHA replies on the exact ordered requests yield the
same supported-block result as the direct interpretation. Leaf messages
are the consumed transaction intervals, not a native ID list. The only
additional pure bound is the explicit request-byte limit. -/
theorem decodeBatches_truthful (sha : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful sha requests (exchange requests))
    (job : Nat) {cursor : Cursor} {view : Supported.View}
    (parsed : Supported.decodeExact cursor = .ok view)
    (domain : IdentityDomain view.transactions)
    (within : Batch.WithinLimit (preimages view)) :
    decodeBatchesM (m := Id) exchange job cursor = .ok (fromView sha view domain, view) := by
  have transactions : Batch.runDoubleM (m := Id) exchange job .transactions (preimages view) =
      .ok ((preimages view).map (identify sha)) :=
    Batch.runDouble_truthful sha exchange job .transactions _ within truth
  let ids := (preimages view).map (identify sha)
  have tree : Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id) exchange job
      ids.length 0 false ids = .ok (Zcash.Commitments.TransactionMerkle.reduce sha ids) := by
    exact Zcash.Commitments.TransactionMerkle.reduceBatches_truthful sha exchange truth job ids
  unfold decodeBatchesM
  rw [parsed]
  simp [domain]
  change (match Batch.runDoubleM (m := Id) exchange job .transactions (preimages view) with
    | .error error => .error (.transactions error)
    | .ok leaves =>
      match Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id)
          exchange job leaves.length 0 false leaves with
      | .error error => .error (.merkle error)
      | .ok result => .ok (summarize view.header.merkleRoot leaves result, view)) =
    (Except.ok (fromView sha view domain, view) : Except BatchFailure _)
  rw [transactions]
  change (match Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id)
      exchange job ids.length 0 false ids with
    | .error error => .error (.merkle error)
    | .ok result => .ok (summarize view.header.merkleRoot ids result, view)) =
    (Except.ok (fromView sha view domain, view) : Except BatchFailure _)
  rw [tree]
  rfl

theorem decodeBatches_ideal (sha : Interpretation) (job : Nat)
    {cursor : Cursor} {view : Supported.View} (parsed : Supported.decodeExact cursor = .ok view)
    (domain : IdentityDomain view.transactions)
    (within : Batch.WithinLimit (preimages view)) :
    decodeBatchesM (m := Id) (Batch.ideal sha) job cursor = .ok (fromView sha view domain, view) :=
  decodeBatches_truthful sha (Batch.ideal sha) (Batch.ideal_truthful sha) job parsed domain within

end Zcash.Block.Supported.Identity
