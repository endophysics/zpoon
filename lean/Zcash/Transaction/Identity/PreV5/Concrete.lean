module

public import Zcash.Transaction.Identity.PreV5.Proofs
public import Zcash.Primitives.Sha256.Batch.Concrete

@[expose] public section

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256
open Zcash.Types (Hash32)

/-- No display conversion or wire-number interpretation between applications. -/
theorem double_identity (bytes : ByteArray) : Identity Model.hash bytes (double bytes).toHash32 := by
  rw [double_eq_model]
  exact (identify_iff _ _ _).mp rfl

theorem original_wire (cursor : Cursor) :
    (identify Model.hash (originalBytes cursor)).toWireBytes = (double (originalBytes cursor)).val := by
  rw [identify_wire, double_eq_model]

/-- The same supported decoder and representation guard distinguish unflagged
aliases from flagged V5/V6. No hash of a reconstructed transaction is used. -/
def decodeLocal := decodeExact hash

theorem decodeLocal_iff (cursor : Cursor) (id : Hash32) (view : Supported.View) :
    decodeLocal cursor = .ok (id, view) ↔ ExactIdentity Model.hash cursor id view := by
  unfold decodeLocal
  rw [show hash = Model.hash from funext hash_eq_model]
  exact decodeExact_iff _ _ _ _

private theorem batch_identity (sha : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful sha requests (exchange requests))
    (job ordinal : Nat) (input : ByteArray) (bound : input.size ≤ Batch.maxInputBytes)
    (id : Hash32) (identified : Identity sha input id) :
    Batch.runDoubleAt exchange job .transactions ordinal input = .ok id := by
  rw [Batch.runDoubleAt_truthful sha exchange job .transactions ordinal input bound truth]
  exact congrArg (Except.ok (ε := Batch.Error)) ((identify_iff sha input id).mpr identified)

theorem original_batch (job ordinal : Nat) {cursor : Cursor} {id : Hash32} {view : Supported.View}
    (decoded : decodeLocal cursor = .ok (id, view))
    (bound : (originalBytes cursor).size ≤ Batch.maxInputBytes) :
    IdentityDomain view ∧ Standard (originalBytes cursor) ∧
      Batch.runDoubleAt Batch.localExchange job .transactions ordinal (originalBytes cursor) = .ok id := by
  have source := (decodeLocal_iff _ _ _).mp decoded
  refine ⟨source.1, Batch.standard_input bound, ?_⟩
  exact batch_identity Model.hash Batch.localExchange Batch.localExchange_truth
    job ordinal (originalBytes cursor) bound id source.2.2

end Zcash.Transaction.Identity.PreV5
