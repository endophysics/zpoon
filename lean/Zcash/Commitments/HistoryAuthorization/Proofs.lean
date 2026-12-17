module

public import Zcash.Commitments.HistoryAuthorization.Exec
public import Zcash.Encoding.Words.Proofs
public import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Commitments.HistoryAuthorization

open Zcash.Primitives.Blake2b256

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
attribute [local simp] id_pure

/-- The combined field has exactly three raw 32-byte components. -/
theorem Input_size (parent authorization : Zcash.Types.Hash32) :
    (Input parent authorization).size = 96 := by
  simp [Input]

/-- The pure executor satisfies the independent exact-input relation. -/
theorem combine_sound (hash : Interpretation) (parent authorization : Zcash.Types.Hash32) :
    Spec hash parent authorization (combine hash parent authorization) := by
  rfl

/-- The specification determines the pure result uniquely. -/
theorem Spec.combine_eq {hash : Interpretation} {parent authorization result : Zcash.Types.Hash32}
    (source : Spec hash parent authorization result) : result = combine hash parent authorization := by
  exact source

/-- A truthful associated reply to the one checked request produces the same
exact 96-byte commitment as pure execution. -/
theorem combineM_truthful (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job : Nat) (parent authorization : Zcash.Types.Hash32) :
    combineM (m := Id) exchange job parent authorization = .ok (combine hash parent authorization) := by
  have checked : Batch.check [request job parent authorization]
      (exchange [request job parent authorization]) = .ok
        [hash personalization (Input parent authorization)] :=
    Batch.check_truthful (truth [request job parent authorization])
  unfold combineM
  change (match Batch.check [request job parent authorization]
      (exchange [request job parent authorization]) with
    | .error error => (Except.error error : Except Batch.Error Zcash.Types.Hash32)
    | .ok [digest] => .ok (Zcash.Commitments.AuthorizationMerkle.digestHash digest)
    | .ok _ => .error .wrongCardinality) = .ok (combine hash parent authorization)
  rw [checked]
  rfl

end Zcash.Commitments.HistoryAuthorization
