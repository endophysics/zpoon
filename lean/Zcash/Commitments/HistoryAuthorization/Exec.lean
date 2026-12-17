module

public import Zcash.Commitments.HistoryAuthorization.Spec
public import Zcash.Primitives.Blake2b256.Batch.Exec

@[expose] public section

namespace Zcash.Commitments.HistoryAuthorization

open Zcash.Primitives.Blake2b256

/-- Pure ZIP 244 parent-history/authorization-root commitment. -/
def combine (hash : Interpretation) (parent authorization : Zcash.Types.Hash32) : Zcash.Types.Hash32 :=
  Zcash.Commitments.AuthorizationMerkle.digestHash
    (hash personalization (Input parent authorization))

/-- The one fully associated primitive request for the combined header field. -/
def request (job : Nat) (parent authorization : Zcash.Types.Hash32) : Batch.Request :=
  Batch.request job 0 0 .blockCommitment personalization (Input parent authorization)

/-- Checked one-request execution.  The request is constructed from the exact
parent and authorization roots before the provider is called. -/
def combineM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job : Nat) (parent authorization : Zcash.Types.Hash32) :
    m (Except Batch.Error Zcash.Types.Hash32) := do
  let planned := request job parent authorization
  match Batch.check [planned] (← exchange [planned]) with
  | .error error => pure (.error error)
  | .ok [digest] => pure (.ok (Zcash.Commitments.AuthorizationMerkle.digestHash digest))
  | .ok _ => pure (.error .wrongCardinality)

end Zcash.Commitments.HistoryAuthorization
