import Zcash.Primitives.Blake2b256.Proofs
import Zcash.Transaction.Identity.V5.Proofs
import Zcash.Transaction.Digest.V6.StagedProofs
import Zcash.Validation.Historical.HistoryStagedProofs

namespace Downstream.Blake2b256

open Zcash.Primitives.Blake2b256
open Zcash.Transaction
open Zcash.Transaction.Digest.V5.Staged
open Zcash.Validation.Historical
open Zcash.Commitments.History (HashCall Plan)

/-- The executable exchanges UInt64 digests. The conclusions use the byte
model, not the implementation as its own interpretation. -/
def exchange := Batch.ideal Zcash.Primitives.Blake2b256.hash

theorem staged_v5 (scope : Scope) (c : Zcash.Encoding.Fields.Cursor) (v : V5.View)
    (wire : V5.ViewWireSpec c v { c with position := c.limit })
    (fits : WithinLimit (Identity.V5.tree v) Batch.maxInputBytes) :
    Identity.V5.ExactDigest Model.hash c (Identity.V5.digest Model.hash v) v ∧
      runM (m := Id) exchange scope (Identity.V5.tree v) = .ok (Identity.V5.digest Model.hash v).raw :=
  ⟨⟨wire, Identity.V5.decodeExact_digestSpec (Identity.V5.decodeExact_complete wire)⟩,
   run_truthful Model.hash exchange ideal_hash_truthful scope _ fits⟩

theorem staged_v6 (job occurrence limit : Nat) (v : V6.View)
    (fits : WithinLimit (Identity.V6.tree v) limit) :
    runM (m := Id) exchange (Digest.V6.Staged.scope job occurrence 0 none)
        (Identity.V6.tree v) limit = .ok (Identity.V6.digest Model.hash v).raw :=
  Digest.V6.Staged.identity_truthful Model.hash exchange ideal_hash_truthful job occurrence limit v fits

/-- History issues one request per continuation, not a transaction layer. -/
def historyExchange (_ : HashCall) (r : Batch.Request) : Except HistoryStaged.Error (List Batch.Reply) :=
  .ok (exchange [r])

theorem staged_history {α : Type} (job : Nat) (phase : HistoryStaged.Phase)
    {plan : Plan α} {value : α}
    (ok : HistoryStaged.run (m := Id) historyExchange job phase plan = .ok value) :
    Plan.eval Model.hash plan = .ok value := by
  refine HistoryStaged.run_success_eval historyExchange ?_ job phase ok
  intro call r replies returned
  cases Except.ok.inj returned
  exact ideal_hash_truthful [r]

end Downstream.Blake2b256
