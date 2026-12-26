module

public import Zcash.Validation.Historical.ConcreteSinsemilla
public import Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- Successful staged execution reproduces the pure installation at the local
compression interpretation. Only the unrelated BLAKE and Sapling exchanges
need provider meanings here. -/
theorem finishMConcreteSinsemilla_success {blake : Zcash.Primitives.Blake2b256.Interpretation}
    (exchange : List Request → List Reply) (truth : ∀ req, Truthful blake req (exchange req))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call req replies, historyExchange call req = .ok replies → Truthful blake [req] replies)
    {pedersen : Pedersen}
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    {job noteJob : Nat} {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    {observe : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) → Unit}
    (accepted : finishMConcreteSinsemilla (m := Id) exchange historyExchange saplingExchange
      job noteJob scope receipts observe = .ok result) :
    finishConcreteSinsemilla blake pedersen scope receipts = .ok result := by
  rw [finishMConcreteSinsemilla_id] at accepted
  rw [finishConcreteSinsemilla_eq]
  exact finishM_success_truthful blake exchange truth historyExchange historyTruth
    ConcreteSinsemilla.exchange ConcreteSinsemilla.truthful saplingExchange saplingTruth
    job noteJob scope receipts result accepted

/-- The concrete compression route preserves the accepted original, the exact
receipt coverage, and the same installed-state rules. -/
theorem finishConcreteSinsemilla_source
    {sha : Zcash.Primitives.Sha256.Interpretation} {blake : Zcash.Primitives.Blake2b256.Interpretation}
    {state : State} {cursor : Zcash.Encoding.Fields.Cursor} {receivedAt : Nat}
    {pedersen : Pedersen} {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (prepared : PreparedSource sha blake state cursor receivedAt scope)
    (accepted : finishConcreteSinsemilla blake pedersen scope receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  rw [finishConcreteSinsemilla_eq] at accepted
  exact finish_success_source sha blake state cursor receivedAt scope receipts result prepared accepted

end Zcash.Validation.Historical.MixedBlockValidation
