module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.SinsemillaExchange

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Primitives.Sinsemilla (tree)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- Use concrete Orchard/Ironwood compression with the existing mixed finisher. -/
def finishConcreteSinsemilla (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (pedersen : Pedersen) (scope : Prepared) (receipts : List Receipt) : Except Error Accepted :=
  finish blake tree pedersen scope receipts

theorem finishConcreteSinsemilla_eq (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (pedersen : Pedersen) (scope : Prepared) (receipts : List Receipt) :
    finishConcreteSinsemilla blake pedersen scope receipts = finish blake tree pedersen scope receipts := rfl

/-- Execute the same staged checks with local Orchard/Ironwood compression. The
observer sees the checked request and actual local exchange result, but cannot
supply a reply. All other exchanges and the publication boundary are unchanged. -/
def finishMConcreteSinsemilla [Monad m] (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (observe : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) → m Unit :=
      fun _ _ => pure ()) : m (Except Error Accepted) :=
  finishM exchange historyExchange (fun request => do
    let reply := ConcreteSinsemilla.exchange request
    observe request reply
    pure reply) saplingExchange job noteJob scope receipts

/-- Erasing observation in `Id` preserves the full staged result, including errors. -/
theorem finishMConcreteSinsemilla_id
    (exchange : List Request → List Reply)
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (observe : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply) → Unit) :
    finishMConcreteSinsemilla (m := Id) exchange historyExchange saplingExchange job noteJob scope receipts observe =
      finishM (m := Id) exchange historyExchange ConcreteSinsemilla.exchange saplingExchange job noteJob scope receipts :=
  rfl

end Zcash.Validation.Historical.MixedBlockValidation
