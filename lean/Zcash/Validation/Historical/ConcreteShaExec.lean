module

public import Zcash.Primitives.Sha256.Batch.Local
public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Validation.Historical.ConcreteRecovery
public import Zcash.Validation.Historical.ScriptShaExec

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteSha

open Zcash.Primitives
open Zcash.Primitives.Historical (Receipt)
open Zcash.Encoding.Fields (Cursor)
open Zcash.Commitments.History (HashCall)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open MixedBlockValidation (Accepted)

/-- Retained primitive disagreement is an association failure, not a bad block. -/
inductive Error where
  | scriptHash
  | validation (error : MixedBlockValidation.Error)

/-- Both the actor and the effect-free specialization use this exact SHA
schedule. Observers can fail, but cannot supply a digest to the checker. -/
def prepareObservedM [Monad m] {α : Type}
    (preflight : List Sha256.Batch.Request → m α)
    (record : α → List Sha256.Batch.Reply → m Unit)
    (blake : List Blake2b256.Batch.Request → m (List Blake2b256.Batch.Reply))
    (job : Nat) (state : State) (cursor : Cursor) (receivedAt : Nat) :=
  MixedBlockValidation.prepareExactM (Sha256.Batch.localExchangeM preflight record)
    blake job state cursor receivedAt

/-- Reject a changed local digest *before* consuming the retained Script
work. The normal ordered VM replay still checks occurrence and exhaustion. -/
def finishObservedM [Monad m]
    (blake : List Blake2b256.Batch.Request → m (List Blake2b256.Batch.Reply))
    (history : HashCall → Blake2b256.Batch.Request → m (Except HistoryStaged.Error (List Blake2b256.Batch.Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) :
    m (Except Error Accepted) := do
  unless ScriptSha.check rows do return .error .scriptHash
  return (← MixedBlockValidation.finishMConcreteRecovery blake history note sapling job noteJob scope rows).mapError .validation

/-- BLAKE, history BLAKE and SHA are all computed here. Callers provide only
note-tree exchanges and the evidence demanded by the derived preparation. -/
def validateExactM [Monad m]
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (state : State) (cursor : Cursor) (receivedAt : Nat)
    (receipts : Prepared → List Receipt) : m (Except Error Accepted) := do
  let blake := fun requests => pure (ConcreteBlake.exchange requests)
  match ← prepareObservedM (fun _ => pure ()) (fun _ _ => pure ()) blake job state cursor receivedAt with
  | .error e => return .error (.validation e)
  | .ok scope =>
    finishObservedM blake (fun call req => pure (ConcreteBlake.historyExchange call req))
      note sapling job noteJob scope (receipts scope.prepared)

/-- Pure replay of the same original cursor and concrete recovery checks. -/
def validateExact (sinsemilla : Sinsemilla) (pedersen : Pedersen) (state : State)
    (cursor : Cursor) (receivedAt : Nat) (receipts : Prepared → List Receipt) : Except Error Accepted :=
  match ConcreteBlake.prepare Sha256.hash state cursor receivedAt with
  | .error e => .error (.validation e)
  | .ok scope =>
    let rows := receipts scope.prepared
    if ScriptSha.check rows then
      (MixedBlockValidation.finishConcreteRecovery Blake2b256.hash sinsemilla pedersen scope rows).mapError .validation
    else .error .scriptHash

end Zcash.Validation.Historical.ConcreteSha
