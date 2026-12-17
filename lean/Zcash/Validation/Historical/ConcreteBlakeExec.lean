module

public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteBlake

open Zcash.Primitives.Blake2b256
open Zcash.Commitments.History (HashCall)

def exchange (requests : List Batch.Request) : List Batch.Reply :=
  requests.map fun request => ⟨request, (hash request.personalization request.input).val⟩

def historyExchange (_ : HashCall) (request : Batch.Request) : Except HistoryStaged.Error (List Batch.Reply) :=
  .ok (exchange [request])

def prepare (sha : Zcash.Primitives.Sha256.Interpretation) :=
  MixedBlockValidation.prepare sha hash

def finish := MixedBlockValidation.finish hash

def validateExact (sha : Zcash.Primitives.Sha256.Interpretation) :=
  MixedBlockValidation.validateExact sha hash

def prepareExactM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → m (List Zcash.Primitives.Sha256.Batch.Reply))
    (job : Nat) (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) :
    m (Except MixedBlockValidation.Error MixedBlockValidation.Prepared) :=
  MixedBlockValidation.prepareExactM shaExchange (fun requests => pure (exchange requests)) job state cursor receivedAt

def finishM [Monad m]
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Zcash.Primitives.Historical.Receipt) :
    m (Except MixedBlockValidation.Error MixedBlockValidation.Accepted) :=
  MixedBlockValidation.finishM (fun requests => pure (exchange requests))
    (fun call request => pure (historyExchange call request)) noteExchange saplingExchange job noteJob scope receipts

/-- The same guarded preparation and checked finisher, with both BLAKE
exchanges fixed locally and all other providers left explicit. -/
def validateExactM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → m (List Zcash.Primitives.Sha256.Batch.Reply))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Zcash.Primitives.Historical.Receipt) :
    m (Except MixedBlockValidation.Error MixedBlockValidation.Accepted) := do
  match ← prepareExactM shaExchange job state cursor receivedAt with
  | .error error => pure (.error error)
  | .ok scope => finishM noteExchange saplingExchange job noteJob scope (receipts scope.prepared)

end Zcash.Validation.Historical.ConcreteBlake
