module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Pools.Sapling.Recovery.Concrete
public import Zcash.Pools.Orchard.Recovery.Concrete

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

def saplingRows (v : ActionAuthorization.TxView) :
    List Zcash.Pools.Sapling.WireV5.Output.View →
    List Zcash.Pools.Sapling.Recovery.Trace → Except Error Unit
  | [], [] => .ok ()
  | a :: rest, t :: traces => do
    let _ ← (Zcash.Pools.Sapling.Recovery.checkConcrete (a.materialize v.bytes) t.calls)
      |>.mapError (fun e => .saplingRecovery (.primitive e))
    saplingRows v rest traces
  | _, _ => .error (.saplingRecovery .cardinality)

def ironwoodRows (raw : ByteArray) :
    List Zcash.Pools.Orchard.WireV5.Action.View →
    List Zcash.Pools.Orchard.Recovery.Trace → Except Error Unit
  | [], [] => .ok ()
  | a :: rest, t :: traces => do
    let _ ← (Zcash.Pools.Orchard.Recovery.checkConcrete (a.materialize raw) t.calls)
      |>.mapError (fun e => .ironwoodRecovery (.primitive e))
    ironwoodRows raw rest traces
  | _, _ => .error (.ironwoodRecovery .cardinality)

def saplingConcreteCheck (scope : Prepared) (receipts : List Receipt) : Except Error Unit :=
  match SaplingRecovery.selected scope.commitments.projection with
  | none => pure ()
  | some v =>
    match SaplingRecovery.responses receipts with
    | [] => if (SaplingAuthorization.componentOf v).outputs.isEmpty then pure ()
            else .error (.saplingRecovery .cardinality)
    | [r] => saplingRows v (SaplingAuthorization.componentOf v).outputs r.saplingRecovery
    | _ => .error (.saplingRecovery .cardinality)

def ironwoodConcreteCheck (scope : Prepared) (receipts : List Receipt) : Except Error Unit :=
  match IronwoodRecovery.selected scope.commitments.projection with
  | none => pure ()
  | some v =>
    match IronwoodRecovery.responses receipts with
    | [r] => ironwoodRows v.bytes v.ironwood.actions r.ironwoodRecovery
    | _ => .error (.ironwoodRecovery .cardinality)

/-- The selected original occurrences and the same receipt lists later consumed
by the ordinary finisher are replayed with local full-hash checks. The ordinary
finisher still enforces all associations, summaries and native comparisons. -/
def checkConcreteRecovery (scope : Prepared) (receipts : List Receipt) : Except Error Unit := do
  saplingConcreteCheck scope receipts
  ironwoodConcreteCheck scope receipts

/-- Explicit opt-in; the existing native-scope finisher remains unchanged. -/
def finishConcreteRecovery (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (scope : Prepared)
    (receipts : List Receipt) : Except Error Accepted := do
  checkConcreteRecovery scope receipts
  finish blake sinsemilla pedersen scope receipts

/-- Staged finisher with the same concrete recovery preflight. -/
def finishMConcreteRecovery [Monad m] (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt) : m (Except Error Accepted) :=
  match checkConcreteRecovery scope receipts with
  | .error e => pure (.error e)
  | .ok () => finishM exchange historyExchange noteExchange saplingExchange job noteJob scope receipts

end Zcash.Validation.Historical.MixedBlockValidation
