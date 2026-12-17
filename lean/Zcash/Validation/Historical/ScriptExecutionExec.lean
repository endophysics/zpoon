module

public import Zcash.Validation.Historical.ScriptExecutionSpec
public import Zcash.Validation.Historical.ScriptDigestExec
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Pools.Transparent.Script.VM.Replay

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Transparent.Wire (InputView)
open ActionAuthorization (TxView)

inductive Error where
  | context | association | cardinality
  | transcript (cause : VM.Mismatch)
  | script (transaction input : Nat) (cause : VM.Failure)
  | signing (cause : ScriptDigest.Error)
  deriving DecidableEq, Repr

/-- The selected program is extracted from the original field. In particular
its last byte has no role in selecting the digest mode. -/
def program (tx : TxView) (i : Nat) (wire : InputView) (coin : Output) : VM.Plan Unit :=
  VM.execute (context tx i wire) (wire.scriptSig.extract tx.bytes) coin.scriptPubKey

def selected (projection : MixedBlockProjection.Projection) (job : Job) : Option TxView :=
  if job.kind = .scripts then projection.view.transactions[job.txIndex]?.bind modern else none

def spends (tx : TxView) (ordinal : Nat) : List InputView :=
  if ordinal = 0 then [] else tx.supported.inputs

structure Work where
  tx : TxView
  job : Job
  input : Nat
  events : List VM.Event

/-- No zip truncation and no lookup by value. Scripts with no calls still
require replay of the full program; empty inventories require no witnesses. -/
def replayInputs (tx : TxView) (job : Job) : Nat → List InputView → List Output →
    List (Nat × List VM.Event) → Except Error Unit
  | _, [], [], [] => .ok ()
  | i, wire :: wires, coin :: coins, (index, events) :: rest =>
    if i ≠ index then .error .association else
    match VM.replay (program tx i wire coin) events with
    | .error e => .error (.transcript e)
    | .ok (.error e) => .error (.script job.txIndex i e)
    | .ok (.ok _) => replayInputs tx job (i+1) wires coins rest
  | _, _, _, _ => .error .cardinality

def admitted (prepared : Prepared) (tx : TxView) : Bool :=
  tx.branch == branchId prepared.era && match tx with
    | .v5 _ => prepared.effective.format.acceptsVersion 5 true Zcash.Transaction.V5.nu5GroupId.toNat 0
    | .v6 _ => prepared.effective.format.acceptsVersion 6 true Zcash.Transaction.V6.nu6GroupId.toNat 0

def inspect (projection : MixedBlockProjection.Projection) (prepared : Prepared) (r : Receipt) :
    Except Error (List Work) :=
  match selected projection r.job, r.scriptExecution with
  | none, none => .ok []
  | some tx, some t =>
    if !admitted prepared tx then .error .context
    else if t.job = r.job ∧ t.version = version tx ∧ t.branch = tx.branch then
      match replayInputs tx r.job 0 (spends tx r.job.txIndex) r.job.previousOutputs t.inputs with
      | .error e => .error e
      | .ok _ => .ok (t.inputs.map fun row => ⟨tx, r.job, row.1, row.2⟩)
    else .error .association
  | _, _ => .error .association

def collect (projection : MixedBlockProjection.Projection) (prepared : Prepared) :
    List Receipt → Except Error (List Work)
  | [] => .ok []
  | r :: rs => do
    let inputs ← inspect projection prepared r
    let tail ← collect projection prepared rs
    return inputs ++ tail

def messages (hash : Interpretation) : List Work → Except Error Unit
  | [] => .ok ()
  | w :: rest => do
    let _ ← (ScriptDigest.check hash w.tx w.job.previousOutputs w.input w.events).mapError Error.signing
    messages hash rest

def messagesM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat) :
    List Work → m (Except Error Unit)
  | [] => pure (.ok ())
  | w :: rest => do
    match ← ScriptDigest.checkM exchange job w.job.txIndex w.tx w.job.previousOutputs w.input w.events with
    | .error e => pure (.error (.signing e))
    | .ok _ => messagesM exchange job rest

/-- Recover exactly the rows reached by a failed replay. Earlier receipts have
already replayed successfully; the failing receipt contributes through its
failing input, but never its later inputs. -/
def failedPrefix (projection : MixedBlockProjection.Projection) (prepared : Prepared) :
    List Receipt → List Work
  | [] => []
  | r :: rs =>
    match inspect projection prepared r with
    | .ok work => work ++ failedPrefix projection prepared rs
    | .error (.script _ i _) =>
      match selected projection r.job, r.scriptExecution with
      | some tx, some t =>
        (t.inputs.take (i + 1)).map fun row => ⟨tx, r.job, row.1, row.2⟩
      | _, _ => []
    | .error _ => []

def check (hash : Interpretation) (projection : MixedBlockProjection.Projection) (prepared : Prepared)
    (receipts : List Receipt) : Except Error Unit :=
  match collect projection prepared receipts with
  | .ok work => messages hash work
  | .error (.script tx i cause) =>
    match messages hash (failedPrefix projection prepared receipts) with
    | .error e => .error e
    | .ok () => .error (.script tx i cause)
  | .error e => .error e

def checkM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt) :
    m (Except Error Unit) :=
  match collect projection prepared receipts with
  | .error (.script tx i cause) => do
    match ← messagesM exchange job (failedPrefix projection prepared receipts) with
    | .error e => pure (.error e)
    | .ok () => pure (.error (.script tx i cause))
  | .error e => pure (.error e)
  | .ok work => messagesM exchange job work

end Zcash.Validation.Historical.ScriptExecution
