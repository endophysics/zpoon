module

public import Zcash.Validation.Historical.ScriptDigestSpec
public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Transaction.SignatureDigest.Sprout.Exec
public import Zcash.Transaction.SignatureDigest.ScriptZipExec
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V6.Exec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Transaction.Digest.V5.Staged (Scope runM)
open Zcash.Pools.Transparent.Script Zcash.Transaction.SignatureDigest

inductive Error where
  | suffix | message | discrepancy
  | zip (error : ScriptZip.Error)
  | schedule (error : Zcash.Transaction.Digest.V5.Staged.Error)
  deriving DecidableEq, Repr

/-- The SHA primitive is independently interpreted. BLAKE callers instead
reduce their version-specific schedule before consuming a verification. -/
inductive Demand where
  | sha256d (preimage : ByteArray)
  | ready (digest : Digest)

def Demand.value (p : VM.Primitives) : Demand → ByteArray
  | .sha256d bytes => (p.hash .hash256 bytes).val
  | .ready d => d.val

inductive Plan where
  | sprout (bytes : ByteArray)
  | zip (view : ScriptZip.View) (ctx : Context)
  | modern (node : Node)

def plan (tx : TxView) (previous : List Output) (input : Nat) (trial : VM.Trial) : Except Error Plan :=
  if trial.candidate.operand ≠ trial.der.push trial.tag then .error .suffix else
  match tx with
  | .sprout v =>
    match previous[input]? with
    | none => .error .message
    | some coin =>
      let ctx := target 0 input trial coin
      if trial.candidate.site.program.size ≤ 10000 then
        ((Sprout.preimage v ctx).map Plan.sprout).mapError fun _ => .message
      else .error .message
  | .zip v branch =>
    match previous[input]? with
    | none => .error .message
    | some coin => .ok (.zip v (target branch input trial coin))
  | .v5 v => ((V5.tree v (context previous input trial)).map Plan.modern).mapError fun _ => .message
  | .v6 v => ((V6.tree v (context previous input trial)).map Plan.modern).mapError fun _ => .message

/-- Square pairing keeps all Script calls distinct across inputs and trace
ordinals; 0 through 3 are reserved for the existing authorization scopes. -/
def signingRequest (input eventIndex : Nat) := 4 + (input + eventIndex) ^ 2 + input

def signingScope (job txIndex input eventIndex : Nat) (tx : TxView) : Scope :=
  ⟨job, txIndex, input, some (signingRequest input eventIndex),
    match tx with | .v6 _ => some 6 | _ => none⟩

def message (hash : Interpretation) (tx : TxView) (previous : List Output)
    (input : Nat) (trial : VM.Trial) : Except Error Demand := do
  match ← plan tx previous input trial with
  | .sprout bytes => return .sha256d bytes
  | .zip v ctx => return .ready (← (ScriptZip.digest hash v ctx).mapError .zip)
  | .modern node => return .ready (node.eval hash)

/-- The collector uses this at suspension, before ECDSA. The transcript
checker independently regenerates the same request at the same ordinal. -/
def messageM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input eventIndex : Nat)
    (trial : VM.Trial) (derivedWorkspace : Bool := false) : m (Except Error Demand) := do
  match plan tx previous input trial with
  | .error e => return .error e
  | .ok (.sprout bytes) => return .ok (.sha256d bytes)
  | .ok (.zip v ctx) =>
    let answer ← ScriptZip.digestM exchange job txIndex (signingRequest input eventIndex) v ctx
    return (answer.map Demand.ready).mapError .zip
  | .ok (.modern node) =>
    let scope := signingScope job txIndex input eventIndex tx
    let work := Zcash.Transaction.Digest.V5.Staged.compile node
    let limit := if derivedWorkspace then work.required else Batch.maxInputBytes
    let answer ← Zcash.Transaction.Digest.V5.Staged.runWorkM exchange scope limit work.weight work
    return (answer.map Demand.ready).mapError .schedule

/-- A SHA reply must be a hash of this exact preimage at this site, and
its output must be the actual input to ECDSA, even when verification failed. -/
def consume (trial : VM.Trial) (observed : ByteArray) (signing : List VM.Event) :
    Demand → Except Error (List VM.Event)
  | .ready d => if d.val = observed then .ok signing else .error .discrepancy
  | .sha256d bytes =>
    match signing with
    | first :: rest =>
      if first = .hash trial.candidate.site .hash256 bytes observed ∧ observed.size = 32 then .ok rest
      else .error .discrepancy
    | [] => .error .discrepancy

def check (hash : Interpretation) (tx : TxView) (previous : List Output) (input : Nat) :
    List VM.Event → List VM.Event → Except Error Unit
  | [], [] => .ok ()
  | [], _ :: _ => .error .discrepancy
  | .verify trial digest _ :: rest, signing => do
    let computed ← message hash tx previous input trial
    let remaining ← consume trial digest signing computed
    check hash tx previous input rest remaining
  | _ :: rest, signing => check hash tx previous input rest signing

def checkFromM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) :
    Nat → List VM.Event → List VM.Event → m (Except Error Unit)
  | _, [], [] => pure (.ok ())
  | _, [], _ :: _ => pure (.error .discrepancy)
  | ordinal, .verify trial digest _ :: rest, signing => do
    match ← messageM exchange job txIndex tx previous input ordinal trial with
    | .error e => pure (.error e)
    | .ok computed =>
      match consume trial digest signing computed with
      | .error e => pure (.error e)
      | .ok remaining => checkFromM exchange job txIndex tx previous input (ordinal + 1) rest remaining
  | ordinal, _ :: rest, signing => checkFromM exchange job txIndex tx previous input (ordinal + 1) rest signing

def checkM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (events signing : List VM.Event) :
    m (Except Error Unit) :=
  checkFromM exchange job txIndex tx previous input 0 events signing

end Zcash.Validation.Historical.ScriptDigest
