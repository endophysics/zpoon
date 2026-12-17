module

public import Zcash.Validation.Historical.ScriptDigestSpec
public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V6.Exec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptDigest

open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open Zcash.Transaction.Digest.V5 (Node)
open Zcash.Transaction.Digest.V5.Staged (Scope runM)
open Zcash.Pools.Transparent.Script

inductive Error where
  | suffix | message | discrepancy
  | schedule (error : Zcash.Transaction.Digest.V5.Staged.Error)
  deriving DecidableEq, Repr

def signingTree (tx : ActionAuthorization.TxView) (previous : List Output)
    (input : Nat) (trial : VM.Trial) : Except Error Node := do
  if trial.candidate.operand ≠ trial.der.push trial.tag then throw .suffix
  match tx with
  | .v5 view => (Zcash.Transaction.SignatureDigest.V5.tree view (context previous input trial)).mapError fun _ => .message
  | .v6 view => (Zcash.Transaction.SignatureDigest.V6.tree view (context previous input trial)).mapError fun _ => .message

/-- Square pairing keeps all Script calls distinct across inputs and trace
ordinals; 0 through 3 are reserved for the existing authorization scopes. -/
def signingScope (job txIndex input eventIndex : Nat) (tx : ActionAuthorization.TxView) : Scope :=
  ⟨job, txIndex, input, some (4 + (input + eventIndex) ^ 2 + input),
    match tx with | .v5 _ => none | .v6 _ => some 6⟩

def message (hash : Interpretation) (tx : ActionAuthorization.TxView) (previous : List Output)
    (input : Nat) (trial : VM.Trial) : Except Error Digest :=
  (signingTree tx previous input trial).map (·.eval hash)

/-- Used by the collector at the exact suspension, before the remainder of
its trace exists. The same constructor is used by the transcript checker. -/
def messageM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input eventIndex : Nat)
    (trial : VM.Trial) : m (Except Error Digest) :=
  match signingTree tx previous input trial with
  | .error e => pure (.error e)
  | .ok node => do
    match ← runM exchange (signingScope job txIndex input eventIndex tx) node with
    | .error e => pure (.error (.schedule e))
    | .ok digest => pure (.ok digest)

def compare (computed : Digest) (observed : ByteArray) : Except Error Unit :=
  if computed.val = observed then .ok () else .error .discrepancy

def check (hash : Interpretation) (tx : ActionAuthorization.TxView) (previous : List Output)
    (input : Nat) : List VM.Event → Except Error Unit
  | [] => .ok ()
  | .verify trial digest _ :: rest => do
    let computed ← message hash tx previous input trial
    compare computed digest
    check hash tx previous input rest
  | _ :: rest => check hash tx previous input rest

def checkFromM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input : Nat) :
    Nat → List VM.Event → m (Except Error Unit)
  | _, [] => pure (.ok ())
  | ordinal, .verify trial digest _ :: rest => do
    match ← messageM exchange job txIndex tx previous input ordinal trial with
    | .error e => pure (.error e)
    | .ok computed =>
      match compare computed digest with
      | .error e => pure (.error e)
      | .ok _ => checkFromM exchange job txIndex tx previous input (ordinal + 1) rest
  | ordinal, _ :: rest => checkFromM exchange job txIndex tx previous input (ordinal + 1) rest

def checkM [Monad m] (exchange : List Request → m (List Reply)) (job txIndex : Nat)
    (tx : ActionAuthorization.TxView) (previous : List Output) (input : Nat)
    (events : List VM.Event) : m (Except Error Unit) :=
  checkFromM exchange job txIndex tx previous input 0 events

end Zcash.Validation.Historical.ScriptDigest
