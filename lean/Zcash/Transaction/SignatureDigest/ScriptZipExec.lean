module

public import Zcash.Transaction.SignatureDigest.ScriptZipSpec
public import Zcash.Transaction.SignatureDigest.V3.Exec
public import Zcash.Transaction.SignatureDigest.V4.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.ScriptZip

open Zcash.Primitives.Blake2b256

/-- Context errors and transport errors remain distinct. -/
inductive Error where
  | contextV3
  | contextV4
  | batch (error : Batch.Error)
  | finalCardinality
  deriving Repr, DecidableEq

def plan (view : View) (ctx : Context) : Except Error Plan :=
  match view with
  | .v3 view => (V3.plan view ctx).mapError fun _ => .contextV3
  | .v4 view => (V4.plan view ctx).mapError fun _ => .contextV4

def digest (hash : Interpretation) (view : View) (ctx : Context) : Except Error Digest :=
  match view with
  | .v3 view => (V3.digest hash view ctx).mapError fun _ => .contextV3
  | .v4 view => (V4.digest hash view ctx).mapError fun _ => .contextV4

def View.version : View → Nat
  | .v3 _ => 3
  | .v4 _ => 4

/-- Retain the owner's component schedule and input index, adding the dynamic
trial identity to every request before it reaches the provider. -/
def scopeRequest (signingRequest version : Nat) (request : Batch.Request) : Batch.Request :=
  { request with signingRequest := some signingRequest, version := some version }

def componentRequests (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (planned : Plan) : List Batch.Request :=
  (Staged.componentRequests job txIndex ctx planned).map (scopeRequest signingRequest view.version)

def finalRequest (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (planned : Plan) (message : ByteArray) : Batch.Request :=
  scopeRequest signingRequest view.version (Staged.finalRequest job txIndex ctx planned message)

/-- The existing ordered plan is checked before each provider call, with all
association fields including the signing request and version checked on reply. -/
def runPlanM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (planned : Plan) :
    m (Except Error Digest) := do
  let components := componentRequests job txIndex signingRequest view ctx planned
  match Batch.planWithin components with
  | .error error => return .error (.batch error)
  | .ok requests =>
    match Batch.check requests (← Staged.exchangeNonemptyM exchange requests) with
    | .error error => return .error (.batch error)
    | .ok digests =>
      match planned.finalMessage digests with
      | none => return .error .finalCardinality
      | some message =>
        let request := finalRequest job txIndex signingRequest view ctx planned message
        match Batch.planWithin [request] with
        | .error error => return .error (.batch error)
        | .ok requests =>
          match Batch.check requests (← exchange requests) with
          | .error error => return .error (.batch error)
          | .ok [digest] => return .ok digest
          | .ok _ => return .error .finalCardinality

def digestM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) :
    m (Except Error Digest) := do
  match plan view ctx with
  | .error error => return .error error
  | .ok planned => runPlanM exchange job txIndex signingRequest view ctx planned

end Zcash.Transaction.SignatureDigest.ScriptZip
