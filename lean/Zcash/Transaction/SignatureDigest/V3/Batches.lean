import Zcash.Primitives.Blake2b256.Batch.Exec
import Zcash.Transaction.SignatureDigest.V3.Exec

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Primitives.Blake2b256

namespace Batches


/-- The checked staged path distinguishes a V3/context refusal, an untrusted
transport refusal, and an impossible-for-a-plan final cardinality. -/
inductive Error where
  | digest (error : Zcash.Transaction.SignatureDigest.V3.Error)
  | batch (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | finalCardinality
  deriving DecidableEq

/-- Bind all component and final requests to the selected transparent input;
the no-input target consistently uses zero. -/
def targetIndex : Context → Nat
  | { target := .noTransparentInput, .. } => 0
  | { target := .transparent index _ _, .. } => index

def componentRequests (job occurrence : Nat) (context : Context) (plan : Plan) :
    List Zcash.Primitives.Blake2b256.Batch.Request :=
  Zcash.Primitives.Blake2b256.Batch.plan job occurrence (targetIndex context) plan.componentMessages

def finalRequest (job occurrence : Nat) (context : Context) (plan : Plan)
    (message : ByteArray) : Zcash.Primitives.Blake2b256.Batch.Request :=
  Zcash.Primitives.Blake2b256.Batch.request job occurrence (targetIndex context) .final plan.finalPerson message

/-- The pure two-stage meaning of a plan.  `none` represents an invalid
component cardinality, not a zero digest or a provider result. -/
def evaluatePlan (hash : Interpretation) (plan : Plan) : Option Digest :=
  let components := plan.componentMessages.map fun message => hash message.2.1 message.2.2
  (plan.finalMessage components).map (hash plan.finalPerson)

/-- The explicit operational size premise for every component and the one
final preimage selected by a concrete interpretation. -/
def WithinLimit (hash : Interpretation) (plan : Plan) : Prop :=
  Zcash.Primitives.Blake2b256.Batch.WithinLimit
    (plan.componentMessages.map fun message => message.2.2) ∧
  match plan.finalMessage (plan.componentMessages.map fun message => hash message.2.1 message.2.2) with
  | none => True
  | some message => message.size ≤ Zcash.Primitives.Blake2b256.Batch.maxInputBytes

/-- Empty component batches have no primitive work and deliberately make no
provider call or trace frame. -/
def exchangeNonemptyM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (requests : List Zcash.Primitives.Blake2b256.Batch.Request) :
    m (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  if requests.isEmpty then pure [] else exchange requests

/-- Execute already-planned active components, validate their exact replies,
then construct and execute the single final request. -/
def runPlanM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job occurrence : Nat) (context : Context) (plan : Plan) :
    m (Except Error Digest) := do
  let components := componentRequests job occurrence context plan
  match Zcash.Primitives.Blake2b256.Batch.planWithin components with
  | .error error => pure (.error (.batch error))
  | .ok requests =>
    match Zcash.Primitives.Blake2b256.Batch.check requests (← exchangeNonemptyM exchange requests) with
    | .error error => pure (.error (.batch error))
    | .ok digests =>
      match plan.finalMessage digests with
      | none => pure (.error .finalCardinality)
      | some message =>
        let request := finalRequest job occurrence context plan message
        match Zcash.Primitives.Blake2b256.Batch.planWithin [request] with
        | .error error => pure (.error (.batch error))
        | .ok requests =>
          match Zcash.Primitives.Blake2b256.Batch.check requests (← exchange requests) with
          | .error error => pure (.error (.batch error))
          | .ok [digest] => pure (.ok digest)
          | .ok _ => pure (.error .finalCardinality)

/-- Decode/plan first, then execute exactly the two required primitive phases. -/
def runM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) :
    m (Except Error Digest) :=
  match plan view context with
  | .error error => pure (.error (.digest error))
  | .ok plan => runPlanM exchange job occurrence context plan

/-- Decode the caller's exact bounded V3 interval before issuing any primitive
request, retaining the parsed source view with the checked digest. -/
def decodeExactM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job occurrence : Nat) (cursor : Zcash.Encoding.Fields.Cursor) (context : Context) :
    m (Except Error (Digest × Zcash.Transaction.V3.View)) := do
  match Zcash.Transaction.V3.decodeExact cursor with
  | .error error => pure (.error (.digest (.wire error)))
  | .ok view =>
    match ← runM exchange job occurrence view context with
    | .error error => pure (.error error)
    | .ok digest => pure (.ok (digest, view))

def decodeExact (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
    List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job occurrence : Nat) (cursor : Zcash.Encoding.Fields.Cursor) (context : Context) :
    Except Error (Digest × Zcash.Transaction.V3.View) :=
  decodeExactM (m := Id) exchange job occurrence cursor context

def run (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
    List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) :
    Except Error Digest :=
  runM (m := Id) exchange job occurrence view context

end Batches

end Zcash.Transaction.SignatureDigest.V3
