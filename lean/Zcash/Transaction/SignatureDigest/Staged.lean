module

public import Zcash.Primitives.Blake2b256.Batch.Exec
public import Zcash.Transaction.SignatureDigest.Context

@[expose] public section

namespace Zcash.Transaction.SignatureDigest

open Zcash.Primitives.Blake2b256

/-- An uncached digest selects an ordered list of personalized component
messages. The version-specific assembler binds their results to protocol slots
and refuses missing or surplus component replies. -/
structure Plan where
  componentMessages : List (Batch.Stage × Personalization × ByteArray)
  finalMessage : List Digest → Option ByteArray
  finalPerson : Personalization

namespace Staged

inductive Error (contextError : Type) where
  | digest (error : contextError)
  | batch (error : Batch.Error)
  | finalCardinality
  deriving DecidableEq

def componentRequests (job occurrence : Nat) (context : Context) (plan : Plan) : List Batch.Request :=
  Batch.plan job occurrence context.targetIndex plan.componentMessages

def finalRequest (job occurrence : Nat) (context : Context) (plan : Plan)
    (message : ByteArray) : Batch.Request :=
  Batch.request job occurrence context.targetIndex .final plan.finalPerson message

/-- Explicit operational limits, not wire or consensus validity. -/
def WithinLimit (hash : Interpretation) (plan : Plan) (limit : Nat := Batch.maxInputBytes) : Prop :=
  Batch.WithinLimit (plan.componentMessages.map fun message => message.2.2) limit ∧
  match plan.finalMessage (plan.componentMessages.map fun message => hash message.2.1 message.2.2) with
  | none => True
  | some message => message.size ≤ min limit Batch.maxInputBytes

/-- Empty component batches make no provider call or trace frame. -/
def exchangeNonemptyM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (requests : List Batch.Request) : m (List Batch.Reply) :=
  if requests.isEmpty then pure [] else exchange requests

/-- Validate association and digest widths before consuming any component
results; then issue and check exactly one dependent final request. -/
def runPlanM [Monad m] {contextError : Type}
    (exchange : List Batch.Request → m (List Batch.Reply))
    (job occurrence : Nat) (context : Context) (plan : Plan)
    (limit : Nat := Batch.maxInputBytes) : m (Except (Error contextError) Digest) := do
  let components := componentRequests job occurrence context plan
  match Batch.planWithin components limit with
  | .error error => return .error (.batch error)
  | .ok requests =>
    match Batch.check requests (← exchangeNonemptyM exchange requests) with
    | .error error => return .error (.batch error)
    | .ok digests =>
      match plan.finalMessage digests with
      | none => return .error .finalCardinality
      | some message =>
        let request := finalRequest job occurrence context plan message
        match Batch.planWithin [request] limit with
        | .error error => return .error (.batch error)
        | .ok requests =>
          match Batch.check requests (← exchange requests) with
          | .error error => return .error (.batch error)
          | .ok [digest] => return .ok digest
          | .ok _ => return .error .finalCardinality

end Staged

end Zcash.Transaction.SignatureDigest
