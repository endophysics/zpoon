module

public import Zcash.Commitments.History.Plan
public import Zcash.Primitives.Blake2b256.Batch.Exec

@[expose] public section

namespace Zcash.Validation.Historical.HistoryStaged

open Zcash.Commitments.History (HashCall HashRole Plan)
open Zcash.Primitives.Blake2b256 (Digest)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Stage)

inductive Phase where
  | parent
  | next
  deriving DecidableEq, Repr

def Phase.occurrence : Phase → Nat
  | .parent => 0
  | .next => 1

private def stage : HashRole → Stage
  | .carry => .historyCarry
  | .bag => .historyBag
  | .root => .historyRoot

inductive Error where
  | history (error : Zcash.Commitments.History.Error)
  | requestLimit
  | roundLimit
  | reply (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | transportFailure
  | malformedReply
  deriving DecidableEq, Repr

/-- The uint32 cache domain has at most 32 peaks and 32 carried levels;
each phase needs at most one final serialized-root hash. These are operational
limits checked independently of consensus. -/
def maxRounds : Nat := 64

def jobBound : Nat := 2 ^ 64

private def withinLimits (job : Nat) (phase : Phase) (call : HashCall) : Bool :=
  let nodes := if call.role = .root then 1 else 2
  let minBytes := nodes * call.epoch.format.nodeMinBytes
  let maxBytes := nodes * call.epoch.format.nodeMaxBytes
  job < jobBound && call.leaves > 0 && call.start + call.leaves < 2 ^ 32 &&
    minBytes ≤ call.message.size && call.message.size ≤ maxBytes &&
    !(phase = .parent && call.role = .carry)

@[no_expose]
def checkedRequest (job : Nat) (phase : Phase) (call : HashCall) : Except Error Request :=
  if withinLimits job phase call then .ok {
    job
    occurrence := phase.occurrence
    stage := stage call.role
    index := call.start * 2 ^ 32 + call.leaves
    personalization := call.epoch.personalization
    input := call.message
  }
  else .error .requestLimit

def checkReply (request : Request) (replies : List Reply) : Except Error Digest := do
  match ← (Zcash.Primitives.Blake2b256.Batch.check [request] replies).mapError Error.reply with
  | [digest] => pure digest
  | _ => throw (.reply .wrongCardinality)

/-- The exchange sees the exact call for receipt recording. Only the checked
wire request goes to the primitive. No continuation runs on an unchecked or
missing digest. -/
def runLoop [Monad m] (exchange : HashCall → Request → m (Except Error (List Reply)))
    (job : Nat) (phase : Phase) (remaining : Nat) (plan : Plan α) : m (Except Error α) := do
  match plan with
  | .done value => pure (.ok value)
  | .fail error => pure (.error (.history error))
  | .hash call resume =>
    match remaining with
    | 0 => pure (.error .roundLimit)
    | remaining + 1 =>
      match checkedRequest job phase call with
      | .error error => pure (.error error)
      | .ok request =>
        match (← exchange call request) >>= checkReply request with
        | .error error => pure (.error error)
        | .ok digest => runLoop exchange job phase remaining (resume digest)

def run [Monad m] (exchange : HashCall → Request → m (Except Error (List Reply)))
    (job : Nat) (phase : Phase) (plan : Plan α) : m (Except Error α) :=
  runLoop exchange job phase maxRounds plan

def traceExchange (_ : HashCall) (_ : Request) : StateM (List (List Reply)) (Except Error (List Reply)) :=
  fun
  | [] => (.error (.reply .wrongCardinality), [])
  | replies :: remaining => (.ok replies, remaining)

/-- Replay the very same checks as the IO worker, additionally requiring that
no recorded reply rounds remain after a successful phase. -/
def replay (job : Nat) (phase : Phase) (plan : Plan α) (trace : List (List Reply)) : Except Error α :=
  match (run traceExchange job phase plan).run trace with
  | (result, []) => result
  | (.error error, _ :: _) => .error error
  | (.ok _, _ :: _) => .error (.reply .wrongCardinality)

end Zcash.Validation.Historical.HistoryStaged
