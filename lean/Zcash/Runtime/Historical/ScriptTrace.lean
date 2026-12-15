import Zcash.Runtime.Historical.ScriptBackend
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.ScriptExecutionExec

namespace Zcash.Runtime.Historical.ScriptTrace

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical.ScriptExecution (selected program spends version)
open ActionAuthorization (TxView)

/-- The runtime only proposes transcripts. The pure and staged consumers
reconstruct the complete plan, including all control-dependent calls. -/
def drive (call : Nat → VM.Event → IO VM.Event) (plan : VM.Plan Unit)
    (events : Array VM.Event := #[]) : IO (List VM.Event × Except VM.Failure Unit) := do
  match plan with
  | .done result => return (events.toList, result)
  | .attempt c next => drive call next (events.push (.attempt c))
  | .hash site algorithm input next =>
    let answer ← call events.size (.hash site algorithm input .empty)
    let .hash _ _ _ output := answer | throw (IO.userError "script-backend protocol: expected hash")
    drive call (next output) (events.push answer)
  | .verify trial next =>
    let answer ← call events.size (.verify trial .empty false)
    let .verify _ _ valid := answer | throw (IO.userError "script-backend protocol: expected verification")
    drive call (next valid) (events.push answer)

/-- The first pass through a dynamically selected tree requests BLAKE digests
from a persistent worker. The second pass consumes those *same* replies via
`Staged.runM`, including its full echoed-request and width checks. -/
abbrev Batches := IO.Ref (Array (List Batch.Reply))

def answer (backend : ScriptBackend.Backend) (batches : Batches) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (identity : Json)
    (ordinal : Nat) (event : VM.Event) : IO VM.Event := do
  let context := Json.mkObj [("source", identity), ("job", toJson job), ("transaction", toJson txIndex),
    ("version", toJson (version tx)), ("branch", toJson tx.branch), ("input", toJson input),
    ("ordinal", toJson ordinal)]
  match event with
  | .attempt _ => throw (IO.userError "script-backend protocol: attempt is local")
  | .hash .. => backend.call context event
  | .verify trial .. =>
    let exchange := fun requests => do
      let replies ← backend.blake requests
      batches.modify (·.push replies)
      return replies
    match ← ScriptDigest.messageM exchange job txIndex tx previous input ordinal trial with
    | .error (.schedule (.batch .inputLimit)) => throw (IO.userError "script-backend resource: message")
    | .error e => throw (IO.userError s!"script-backend protocol: message {reprStr e}")
    | .ok digest => backend.call context (.verify trial digest.val false)

def attach (backend : ScriptBackend.Backend) (batches : Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt) :
    IO (List Receipt) := do
  -- A malformed or refused native frame must reach the usual completion
  -- guard unchanged. Never request work on a foreign previous-output vector.
  unless receipts.all (·.ok) && receipts.map (·.job) == prepared.jobs do return receipts
  let mut result := #[]
  let mut failed := false
  for r in receipts do
    if failed then
      result := result.push r
      continue
    match selected projection r.job with
    | none => result := result.push r
    | some tx =>
      let mut inputs := #[]
      let mut i := 0
      let origin := Json.mkObj [("rawSha256", .str r.job.rawSha256.displayHex),
        ("parent", .str r.job.parentHash.displayHex), ("profile", .str r.job.profileSha256),
        ("height", toJson r.job.height)]
      for wire in spends tx r.job.txIndex, coin in r.job.previousOutputs do
        if failed then break
        let (events, verdict) ← drive (answer backend batches job r.job.txIndex tx r.job.previousOutputs i origin)
          (program tx i wire coin)
        inputs := inputs.push (i,events)
        i := i+1
        if let .error _ := verdict then failed := true
      result := result.push { r with scriptExecution := some ⟨r.job, version tx, tx.branch, inputs.toList⟩ }
  return result.toList

structure Capture where
  receipts : List Receipt
  replies : Array (List Batch.Reply)
  position : IO.Ref Nat

def capture (path : String) (job : Nat) (projection : MixedBlockProjection.Projection)
    (prepared : Prepared) (receipts : List Receipt) : IO Capture := do
  let provider ← ScriptBackend.Backend.create path
  try
    let batches ← IO.mkRef #[]
    let enriched ← attach provider batches job projection prepared receipts
    return ⟨enriched, ← batches.get, ← IO.mkRef 0⟩
  finally
    provider.stop

/-- Only Script signing coordinates use retained replies. Other domains
keep their existing exchange, including the independent Sapling calls. -/
def Capture.exchange [Monad m] [MonadLiftT IO m] (run : Capture)
    (other : List Batch.Request → m (List Batch.Reply)) (requests : List Batch.Request) :
    m (List Batch.Reply) := do
  if ((requests.head?.bind (·.signingRequest)).getD 0) < 4 then other requests
  else
    let i ← liftM (run.position.get : IO Nat)
    liftM (run.position.set (i+1) : IO Unit)
    pure (run.replies[i]?.getD [])

def Capture.exhausted (run : Capture) : IO Bool := do
  return (← run.position.get) == run.replies.size

/-- Fault injection is selected only by the checked-history probe. Mutate the
actual completed input, not a reconstruction that never reaches finishM. -/
def challenge (name : String) (receipts : List Receipt) : IO (List Receipt) := do
  let mut result := #[]
  let mut changed := false
  for r in receipts do
    let some t := r.scriptExecution | result := result.push r; continue
    let (i,events) :: tail := t.inputs | result := result.push r; continue
    let isCheck := fun (e : VM.Event) => match e with | .verify .. => true | _ => false
    if changed || !events.any isCheck then result := result.push r; continue
    let mutated := events.map fun event =>
      match event with
      | .verify trial digest valid =>
        match name with
        | "foreign-key" => .verify {trial with candidate := {trial.candidate with key := .empty}} digest valid
        | "wrong-digest" | "wrong-digest-false" =>
          .verify trial (digest.set! 0 (digest[0]! ^^^ 1)) (valid && name != "wrong-digest-false")
        | "wrong-result" => .verify trial digest (!valid)
        | _ => event
      | _ => event
    let altered ← match name with
      | "missing" => pure { t with inputs := (i, events.dropLast) :: tail }
      | "surplus" => pure { t with inputs := (i, events ++ events) :: tail }
      | "wrong-index" => pure { t with inputs := (i+1, events) :: tail }
      | "wrong-source" => pure { t with job := { t.job with txIndex := t.job.txIndex + 1 } }
      | "wrong-branch" => pure { t with branch := t.branch + 1 }
      | "foreign-key" | "wrong-digest" | "wrong-digest-false" | "wrong-result" =>
        pure { t with inputs := (i, mutated) :: tail }
      | _ => throw (IO.userError "unknown execution challenge")
    result := result.push {r with scriptExecution := some altered}
    changed := true
  unless changed do throw (IO.userError "challenge did not reach a signature check")
  return result.toList

def traceJson (receipts : List Receipt) : Json := .arr <| (receipts.filterMap fun r =>
  r.scriptExecution.map fun t => Json.mkObj [
    ("job", ((Protocol.encodeJobs [t.job]).getArrVal? 0).toOption.getD .null),
    ("version", toJson t.version), ("branch", toJson t.branch),
    ("inputs", .arr <| t.inputs.toArray.map fun (i, events) => Json.mkObj
      [("inputIndex", toJson i), ("events", .arr (events.toArray.map ScriptBackend.eventJson))])]).toArray

end Zcash.Runtime.Historical.ScriptTrace
