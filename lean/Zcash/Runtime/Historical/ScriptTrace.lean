module

public import Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.ScriptExecutionExec

public section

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

/-- The first pass computes the dynamically selected BLAKE digests before
verification. The second pass consumes the retained replies via `Staged.runM`. -/
abbrev Batches := IO.Ref (Array (List Batch.Reply))

def answer (backend : ScriptBackend.Backend) (batches : Batches) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (identity : Json)
    (ordinal : Nat) (event : VM.Event) (concrete : Bool := false) : IO VM.Event := do
  let context := Json.mkObj [("source", identity), ("job", toJson job), ("transaction", toJson txIndex),
    ("version", toJson (version tx)), ("branch", toJson tx.branch), ("input", toJson input),
    ("ordinal", toJson ordinal)]
  match event with
  | .attempt _ => throw (IO.userError "script-backend protocol: attempt is local")
  | .hash .. => backend.call context event
  | .verify trial .. =>
    let exchange := fun requests => do
      let replies ← if concrete then ScriptBackend.Backend.localBlake requests else backend.blake requests
      batches.modify (·.push replies)
      return replies
    match ← ScriptDigest.messageM exchange job txIndex tx previous input ordinal trial with
    | .error (.schedule (.batch .inputLimit)) => throw (IO.userError "script-backend resource: message")
    | .error e => throw (IO.userError s!"script-backend protocol: message {reprStr e}")
    | .ok digest => backend.call context (.verify trial digest.val false)

def attach (backend : ScriptBackend.Backend) (batches : Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (concrete : Bool := false) :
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
        let (events, verdict) ← drive (fun ordinal event =>
          answer backend batches job r.job.txIndex tx r.job.previousOutputs i origin ordinal event concrete)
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
  concrete : Bool
  mismatch : IO.Ref Bool

def capture (path : String) (job : Nat) (projection : MixedBlockProjection.Projection)
    (prepared : Prepared) (receipts : List Receipt) (concrete : Bool := false) : IO Capture := do
  let provider ← ScriptBackend.Backend.create path
  try
    let batches ← IO.mkRef #[]
    let enriched ← attach provider batches job projection prepared receipts concrete
    return ⟨enriched, ← batches.get, ← IO.mkRef 0, concrete, ← IO.mkRef false⟩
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
    let retained := run.replies[i]?.getD []
    if run.concrete then
      let expected ← liftM (ScriptBackend.Backend.localBlake requests)
      if retained != expected then
        liftM (run.mismatch.set true : IO Unit)
        return []
    pure retained

def Capture.replayMismatch (run : Capture) : IO Bool :=
  run.mismatch.get

def Capture.exhausted (run : Capture) : IO Bool := do
  return (← run.position.get) == run.replies.size

/-- Corrupt an actual retained local replay batch before the checked consumer runs. -/
def Capture.challengeReplay (run : Capture) (name : String) : IO Capture := do
  unless run.concrete do throw (IO.userError "replay challenge requires concrete capture")
  unless (← run.position.get) == 0 do throw (IO.userError "replay challenge requires fresh capture")
  let some batch := run.replies[0]? | throw (IO.userError "replay challenge did not reach a batch")
  let first :: tail := batch | throw (IO.userError "replay challenge did not reach a reply")
  if name == "replay-extra" then return {run with replies := run.replies.push batch}
  if name == "replay-drop" then return {run with replies := run.replies.pop}
  let mut target := 0
  let altered ← match name with
    | "replay-digest" =>
      if first.digest.isEmpty then throw (IO.userError "replay challenge has empty digest")
      pure ({first with digest := first.digest.set! 0 (first.digest[0]! ^^^ 1)} :: tail)
    | "replay-personalization" =>
      let p := first.request.personalization
      let bytes := p.val.set! 0 (p.val[0]! ^^^ 1)
      if h : bytes.size = 16 then
        let wrong := Zcash.Primitives.Blake2b256.hash ⟨bytes, h⟩ first.request.input
        pure ({first with digest := wrong.val} :: tail)
      else throw (IO.userError "unexpected personalization width")
    | "replay-missing" => pure tail
    | "replay-surplus" => pure (batch ++ [first])
    | "replay-job" => pure ({first with request := {first.request with job := first.request.job + 1}} :: tail)
    | "replay-role" =>
      let stage := if first.request.stage == .primitive then Batch.Stage.final else Batch.Stage.primitive
      pure ({first with request := {first.request with stage}} :: tail)
    | "replay-site" => pure ({first with request := {first.request with index := first.request.index + 1}} :: tail)
    | "replay-stale" =>
      let some index := (List.range run.replies.size).find? (fun i =>
        i > 0 && run.replies[i]?.getD [] != batch)
        | throw (IO.userError "replay challenge did not reach a distinct later batch")
      target := index
      pure batch
    | _ => throw (IO.userError "unknown replay challenge")
  let position ← IO.mkRef 0
  let mismatch ← IO.mkRef false
  return {run with replies := run.replies.set! target altered, position, mismatch}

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
