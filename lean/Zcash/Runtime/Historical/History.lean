module

public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Runtime.Historical.ScriptBackendSchema
public import Zcash.Validation.Historical.HistoryExec
public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Validation.Historical.HistoryStaged

public section

namespace Zcash.Runtime.Historical.History

open Lean Zcash.Types Zcash.Validation.Historical
open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Primitives.Historical (Receipt)
open ScriptBackend (Wire)

def childConfig : IO.Process.StdioConfig := ⟨.piped, .piped, .inherit⟩
def maxFrameBytes : Nat := 2048

structure Session where private mk ::
  child : IO.Process.Child childConfig
  replies : Frames.Reader

structure Backend where private mk ::
  path : String
  session : IO.Ref (Option Session)
  nextJob : IO.Ref Nat

def Backend.create (path : String) : IO Backend := do
  pure ⟨path, ← IO.mkRef none, ← IO.mkRef 1⟩

private def openSession (backend : Backend) : IO Session := do
  if let some session ← backend.session.get then return session
  let child ← IO.Process.spawn { toStdioConfig := childConfig, cmd := backend.path, args := #["--history-lines"] }
  let session := ⟨child, ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle child.stdout) maxFrameBytes⟩
  backend.session.set (some session)
  return session

def Backend.stop (backend : Backend) : IO Unit := do
  if let some session ← backend.session.swap none then
    if (← session.child.tryWait).isNone then
      session.child.kill
      let _ ← session.child.wait
      pure ()

/-- A rejected reply may leave a readable frame in the pipe. Retire that
session before a checked consumer returns its refusal, even if cleanup fails. -/
def Backend.retireRejectedStream (backend : Backend) : HistoryStaged.Error → IO Unit
  | .reply _ | .malformedReply | .transportFailure => try backend.stop catch _ => pure ()
  | _ => pure ()

private def formatNumber : Zcash.Commitments.History.Format → Nat
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

private def parseHistoryReply (row : Json) : Except String Reply := do
  let object ← row.getObj?
  unless object.foldl (init := true) (fun valid field _ => valid &&
      ["job", "occurrence", "stage", "index", "personalization", "input", "digest", "request"].contains field) do
    throw "unexpected history reply field"
  Zcash.Runtime.SignatureDigest.parseReply row

private def record (trace : IO.Ref (Array Json)) (call : HashCall) (request : Json)
    (replies : Array Json) : IO Unit :=
  trace.modify (·.push (Json.mkObj [
    ("format", toJson (formatNumber call.epoch.format)), ("branchId", toJson call.epoch.branch.toNat),
    ("request", request), ("replies", .arr replies)]))

private def wireFields (request : Request) : List (String × Wire) :=
  [("job", .nat request.job), ("occurrence", .nat request.occurrence),
   ("stage", .symbol (SignatureDigest.stageName request.stage)), ("index", .nat request.index),
   ("personalization", .hex request.personalization.val), ("input", .hex request.input)] ++
    (request.signingRequest.toList.map fun n => ("request", .nat n)) ++
    (request.version.toList.map fun n => ("version", .nat n))

private def requestWire (request : Request) : Wire := .object (wireFields request)

private def replyWire (reply : Reply) : Wire :=
  .object (wireFields reply.request ++ [("digest", .hex reply.digest)])

def requestLine (request : Request) : String := Wire.line [requestWire request]

def replyLine (reply : Reply) : String := Wire.line [replyWire reply]

/-- Same checked singleton and phase trace, without access to any worker.
The line guard excludes the terminating LF, as does the native worker. -/
def concreteExchange (trace : IO.Ref (Array Json))
    (call : HashCall) (request : Request) : IO (Except HistoryStaged.Error (List Reply)) := do
  let wire := requestWire request
  if (Wire.line [wire]).utf8ByteSize > maxFrameBytes + 1 then return .error .requestLimit
  match ConcreteBlake.historyExchange call request with
  | .error error => return .error error
  | .ok replies =>
    let rows := replies.map replyWire
    if (Wire.line rows).utf8ByteSize > maxFrameBytes + 1 then return .error .requestLimit
    record trace call wire.json (rows.toArray.map (·.json))
    return .ok replies

def Backend.exchange (backend : Backend) (trace : IO.Ref (Array Json))
    (call : HashCall) (request : Request) : IO (Except HistoryStaged.Error (List Reply)) := do
  let wire := requestWire request
  let line := Wire.line [wire]
  if line.utf8ByteSize > maxFrameBytes + 1 then return .error .requestLimit
  let response : Except HistoryStaged.Error (Array Json) ← try
    let session ← openSession backend
    session.child.stdin.putStr line
    session.child.stdin.flush
    match ← session.replies.readFrame with
    | .error _ => pure (.error .malformedReply)
    | .ok none => pure (.error .transportFailure)
    | .ok (some bytes) => pure ((Json.parse bytes >>= Json.getArr?).mapError fun _ => .malformedReply)
  catch _ => pure (.error .transportFailure)
  let decoded := response >>= fun rows => do
    let replies ← (rows.mapM parseHistoryReply).mapError
      (fun _ => HistoryStaged.Error.malformedReply)
    pure (rows, replies)
  match decoded with
  | .error error => return .error error
  | .ok (rows, replies) =>
    record trace call wire.json rows
    return .ok replies.toList

private def constructionReason : Zcash.Commitments.History.Error → String
  | .capacity => "history capacity exceeded"
  | error => s!"history representation failed: {reprStr error}"

private def stagedReason : HistoryStaged.Error → String
  | .history error => constructionReason error
  | .requestLimit => "history request limit exceeded"
  | .roundLimit => "history round limit exceeded"
  | .reply error => s!"history reply check failed: {reprStr error}"
  | .transportFailure => "history primitive transport failed"
  | .malformedReply => "history primitive reply malformed"

inductive FinalizeError where
  | checked (error : CheckedHistory.Error)
  | staged (error : HistoryStaged.Error)
  | jobLimit

private def failureResponse : FinalizeError → WorkerResponse × Bool
  | .checked (.rejected .receipt) => (.operational "receipt coverage failed", true)
  | .checked (.rejected reason) => (.rejected .finalize reason, false)
  | .checked (.history error) => (.operational (constructionReason error), false)
  | .checked .combinedReceipt => (.rejected .finalize .commitment, false)
  | .checked .receiptDisagreement => (.operational "history receipt disagrees", false)
  | .checked .nativeHistoryFailure => (.operational "native history receipt failed", false)
  | .checked .nativeHistoryShape => (.operational "native history receipt malformed", false)
  | .checked .constructedHistoryShape => (.operational "constructed history invariant failed", false)
  | .checked .policy => (.operational "history epoch policy unavailable", false)
  | .checked .rawFraming => (.operational "history raw block framing failed", false)
  | .checked .rawMismatch => (.operational "history raw block fields disagree", false)
  | .staged error => (.operational (stagedReason error), false)
  | .jobLimit => (.operational "history job limit exceeded", false)

/-- The actual worker publication gate. Only success installs a new state.
The established receipt-coverage retry retains just the original preparation. -/
def publish (state : State) (prepared : Prepared) : Except FinalizeError State →
    Worker × WorkerResponse
  | .ok accepted => (.ready accepted none, .accepted accepted.height accepted.tip)
  | .error error =>
    let (response, retry) := failureResponse error
    (.ready state (if retry then some prepared else none), response)

theorem publish_failure (state : State) (prepared : Prepared) (error : FinalizeError) :
    (publish state prepared (.error error)).1 =
      .ready state (match error with
        | .checked (.rejected .receipt) => some prepared
        | _ => none) := by
  cases error with
  | checked error =>
    cases error with
    | rejected reason => cases reason <;> rfl
    | _ => rfl
  | _ => rfl

private def construct (backend : Backend) (prepared : Prepared) (receipts : List Receipt) :
    ExceptT FinalizeError IO (State × Json) := do
  let job ← backend.nextJob.get
  if job ≥ HistoryStaged.jobBound then throw .jobLimit
  backend.nextJob.set (job + 1)
  let parent ← ExceptT.mk (pure ((CheckedHistory.prepareFinalization prepared receipts).mapError FinalizeError.checked))
  let trace ← IO.mkRef #[]
  let next ← ExceptT.mk ((·.mapError FinalizeError.staged) <$>
    HistoryStaged.run (backend.exchange trace) job .parent parent)
  let result ← ExceptT.mk ((·.mapError FinalizeError.staged) <$>
    HistoryStaged.run (backend.exchange trace) job .next next)
  let accepted ← ExceptT.mk (pure (result.mapError FinalizeError.checked))
  let evidence := Json.mkObj [
    ("mode", "zip221-checked-v1"), ("backend", toJson backend.path), ("job", toJson job),
    ("profileSha256", toJson prepared.before.profile.profileSha256),
    ("height", toJson accepted.height), ("blockHash", toJson prepared.block.hash.displayHex),
    ("parentHash", toJson prepared.before.tip.displayHex), ("rawSha256", toJson prepared.block.rawSha256.displayHex),
    ("rounds", .arr (← trace.get))]
  return (accepted, evidence)

/-- The selected mode has no alternate finalizer for a pending block. Every
attempt uses a fresh job, and only the single worker's pending `Prepared`
constructs its two plans. No retry retains a partial hash continuation. -/
def finalize (backend : Backend) (worker : Worker) (receipts : List Receipt) :
    IO (Worker × WorkerResponse × Option Json) := do
  let .ready state (some prepared) := worker | do
    let (next, response) := workerFinalize worker receipts
    return (next, response, none)
  let result ← (construct backend prepared receipts).run
  if let .error (.staged error) := result then
    backend.retireRejectedStream error
  let (next, response) := publish state prepared (result.map Prod.fst)
  return (next, response, result.toOption.map Prod.snd)

end Zcash.Runtime.Historical.History
