module
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Runtime.NU8Framing
public import Zcash.Experimental.NU8.Economics.LocalRecovery

public section
namespace Zcash.Runtime.NU8Recovery
open Lean Zcash.Types Zcash.Experimental.NU8 Zcash.Experimental.NU8.Economics
open Zcash.Runtime.Historical.Protocol

def request (job : RecoveryJob) : Json :=
  .mkObj [("recovery", .str "ironwood-v3"), ("rawSha256", .str job.rawSha256.displayHex),
    ("branchId", toJson job.branchId), ("actions", toJson (job.actions.map fun a =>
      LegacyIdentity.encodeHex (a.span.extract job.source.bytes)))]

private def success (job : RecoveryJob) (j : Json) : Decode Replies := do
  let o ← exactObject ["ok","ironwoodRecovery","recoveredOutputs"] j
  return ⟨job, ← values ironwoodTrace (← required o "ironwoodRecovery"),
    ← values (recoveredOutput .ironwoodCoinbaseRecovery) (← required o "recoveredOutputs")⟩

/-- Only one exact, source-bound invalid-note report is a negative recovery.
A successful report is still untrusted: `Economics.finish` must replay it. -/
def decode (job : RecoveryJob) (reply : Json) : Except Acceptance.Failure Replies := do
  let bad := Acceptance.Failure.provider "malformed recovery"
  if let .ok (.str _) := reply.getObjVal? "error" then throw (.provider "recovery error")
  let .ok valid := reply.getObjValAs? Bool "ok" | throw bad
  if valid then return ← (success job reply).mapError fun _ => bad
  let .ok index := reply.getObjValAs? Nat "actionIndex" | throw bad
  unless index < job.actions.length && reply == Json.mkObj [
      ("ok", .bool false), ("code", .str "invalid-note"), ("request", request job),
      ("actionIndex", toJson index)] do throw bad
  throw (.rejected "invalid-note")

/-- The refusal can echo the request. The successful native record has
twelve trace calls per Action; each serializes at most 2 KiB of input and
output bytes as hex, plus the 820-byte Action, note and recipient echoes. -/
def replyCapacity (job : RecoveryJob) (q : Json) : Nat :=
  NU8Framing.extent q + 4096 + job.actions.length * 65536

structure Exchange where
  status : Nat
  data : String

/-- Each nonempty job starts one native exchange, with a record budget
selected from its Action inventory. -/
def exchange (binary : String) (job : RecoveryJob) : IO Exchange :=
  let q := request job
  tryCatch (IO.FS.withTempFile fun file input => IO.FS.withTempFile fun _ output => do
    file.putStr (NU8Framing.line q)
    file.flush
    let delivered ← NU8Framing.supervise #["-I","-S","-B","tools/nu8_transport_exchange.py","--json-spool",
      "60000",toString (replyCapacity job q),"1048576",input.toString,output.toString,binary]
    match delivered with
    | .ok () => return ⟨0,← IO.FS.readFile output⟩
    | .error e => return ⟨(match e with
      | "capability" => 11 | "timeout" => 12 | "limit" => 14 | "cancelled" => 15
      | "malformed" => 16 | "retirement" => 17 | _ => 13), ""⟩)
    (fun _ => pure ⟨14,""⟩)

def nativeFrame (job : RecoveryJob) (run : Exchange) : Json :=
  let q := request job
  let parsed := Json.parse run.data
  let sent := if run.status == 11 then 0 else (NU8Framing.line q).utf8ByteSize
  .mkObj [("request",q),("exit",toJson run.status),
    ("response",parsed.toOption.getD (.str run.data)),("responseFrame",.str run.data),
    ("requestBytes",toJson sent),("responseBytes",toJson run.data.utf8ByteSize)]

def decodeExchange (job : RecoveryJob) (run : Exchange) : Except Acceptance.Failure Replies := do
  if run.status != 0 then
    throw (match run.status with
      | 11 => .operational "capability" | 12 => .operational "timeout"
      | 14 => .operational "limit" | 15 => .operational "cancelled"
      | 16 => .provider "malformed recovery" | 17 => .operational "recovery retirement"
      | _ => .provider "recovery process")
  let .ok reply := Json.parse run.data | throw (.provider "malformed recovery")
  decode job reply

def collect (binary : String) (job : RecoveryJob) (trace : IO.Ref (List Json)) :
    IO (Except Acceptance.Failure Replies) := do
  unless job.ready do return .error (.operational "recovery source")
  if job.actions.isEmpty then return .ok ⟨job,[],[]⟩
  let run ← exchange binary job
  trace.modify (nativeFrame job run :: ·)
  return decodeExchange job run

open Zcash.Pools.Orchard

inductive Mode where
  | native | lean | comparison
  deriving DecidableEq

structure Selection where
  mode : Mode := .native
  worker : Option String := none

def options (args : List String) : Selection × List String :=
  let (mode,args) := match args with
    | "--local-recovery" :: rest => (Mode.lean,rest)
    | "--compare-recovery" :: rest => (.comparison,rest)
    | _ => (.native,args)
  match args with
  | "--recovery-worker" :: worker :: rest => (⟨mode,some worker⟩,rest)
  | _ => (⟨mode,none⟩,args)

def callJson (c : Recovery.Call) : Json :=
  .mkObj [("role",toJson c.role),("input",toJson (LegacyIdentity.encodeHex c.input)),
    ("output",toJson (LegacyIdentity.encodeHex c.output))]

def stage : Recovery.Error → String
  | .transcript => "transcript"
  | .actionWidth => "actionWidth"
  | .outgoingScalar => "outgoingScalar"
  | .outgoingPoint => "outgoingPoint"
  | .authenticationFailure => "authenticationFailure"
  | .exceptional => "exceptional"
  | .plaintextVersion => "plaintextVersion"
  | .eskMismatch => "eskMismatch"
  | .commitmentMismatch => "commitmentMismatch"
  | .ephemeralKeyMismatch => "ephemeralKeyMismatch"

def stopJson (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop) : List (String × Json) :=
  [("stage",toJson (stage stop.stage)),("operation",toJson stop.operation),
    ("calls",toJson (stop.calls.map callJson))]

private def outputJson (r : LocalRecovery.Output) : Json :=
  let o := r.project
  .mkObj [("actionIndex",toJson r.index),("actionStart",toJson r.action.span.start),
    ("actionStop",toJson r.action.span.stop),("rho",toJson (LegacyIdentity.encodeHex (Recovery.wire r.action.nullifier))),
    ("calls",toJson (r.calls.map callJson)),("plaintext",toJson (LegacyIdentity.encodeHex r.note.plaintext)),
    ("recipient",toJson (LegacyIdentity.encodeHex o.recipient)),("value",toJson o.value),
    ("plaintextVersion",toJson o.plaintextVersion)]

def localRow (j : RecoveryJob) (r : LocalRecovery.Run) : Json :=
  let fields := [("ok",toJson r.refused.isNone),("outputs",toJson (r.rows.map outputJson))]
  let why := match r.refused with
    | none => []
    | some (.source i) => [("actionIndex",toJson i),("stage",.str "source")]
    | some (.note i stop) => ("actionIndex",toJson i) :: stopJson stop
  .mkObj [("implementation",.str "lean-ironwood-v3"),("generation",toJson j.generation),
    ("revision",toJson j.revision),("coinbaseStart",toJson j.source.position),
    ("coinbaseStop",toJson j.source.limit),("request",request j),("response",.mkObj (fields ++ why))]

/-- Native reports are stamped with the actual one-shot launch owner, not a
worker-supplied generation. A negative carries the exact decoded ordinal. -/
inductive NativeReport where
  | valid (reply : Replies)
  | invalid (job : RecoveryJob) (index : Nat)

def compare (j : RecoveryJob) (r : LocalRecovery.Run) (report : NativeReport) : Except Acceptance.Failure Replies :=
  let bad := .error (.provider "recovery comparison")
  let owner := match report with
    | .valid t => t.job
    | .invalid job _ => job
  if owner.generation ≠ j.generation then .error (.stale "recovery comparison")
  else if owner ≠ j then bad
  else match r.replies j, report, r.refused with
  | .ok localReply, .valid nativeReply, _ =>
    if localReply = nativeReply then .ok localReply else bad
  | .error (.rejected "invalid-note"), .invalid _ i, some (.note index _) =>
    if index = i then .error (.rejected "invalid-note") else bad
  | _, _, _ => bad

/-- Selection occurs before the result is available to economics. Comparison
does not return a worker-produced reply on either success or failure. -/
def selected (s : Selection) (binary : String) (j : RecoveryJob) (trace : IO.Ref (List Json)) :
    IO (Except Acceptance.Failure Replies) := do
  let worker := s.worker.getD binary
  if s.mode = .native then return ← collect worker j trace
  let ran := LocalRecovery.run j
  let result := ran.replies j
  let row := localRow j ran
  trace.modify (row :: ·)
  if s.mode = .lean || j.actions.isEmpty then return result
  match result with
  | .error (.operational _) => return result
  | _ => pure ()
  let nativeTrace ← IO.mkRef []
  let native ← collect worker j nativeTrace
  let observed ← nativeTrace.get
  unless observed.isEmpty do trace.modify fun rows => rows ++ observed
  let report ← match native with
    | .ok r => pure (.valid r)
    | .error (.rejected "invalid-note") =>
      let some i := observed.head?.bind (fun o =>
        (o.getObjVal? "response" >>= (·.getObjValAs? Nat "actionIndex")).toOption)
        | return .error (.provider "recovery comparison")
      pure (.invalid j i)
    | .error e => return .error e
  return compare j ran report

end Zcash.Runtime.NU8Recovery
