module
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.LegacyIdentity.Sha256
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

/-- Each nonempty job starts its own one-shot, bounded native exchange. Its
response cannot be detached from the job at finalization. Run at repo root. -/
def collect (binary : String) (job : RecoveryJob) (trace : IO.Ref (List Json)) :
    IO (Except Acceptance.Failure Replies) := do
  unless job.ready do return .error (.operational "recovery source")
  if job.actions.isEmpty then return .ok ⟨job,[],[]⟩
  let q := request job
  let encoded := q.compress ++ "\n"
  if encoded.utf8ByteSize > 64 * 1024 * 1024 then return .error (.operational "limit")
  let result ← (IO.Process.output {cmd := "python3", args := #["-I", "-S",
    "tools/nu8_recovery_exchange.py", binary]} (some encoded)).toBaseIO
  let .ok run := result | return .error (.operational "capability")
  let parsed := Json.parse run.stdout
  -- Exit 11 is the supervisor's failed native spawn. For other outcomes,
  -- count the offered input and only stdout actually handed back to Lean.
  let sent := if run.exitCode == 11 then 0 else encoded.utf8ByteSize
  trace.modify (Json.mkObj [("request",q),("exit",toJson run.exitCode.toNat),
    ("response",parsed.toOption.getD (.str run.stdout)),("responseFrame",.str run.stdout),
    ("requestBytes",toJson sent),("responseBytes",toJson run.stdout.utf8ByteSize)] :: ·)
  if run.exitCode != 0 || !run.stderr.isEmpty then
    return .error (match run.exitCode.toNat with
      | 11 => .operational "capability" | 12 => .operational "timeout"
      | 14 => .operational "limit" | 16 => .provider "malformed recovery"
      | _ => .provider "recovery process")
  let .ok reply := parsed | return .error (.provider "malformed recovery")
  return decode job reply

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
