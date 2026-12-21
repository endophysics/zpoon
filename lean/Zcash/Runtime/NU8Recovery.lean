module
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Experimental.NU8.Economics.Recovery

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
  trace.modify (Json.mkObj [("request",q),("exit",toJson run.exitCode.toNat),
    ("response",parsed.toOption.getD (.str run.stdout))] :: ·)
  if run.exitCode != 0 || !run.stderr.isEmpty then
    return .error (match run.exitCode.toNat with
      | 11 => .operational "capability" | 12 => .operational "timeout"
      | 14 => .operational "limit" | 16 => .provider "malformed recovery"
      | _ => .provider "recovery process")
  let .ok reply := parsed | return .error (.provider "malformed recovery")
  return decode job reply

end Zcash.Runtime.NU8Recovery
