module

public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Experimental.NU8.Authorization.LegacyExec
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.Historical.ScriptTrace

public section

namespace Zcash.Runtime.V7LegacyProbe
open Lean Zcash.Network.Historical Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport

private def answer (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (input : Job) (ordinal : Nat) (pending : VM.Event) : IO VM.Event := do
  let context := Json.mkObj [("id", toJson id), ("job", dec job),
    ("occurrence", toJson input.occurrence), ("index", toJson input.context.inputIndex),
    ("event", toJson ordinal), ("message", .str (encodeHex input.message.val))]
  match pending with
  | .attempt _ => throw (IO.userError "local candidate is not a primitive request")
  | .hash .. => backend.call context pending
  | .verify trial .. => backend.call context (.verify trial input.message.val false)

private def render (record : Record) (result : Except VM.Failure Unit) : Json :=
  let input := record.input
  let outcome := match result with
    | .ok _ => "ok"
    | .error e => (reprStr e).splitOn "." |>.getLast?.getD ""
  Json.mkObj [("occurrence", toJson input.occurrence), ("index", toJson input.context.inputIndex),
    ("unlock", .str (encodeHex input.unlock)), ("lock", .str (encodeHex input.lock)),
    ("lockTime", toJson input.context.lockTime), ("sequence", toJson input.context.sequence),
    ("message", .str (encodeHex input.message.val)), ("outcome", .str outcome),
    ("events", .arr (record.events.toArray.map ScriptBackend.eventJson))]

private def maxBytes := 16 * 1024 * 1024

/-- `drive` feeds each actual answer back into its suspension. Only a complete
replay can publish a proposal. A rejected prefix is diagnostic data only. -/
def evaluate (backend : ScriptBackend.Backend) (base : Consensus) (request : Json) : IO Json := do
  let .ok (id, p, q) := TypedCoinInput.decodeRequest base request
    | return Json.mkObj [("error", .str "transport")]
  let common := [("id", toJson id), ("parent", TypedCoinReport.renderParent q.parent)]
  let refuse := fun e => Json.mkObj (("error", Json.str e) :: common)
  if TypedCoinInput.overLimit q then return refuse "limit"
  let out ← match (Authorization.submit p q).2 with
    | .error e => return refuse e
    | .ok out => pure out
  let mut records := #[]
  let mut observations := #[]
  let mut bytes := 0
  let mut failed := false
  for input in jobs out do
    let (events, result) ← ScriptTrace.drive (answer backend id q.parameters.job input) (program input)
    let record : Record := ⟨input, events⟩
    let observation := render record result
    bytes := bytes + observation.compress.utf8ByteSize
    if bytes > maxBytes then return refuse "limit"
    observations := observations.push observation
    records := records.push record
    failed := !result.isOk
    if failed then break
  let t : Transcript := ⟨binding p q, records.toList⟩
  match finish p q out t with
  | .error e =>
    if failed then return Json.mkObj (common ++ [("error", .str "script"), ("attempts", .arr observations)])
    throw (IO.userError s!"legacy replay mismatch: {e}")
  | .ok certificate =>
    let .ok proposal := TypedCoinReport.report id q.parent certificate.proposal
      | throw (IO.userError "legacy proposal rendering failed")
    return Json.mkObj (common ++ [("scope", .str "conditional-legacy"), ("proposal", proposal),
      ("coverage", .arr observations)])

def run (native : String) : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  let backend ← ScriptBackend.Backend.create native
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxBytes
  let stdout ← IO.getStdout
  try
    repeat
      match ← reader.readFrame with
      | .error e => throw (IO.userError e)
      | .ok none => break
      | .ok (some line) =>
        let .ok request := Json.parse line | throw (IO.userError "malformed legacy request")
        let result := (← evaluate backend base request).compress
        if result.utf8ByteSize > maxBytes then throw (IO.userError "legacy response limit")
        stdout.putStrLn result
        stdout.flush
  finally backend.stop

end Zcash.Runtime.V7LegacyProbe

def main (args : List String) : IO Unit := do
  let [native] := args | throw (IO.userError "expected historical-canopy-reference path")
  Zcash.Runtime.V7LegacyProbe.run native
