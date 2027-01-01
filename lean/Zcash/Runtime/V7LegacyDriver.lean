module

public import Zcash.Experimental.NU8.Authorization.LegacyExec
public import Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.NU8ScriptBackend
public import Zcash.Runtime.NU8Framing
meta import Zcash.Experimental.NU8.Authorization.LegacyExec
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.Historical.ScriptTrace

public section

namespace Zcash.Runtime.V7LegacyProbe
open Lean Zcash.Network.Historical Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport

def eventContext (id : String) (job : Nat) (input : Job) (ordinal : Nat) : Json :=
  Json.mkObj [("id", toJson id), ("job", dec job),
    ("occurrence", toJson input.occurrence), ("index", toJson input.context.inputIndex),
    ("event", toJson ordinal), ("message", .str (encodeHex input.message.val))]

def answer (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (input : Job) (ordinal : Nat) (pending : VM.Event) : IO VM.Event := do
  let context := eventContext id job input ordinal
  match pending with
  | .attempt _ => throw (IO.userError "local candidate is not a primitive request")
  | .hash .. => NU8ScriptBackend.call backend context pending
  | .verify trial .. => NU8ScriptBackend.call backend context (.verify trial input.message.val false)

def render (record : Record) (result : Except VM.Failure Unit) : Json :=
  let input := record.input
  let outcome := match result with
    | .ok _ => "ok"
    | .error e => (reprStr e).splitOn "." |>.getLast?.getD ""
  Json.mkObj [("occurrence", toJson input.occurrence), ("index", toJson input.context.inputIndex),
    ("unlock", .str (encodeHex input.unlock)), ("lock", .str (encodeHex input.lock)),
    ("lockTime", toJson input.context.lockTime), ("sequence", toJson input.context.sequence),
    ("message", .str (encodeHex input.message.val)), ("outcome", .str outcome),
    ("events", .arr (record.events.toArray.map ScriptBackend.eventJson))]

def maxBytes : Nat := 0

structure Attempt where
  records : List Record
  observations : Array Json
  reported : Option (Nat × Nat × VM.Failure)

/-- The driver can stop collection, but cannot classify the result. Resource
exhaustion while collecting is operational, before any transcript verdict. -/
def collect (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (out : Coins.Proposal) : IO (Option Attempt) := do
  let mut records := #[]
  let mut observations := #[]
  let mut bytes := 0
  let mut reported := none
  for input in jobs out do
    let (events, result) ← ScriptTrace.drive (answer backend id job input) (program input)
    let record : Record := ⟨input, events⟩
    let observation := render record result
    let some next := NU8Framing.retain maxBytes bytes observation | return none
    observations := NU8Framing.observe bytes next observations observation
    bytes := next
    records := records.push record
    if let .error reason := result then
      reported := some (input.occurrence, input.context.inputIndex, reason)
      break
  return some ⟨records.toList, observations, reported⟩

/-- A driver report never upgrades a transcript error into a Script result.
In either direction, disagreement with a completed replay is a driver fault. -/
def response (id : String) (parent : Coins.Parent) (attempt : Attempt)
    (checked : Except Authorization.Legacy.Error Coverage) : IO Json := do
  let common := [("id", toJson id), ("parent", TypedCoinReport.renderParent parent)]
  let refuse := fun e => Json.mkObj (("error", Json.str e) :: common)
  match checked with
  | .error (.source cause) => return refuse cause.diagnostic
  | .error .association => return refuse "association"
  | .error (.mismatch e) =>
    return Json.mkObj (common ++ [("error", .str "replay"),
      ("reason", .str ((reprStr e).splitOn "." |>.getLast?.getD ""))])
  | .error (.script j i reason) =>
    if attempt.reported != some (j, i, reason) then return refuse "driver"
    return Json.mkObj (common ++ [("error", .str "script"), ("attempts", .arr attempt.observations)])
  | .ok certificate =>
    if attempt.reported.isSome then return refuse "driver"
    let .ok proposal := TypedCoinReport.report id parent certificate.proposal
      | throw (IO.userError "legacy proposal rendering failed")
    return Json.mkObj (common ++ [("scope", .str "conditional-legacy"), ("proposal", proposal),
      ("coverage", .arr attempt.observations)])

end Zcash.Runtime.V7LegacyProbe
