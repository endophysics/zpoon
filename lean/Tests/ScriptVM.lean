module

import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Transaction.Supported.Exec
meta import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Transaction.Supported.Exec

open Lean Zcash.Pools.Transparent.Script Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Upgrades.Historical
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def get : Except String α → IO α
  | .error e => throw (IO.userError e)
  | .ok x => pure x

private def report (name : Json) (plan : VM.Plan Unit) (events : List VM.Event)
    (result : Except VM.Failure Unit) : IO Json := do
  let .ok replayed := VM.replay plan events | throw (IO.userError "malformed execution transcript")
  match replayed, result with
  | .ok _, .ok _ => pure ()
  | .error a, .error b => unless a == b do throw (IO.userError "failure changed")
  | _, _ => throw (IO.userError "replay differs")
  let status := match result with
    | .ok _ => "ok"
    | .error cause => (reprStr cause).splitOn "." |>.getLast!
  return Json.mkObj [("id", name), ("status", .str status), ("events", .arr (events.toArray.map ScriptBackend.eventJson))]

private def component (backend : ScriptBackend.Backend) (row : Json) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let unlock ← get (row.getObjVal? "unlock" >>= decodeHex)
  let lock ← get (row.getObjVal? "lock" >>= decodeHex)
  let ctx : VM.Context := ⟨← get (row.getObjValAs? Nat "inputIndex"), ← get (row.getObjValAs? Nat "outputCount"),
    ← get (row.getObjValAs? Nat "lockTime"), ← get (row.getObjValAs? Nat "sequence"), false⟩
  let results ← IO.mkRef (← get (row.getObjVal? "results" >>= Json.getArr?)).toList
  let call := fun (n : Nat) (event : VM.Event) => do
    match event with
    | .verify trial .. =>
      let answer :: rest ← results.get | throw (IO.userError "missing scheduled result")
      results.set rest
      return VM.Event.verify trial (← get (answer.getObjVal? "digest" >>= decodeHex))
        (← get (answer.getObjValAs? Bool "result"))
    | _ => backend.call (Json.mkObj [("id", name), ("ordinal", toJson n)]) event
  let plan := VM.execute ctx unlock lock
  let (events,result) ← ScriptTrace.drive call plan
  unless (← results.get).isEmpty do throw (IO.userError "surplus scheduled result")
  report name plan events result

private def epoch : String → Option Era
  | "nu5" => some .nu5 | "nu6" => some .nu6 | "nu6_1" => some .nu6_1
  | "nu6_2" => some .nu6_2 | "nu6_3" => some .nu6_3 | "nu7" => some .nu7
  | _ => none

/-- Distinguish stale continuation/reordering from the interpreted truth
of an otherwise correctly associated primitive answer. -/
private def challenge (plan : VM.Plan Unit) (events : List VM.Event) : IO Json := do
  let [h,a,.verify t d false,b,.verify u e true,c,.verify v f true] := events
    | throw (IO.userError "expected failed/successful multisig and a following signature")
  let check := fun name xs =>
    let status := match VM.replay plan xs with
      | .error m => (reprStr m).splitOn "." |>.getLast!
      | .ok (.error _) => "semantic"
      | .ok (.ok _) => "ok"
    (name, Json.str status)
  return Json.mkObj [
    check "missing" (events.dropLast),
    check "surplus" (events ++ [c]),
    check "reorder" [h,b,.verify u e true,a,.verify t d false,c,.verify v f true],
    check "foreign" [h,a,.verify u d false,b,.verify u e true,c,.verify v f true],
    check "width" [h,a,.verify t .empty false,b,.verify u e true,c,.verify v f true],
    check "stale" [h,a,.verify t d true,b,.verify u e true,c,.verify v f true],
    check "ignored" [h,a,.verify t d false,c,.verify v f true],
    check "false" [h,a,.verify t d false,b,.verify u e true,c,.verify v f false]]

private def original (backend : ScriptBackend.Backend) (job : Nat) (row : Json) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let refuse := Json.mkObj [("id", name), ("status", .str "source"), ("events", .arr #[])]
  let raw ← get (row.getObjVal? "sourceHex" >>= decodeHex)
  let start ← get (row.getObjValAs? Nat "start")
  let stop ← get (row.getObjValAs? Nat "limit")
  let ordinal ← get (row.getObjValAs? Nat "occurrence")
  let i ← get (row.getObjValAs? Nat "inputIndex")
  let .ok view := Zcash.Transaction.Supported.decodeExact ⟨raw,start,stop⟩ | return refuse
  let some tx := ScriptExecution.modern view | return refuse
  let some era := epoch (← get (row.getObjValAs? String "upgrade")) | return refuse
  unless tx.branch == branchId era do return refuse
  let previous ← get do
    let rows ← row.getObjVal? "previousOutputs" >>= Json.getArr?
    rows.toList.mapM fun out => do
      let value ← out.getObjValAs? Int "value"
      let scriptPubKey ← out.getObjVal? "scriptPubKey" >>= decodeHex
      pure ({ value, scriptPubKey } : Output)
  unless previous.length == view.inputs.length do return refuse
  let some wire := view.inputs[i]? | return refuse
  let some coin := previous[i]? | return refuse
  let plan := ScriptExecution.program tx i wire coin
  let batches ← IO.mkRef #[]
  let (events,result) ← ScriptTrace.drive (ScriptTrace.answer backend batches job ordinal tx previous i name) plan
  let position ← IO.mkRef 0
  let checked ← ScriptDigest.checkM (fun _ => do
    let index ← position.get
    position.set (index+1)
    pure ((← batches.get)[index]?.getD [])) job ordinal tx previous i events
  unless checked.isOk && (← position.get) == (← batches.get).size do
    throw (IO.userError "inconsistent Script signing exchanges")
  let response ← report name plan events result
  if (row.getObjValAs? Bool "challenge").toOption == some true then
    return Json.mkObj [("original", response), ("replay", ← challenge plan events)]
  return response

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected historical-canopy-reference")
  let backend ← ScriptBackend.Backend.create path
  try
    let stdin ← IO.getStdin
    let mut job := 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      job := job + 1
      let row ← get (Json.parse line)
      let result ← if (row.getObjVal? "sourceHex").isOk then original backend job row else component backend row
      IO.println result.compress
  finally
    backend.stop
