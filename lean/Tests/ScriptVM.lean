module

import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Validation.Historical.ScriptLocal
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

private def component (backend : ScriptBackend.Backend) (row : Json) (localSha : Bool) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let unlock ← get (row.getObjVal? "unlock" >>= decodeHex)
  let lock ← get (row.getObjVal? "lock" >>= decodeHex)
  let policy ← match (row.getObjValAs? String "policy").toOption with
    | none | some "modern" => pure VM.Policy.modern
    | some "sprout" => pure VM.Policy.sprout
    | some "zip" => pure VM.Policy.zip
    | some _ => throw (IO.userError "unknown VM policy")
  let ctx : VM.Context := ⟨← get (row.getObjValAs? Nat "inputIndex"), ← get (row.getObjValAs? Nat "outputCount"),
    ← get (row.getObjValAs? Nat "lockTime"), ← get (row.getObjValAs? Nat "sequence"), policy, false⟩
  let results ← IO.mkRef (← get (row.getObjVal? "results" >>= Json.getArr?)).toList
  let call := fun (n : Nat) (event : VM.Event) => do
    match event with
    | .verify trial .. =>
      let answer :: rest ← results.get | throw (IO.userError "missing scheduled result")
      results.set rest
      return VM.Event.verify trial (← get (answer.getObjVal? "digest" >>= decodeHex))
        (← get (answer.getObjValAs? Bool "result"))
    | _ =>
      let context := Json.mkObj [("id", name), ("ordinal", toJson n)]
      if localSha then backend.callSha context event else backend.call context event
  let plan := VM.execute ctx unlock lock
  let (events,result) ← ScriptTrace.drive call plan
  unless (← results.get).isEmpty do throw (IO.userError "surplus scheduled result")
  report name plan events result

private def epoch : String → Option Era
  | "sprout" => some .sprout | "overwinter" => some .overwinter | "sapling" => some .sapling
  | "blossom" => some .blossom | "heartwood" => some .heartwood | "canopy" => some .canopy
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

private def original (backend : ScriptBackend.Backend) (job : Nat) (row : Json) (localSha : Bool)
    (profile : ScriptLocal.Profile) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let refuse := Json.mkObj [("id", name), ("status", .str "source"), ("events", .arr #[])]
  let raw ← get (row.getObjVal? "sourceHex" >>= decodeHex)
  let start ← get (row.getObjValAs? Nat "start")
  let stop ← get (row.getObjValAs? Nat "limit")
  let ordinal ← get (row.getObjValAs? Nat "occurrence")
  let i ← get (row.getObjValAs? Nat "inputIndex")
  let .ok view := Zcash.Transaction.Supported.decodeExact ⟨raw,start,stop⟩ | return refuse
  let some era := epoch (← get (row.getObjValAs? String "upgrade")) | return refuse
  let tx := ScriptDigest.TxView.ofView era view
  unless ScriptExecution.admittedAt era tx do return refuse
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
  let signing ← IO.mkRef #[]
  let (events,result) ← ScriptTrace.drive
    (ScriptTrace.answer backend batches signing job ordinal tx previous i name · · profile.enabled localSha none profile) plan
  let hashes := (← signing.get).toList
  if profile.enabled && !(events.all profile.eventCheck && hashes.all profile.eventCheck) then
    throw (IO.userError "inconsistent local Script answers")
  let position ← IO.mkRef 0
  let checked ← ScriptDigest.checkM (fun _ => do
    let index ← position.get
    position.set (index+1)
    pure ((← batches.get)[index]?.getD [])) job ordinal tx previous i events hashes
  unless checked.isOk && (← position.get) == (← batches.get).size do
    throw (IO.userError "inconsistent Script signing exchanges")
  let response ← report name plan events result
  if localSha || profile.enabled || (row.getObjValAs? Bool "historical").toOption == some true then
    if profile.enabled || (row.getObjValAs? Bool "historical").toOption == some true then
      let pureCheck := ScriptDigest.check Zcash.Primitives.Blake2b256.hash tx previous i events hashes
      unless pureCheck.isOk do throw (IO.userError "pure signing disagreement")
    let replies := (← batches.get).map fun batch => Json.arr <| batch.toArray.map fun reply =>
      Json.mkObj [("request", Zcash.Runtime.SignatureDigest.requestJson reply.request),
        ("digest", .str (Zcash.Runtime.LegacyIdentity.encodeHex reply.digest))]
    return Json.mkObj [("execution", response), ("version", toJson (ScriptExecution.version tx)),
      ("branch", toJson tx.branch), ("batches", .arr replies),
      ("sha256d", .arr <| hashes.toArray.map ScriptBackend.eventJson)]
  if (row.getObjValAs? Bool "challenge").toOption == some true then
    return Json.mkObj [("original", response), ("replay", ← challenge plan events)]
  return response

open Zcash.Transaction.SignatureDigest in
/-- Raw contexts are intentionally not authorized spends. In particular
the no-input target and arbitrary UInt32 are not Script operations. -/
private def rawDemand (row : Json) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let raw ← get (row.getObjVal? "raw" >>= decodeHex)
  let .ok view := Zcash.Transaction.Supported.decodeExact ⟨raw, 0, raw.size⟩
    | throw (IO.userError s!"{name}: transaction decoding failed")
  let word ← get (row.getObjValAs? Nat "hashType")
  let branch ← get (row.getObjValAs? Nat "branch")
  unless word < 2^32 && branch < 2^32 do throw (IO.userError "raw context outside UInt32")
  let idx ← get (row.getObjValAs? (Option Nat) "target")
  let script ← get (row.getObjVal? "scriptCode" >>= decodeHex)
  let amount ← get (row.getObjValAs? Int "amount")
  let ctx : Context := ⟨branch.toUInt32, word.toUInt32, match idx with
    | none => .noTransparentInput
    | some i => .transparent i script amount⟩
  let failure := fun (e : String) => Json.mkObj [("id", name), ("error", .str e)]
  let success := fun (bytes : ByteArray) (digest : Option ByteArray) => Json.mkObj
    [("id", name), ("error", .null), ("preimage", .str (Zcash.Runtime.LegacyIdentity.encodeHex bytes)),
     ("digest", toJson (digest.map Zcash.Runtime.LegacyIdentity.encodeHex))]
  let zip : ScriptZip.View → IO Json := fun v => do
    let hash := Zcash.Primitives.Blake2b256.hash
    match ScriptZip.plan v ctx, ScriptZip.digest hash v ctx with
    | .ok plan, .ok d =>
      let some bytes := plan.finalMessage (plan.componentMessages.map fun m => hash m.2.1 m.2.2)
        | throw (IO.userError "raw assembly failed")
      return success bytes (some d.val)
    | .error _, .error _ =>
      if idx.any (· ≥ view.inputs.length) then return failure "invalid-index"
      throw (IO.userError "unexpected ZIP context failure")
    | _, _ => throw (IO.userError "raw schedule disagreement")
  match view with
  | .legacy v =>
    match Sprout.preimage v ctx with
    | .ok bytes => return success bytes none
    | .error .inputIndex => return failure "invalid-index"
    | .error .missingSingleOutput => return failure "missing-single"
    | .error .sentinelAnyoneCanPay => return failure "sentinel-acp-domain"
    | .error .missingAuthorization => throw (IO.userError "unexpected missing authorization")
  | .v3 v => zip (.v3 v)
  | .v4 v => zip (.v4 v)
  | _ => throw (IO.userError "expected a pre-V5 raw transaction")

public def main (args : List String) : IO Unit := do
  let path :: flags := args | throw (IO.userError "expected historical-canopy-reference")
  let localSha := flags == ["--concrete-sha"]
  let some profile := ScriptLocal.select (if localSha then [] else flags)
    | throw (IO.userError "expected --concrete-sha, --local-script-hashes, --local-ecdsa or --local-script")
  let backend ← ScriptBackend.Backend.create path
  try
    let stdin ← IO.getStdin
    let mut job := 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      job := job + 1
      let row ← get (Json.parse line)
      if profile.enabled && !(row.getObjVal? "sourceHex").isOk then
        throw (IO.userError "local Script profiles require an original transaction")
      let result ← if (row.getObjVal? "raw").isOk && !profile.enabled then rawDemand row
        else if (row.getObjVal? "sourceHex").isOk then original backend job row localSha profile else component backend row localSha
      IO.println result.compress
  finally
    backend.stop
