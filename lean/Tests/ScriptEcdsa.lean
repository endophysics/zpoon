module

import Zcash.Validation.Historical.ScriptEcdsa
import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Validation.Historical.ScriptEcdsa
meta import Zcash.Runtime.Historical.ScriptTrace

open Lean Zcash.Pools.Transparent.Script Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def get : Except String α → IO α
  | .error e => throw (IO.userError e)
  | .ok x => pure x

private def bytes (j : Json) (key : String) : IO ByteArray :=
  get (j.getObjVal? key >>= decodeHex)

private def primitive (id : Json) (row : Json) : IO Json := do
  let key ← bytes row "key"
  let der ← bytes row "der"
  let digest ← bytes row "digest"
  let checked := match ScriptEcdsa.verifyChecked key der digest with
    | .error (.digest actual) => Json.mkObj [("digestWidth", toJson actual)]
    | .ok b => .bool b
  let point : Option Json := (ScriptEcdsa.decodeKey key).map fun q => match q with
    | .infinity => .str "infinity"
    | .affine x y => toJson (x.val, y.val)
  let scalars := ScriptEcdsa.decodeDer der
  return Json.mkObj [("id", id), ("checked", checked), ("point", toJson point),
    ("scalars", toJson scalars), ("raw", toJson (ScriptEcdsa.verify key der digest))]

private def status (r : Except VM.Failure Unit) : String :=
  match r with
  | .ok _ => "ok"
  | .error e => (reprStr e).splitOn "." |>.getLast!

private def replayStatus (plan : VM.Plan Unit) (events : List VM.Event) : String :=
  match VM.replay plan events with
  | .ok r => status r
  | .error e => (reprStr e).splitOn "." |>.getLast!

/-- The fixture supplies digests at reached suspensions, never expected answers.
The original transaction and digest checks are run by the separate source route. -/
private def specialized (id : Json) (row : Json) : IO Json := do
  let unlock ← bytes row "unlock"
  let lock ← bytes row "lock"
  let policy ← match ← get (row.getObjValAs? String "policy") with
    | "sprout" => pure VM.Policy.sprout
    | "zip" => pure VM.Policy.zip
    | "modern" => pure VM.Policy.modern
    | _ => throw (IO.userError "unexpected policy")
  let ctx : VM.Context := ⟨← get (row.getObjValAs? Nat "inputIndex"),
    ← get (row.getObjValAs? Nat "outputCount"), ← get (row.getObjValAs? Nat "lockTime"),
    ← get (row.getObjValAs? Nat "sequence"), policy, false⟩
  let replies ← IO.mkRef (← get (row.getObjVal? "inputs" >>= Json.getArr?)).toList
  let call := fun (_ : Nat) (event : VM.Event) => do
    let answer :: tail ← replies.get | throw (IO.userError "unexpected primitive demand")
    replies.set tail
    match event with
    | .hash site algo input _ => return VM.Event.hash site algo input (← bytes answer "output")
    | .verify trial .. =>
      let digest ← bytes answer "digest"
      let some result := ScriptEcdsa.localAnswer (.verify trial digest false)
        | throw (IO.userError "unexpected verification width")
      return result
    | .attempt _ => throw (IO.userError "unexpected attempt suspension")
  let plan := VM.execute ctx unlock lock
  let (events, result) ← ScriptTrace.drive call plan
  unless (← replies.get).isEmpty do throw (IO.userError "unreached scheduled primitive")
  unless replayStatus plan events == status result do throw (IO.userError "VM replay disagreement")
  let mut controls := Json.null
  if (row.getObjValAs? Bool "controls").toOption == some true then
    let [h, a, .verify t d false, b, .verify u e true, c, .verify v f true] := events
      | throw (IO.userError "expected false/true trials and a subsequent site")
    let rest := [b, .verify u e true, c, .verify v f true]
    let changeFirst := fun event => replayStatus plan (h :: a :: event :: rest)
    controls := Json.mkObj [
      ("postHoc", .str (changeFirst (.verify t d true))),
      ("width", .str (changeFirst (.verify t ByteArray.empty false))),
      ("foreign", .str (changeFirst (.verify u d false))),
      ("skipFalse", .str (replayStatus plan [h, a, .verify t d false, c, .verify v f true])),
      ("finalFalse", .str (replayStatus plan [h, a, .verify t d false, b, .verify u e true, c, .verify v f false])),
      ("missing", .str (replayStatus plan events.dropLast)),
      ("surplus", .str (replayStatus plan (events ++ [c])))]
  return Json.mkObj [("id", id), ("status", .str (status result)), ("controls", controls),
    ("events", .arr (events.toArray.map ScriptBackend.eventJson))]

public def main (_ : List String) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let row ← get (Json.parse line)
    let id ← get (row.getObjVal? "id")
    let kind ← get (row.getObjValAs? String "kind")
    let report ← if kind == "primitive" then primitive id row else specialized id row
    IO.println report.compress
