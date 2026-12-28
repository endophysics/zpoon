module

import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Validation.Historical.ScriptHashes
meta import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Validation.Historical.ScriptHashes

open Lean Zcash.Pools.Transparent.Script Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def get : Except String α → IO α
  | .error e => throw (IO.userError e)
  | .ok x => pure x

private def alg : String → Except String VM.Algorithm
  | "ripemd160" => .ok .ripemd160
  | "sha1" => .ok .sha1
  | "sha256" => .ok .sha256
  | "hash160" => .ok .hash160
  | "hash256" => .ok .hash256
  | s => .error s!"unknown algorithm: {s}"

private def primitive (row : Json) : IO Json := do
  let name ← get (row.getObjVal? "id")
  let pattern ← get (row.getObjVal? "pattern" >>= decodeHex)
  let repeatCount ← get (row.getObjValAs? Nat "repeat")
  let input : ByteArray := if repeatCount == 1 then pattern else
    ⟨Array.ofFn fun i : Fin (pattern.size * repeatCount) => pattern[i.val % pattern.size]!⟩
  let algorithms ← get (row.getObjValAs? (List String) "algorithms")
  let checks ← algorithms.mapM fun key => do
    let a ← get (alg key)
    return (key, Json.str (encodeHex (ScriptHashes.hash a input).val))
  return Json.mkObj [("id", name), ("size", toJson input.size), ("outputs", Json.mkObj checks)]

private def resultLabel : Except VM.Failure Unit → String
  | .ok _ => "ok"
  | .error e => (reprStr e).splitOn "." |>.getLast!

private def replayLabel (plan : VM.Plan Unit) (events : List VM.Event) : String :=
  match VM.replay plan events with
  | .ok r => resultLabel r
  | .error e => (reprStr e).splitOn "." |>.getLast!

private def meaningCheck (events : List VM.Event) : Bool :=
  events.all fun
    | .hash _ a input output => output == (ScriptHashes.hash a input).val
    | _ => false

private def observation (plan : VM.Plan Unit) (events : List VM.Event) : Json :=
  Json.mkObj [("replay", toJson (replayLabel plan events)), ("meaning", toJson (meaningCheck events)),
    ("events", toJson (events.toArray.map ScriptBackend.eventJson))]

private def mutations (plan : VM.Plan Unit) (events : List VM.Event) : IO Json := do
  let [h@(.hash s a x y), k@(.hash t b z q)] := events
    | throw (IO.userError "expected exactly two hash observations for association controls")
  unless x == z && a == b && s != t do throw (IO.userError "not distinguishable sites")
  let flip := fun (bytes : ByteArray) => bytes.set! 0 (bytes[0]! ^^^ 1)
  return Json.mkObj ([("swapped", [k, h]), ("missing", [h]), ("extra", [h, k, k]),
    ("width", [.hash s a x .empty, k]), ("foreign-input", [.hash s a (x.push 0) y, k]),
    ("foreign-opcode", [.hash { s with opcode := s.opcode + 1 } a x y, k]),
    ("matching-echo-wrong-digest", [.hash s a x (flip y), k]),
    ("wrong-final-digest", [h, .hash t b z (flip q)])].map
      fun (name, mutated) => (name, observation plan mutated))

private def script (row : Json) : IO Json := do
  let name ← get (row.getObjValAs? String "id")
  let unlock ← get (row.getObjVal? "unlock" >>= decodeHex)
  let lock ← get (row.getObjVal? "lock" >>= decodeHex)
  let ctx : VM.Context := ⟨0, 1, 0, 0, .modern, false⟩
  let plan := VM.execute ctx unlock lock
  let (events, result) ← ScriptTrace.drive (fun _ => fun
    | .hash site a input _ => pure (.hash site a input (ScriptHashes.hash a input).val)
    | _ => throw (IO.userError "unexpected non-hash call in standalone hash component")) plan
  unless replayLabel plan events == resultLabel result && meaningCheck events do
    throw (IO.userError "drive did not produce the checked hash continuation")
  let controls ← if name == "duplicate-operand-sites" then mutations plan events else pure (Json.mkObj [])
  return Json.mkObj [("id", toJson name), ("status", toJson (resultLabel result)),
    ("observed", observation plan events), ("controls", controls)]

public def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "ScriptHashComponent requires a case JSON path")
  let data ← get (Json.parse (← IO.FS.readFile path))
  let primitives ← (← get (data.getObjValAs? (Array Json) "primitives")).mapM primitive
  let scripts ← (← get (data.getObjValAs? (Array Json) "scripts")).mapM script
  IO.println (Json.mkObj [("primitives", toJson primitives), ("scripts", toJson scripts)]).compress
  return 0
