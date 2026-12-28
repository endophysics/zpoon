module

import Zcash.Runtime.NU8Recovery
import Zcash.Pools.Orchard.WireV5.Exec
meta import Zcash.Runtime.NU8Recovery
meta import Zcash.Pools.Orchard.WireV5.Exec

open Lean Zcash.Pools.Orchard Zcash.Runtime Zcash.Experimental.NU8.Economics

/-- Raw Action recovery is deliberately not admission. Feed one original
820-byte Action as a JSON hex string per line. -/
def recoverAction (json : Json) : Except String Json := do
  let raw ← LegacyIdentity.decodeHex json
  unless raw.size == 820 do throw "expected an exact 820-byte Action"
  let .ok (action, endCursor) := WireV5.Action.read ⟨raw, 0, raw.size⟩
    | throw "invalid Action framing"
  unless endCursor.position == raw.size do throw "incomplete Action framing"
  let input := action.materialize raw
  let rho := toJson (LegacyIdentity.encodeHex (Recovery.wire input.nullifier))
  match LocalRecovery.recover input with
  | .error stop => return .mkObj ([ ("ok", .bool false), ("rho", rho) ] ++ NU8Recovery.stopJson stop)
  | .ok (note,calls) =>
    let o := note.project 0
    return .mkObj [("ok",.bool true),("rho",rho),
      ("plaintext",toJson (LegacyIdentity.encodeHex note.plaintext)),
      ("recipient",toJson (LegacyIdentity.encodeHex o.recipient)),("value",toJson o.value),
      ("plaintextVersion",toJson o.plaintextVersion),("calls",toJson (calls.map NU8Recovery.callJson))]

public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match Json.parse line >>= recoverAction with
      | .ok j => j
      | .error e => Json.mkObj [("inputError",toJson e)]
    output.putStrLn result.compress
    output.flush
