module

import Zcash.Runtime.V7LegacyDriver
meta import Zcash.Runtime.V7LegacyDriver

open Lean Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.V7LegacyProbe
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Network.Historical Zcash.Pools.Transparent.Script

/-- Use genuine driver observations, changing only the specified transcript
field or driver report. Re-enter through the public checker on each attempt. -/
private def controls (backend : ScriptBackend.Backend) (base : Consensus) (row : Json) : IO Json := do
  let .ok (id, p, q) := TypedCoinInput.decodeRequest base row | throw (IO.userError "source")
  let .ok out := (Authorization.submit p q).2 | throw (IO.userError "resolution")
  let some a ← collect backend id q.parameters.job out | throw (IO.userError "resource")
  let scope := binding p q
  let checkAt := fun (t : Transcript) (reported : Option (Nat × Nat × VM.Failure)) =>
    let (parent, checked) := check p q t
    response id parent {a with reported} checked
  let test := fun records => checkAt ⟨scope, records⟩ a.reported
  let original ← test a.records
  let first :: rest := a.records | throw (IO.userError "missing witness")
  let events := fun es => test ({first with events := es} :: rest)
  let mut results := []
  if id == "legacy-wrong-signature" then
    let [candidate, .verify trial digest b] := first.events | throw (IO.userError "missing trial")
    let foreign := ByteArray.mk (Array.replicate 32 0)
    results := [
      ("missing", ← events [candidate]),
      ("foreign", ← events [candidate, .verify trial foreign b]),
      ("reordered", ← events [.verify trial digest b, candidate]),
      ("surplus", ← events (first.events ++ [candidate])),
      ("extra-record", ← test [first, first]),
      ("wrong-scope", ← checkAt ⟨{scope with job := scope.job+1}, a.records⟩ a.reported),
      ("wrong-reason", ← checkAt ⟨scope, a.records⟩ (some (1, 0, .underflow))),
      ("wrong-position", ← checkAt ⟨scope, a.records⟩ (some (1, 1, .falseTop))),
      ("driver-success", ← checkAt ⟨scope, a.records⟩ none)]
  else if id == "legacy-checksig" then
    results := [("driver-failure", ← checkAt ⟨scope, a.records⟩ (some (1, 0, .falseTop)))]
  else if id == "legacy-hash-op" then
    let [.hash site alg input _] := first.events | throw (IO.userError "missing hash")
    results := [("width", ← events [.hash site alg input .empty])]
  else if id == "legacy-prefix-middle" then
    results := [("earlier-mismatch", ← events []), ("early-success", ← test [first]),
      ("wrong-order", ← test a.records.reverse)]
  else if id == "legacy-equal-zero" then
    results := [("omitted", ← test [first]), ("reordered", ← test a.records.reverse),
      ("duplicate", ← test [first, first])]
  else throw (IO.userError "unknown control source")
  return Json.mkObj [("original", original), ("controls", .mkObj results)]

public def main (args : List String) : IO Unit := do
  let [native] := args | throw (IO.userError "expected native provider")
  let raw ← FeesProfile.load
  let .ok base := Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus
    | throw (IO.userError "invalid profile")
  let backend ← ScriptBackend.Backend.create native
  let reader ← Frames.Reader.ofStream (← IO.getStdin) V7LegacyProbe.maxBytes
  try
    repeat
      match ← reader.readFrame with
      | .error e => throw (IO.userError e)
      | .ok none => break
      | .ok (some line) =>
        let .ok row := Json.parse line | throw (IO.userError "malformed input")
        IO.println (← controls backend base row).compress
  finally backend.stop
