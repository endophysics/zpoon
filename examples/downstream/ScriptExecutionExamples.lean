module

import ScriptExecution
import Zcash.Runtime.Historical.ScriptBackend
import Zcash.Transaction.V5.Exec
import Zcash.Transaction.V6.Exec
import Zcash.Primitives.Blake2b256.Exec
meta import ScriptExecution
meta import Zcash.Runtime.Historical.ScriptBackend
meta import Zcash.Transaction.V5.Exec
meta import Zcash.Transaction.V6.Exec
meta import Zcash.Primitives.Blake2b256.Exec

open Lean Zcash.Validation.Historical Zcash.Pools.Transparent.Script
open Zcash.Runtime.LegacyIdentity (decodeHex)
open Zcash.Runtime.Historical.ScriptBackend (eventJson)
open Zcash.Validation.Historical.ScriptExecution

namespace Downstream.ScriptExecution.Examples

private def field (j : Json) (name : String) : IO Json := IO.ofExcept (j.getObjVal? name)
private def text (j : Json) (name : String) : IO String := do IO.ofExcept ((← field j name).getStr?)
private def number (j : Json) (name : String) : IO Nat := do IO.ofExcept ((← field j name).getNat?)
private def bytes (j : Json) (name : String) : IO ByteArray := do IO.ofExcept (decodeHex (← field j name))
private def array (j : Json) (name : String) : IO (Array Json) := do IO.ofExcept ((← field j name).getArr?)
private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def site (j : Json) : IO VM.Site := do
  let phase ← text j "phase"
  require (phase == "lock") "unexpected phase"
  return ⟨.lock, ← bytes j "program", ← number j "pc", ← number j "opcode", ← number j "ordinal"⟩

private def candidate (j : Json) : IO VM.Candidate := do
  return ⟨← site j, ← number j "signatureIndex", ← number j "keyIndex", ← bytes j "operand", ← bytes j "key"⟩

private def events (rows : Array Json) : IO (List VM.Event) := do
  require (rows.size == 3) "expected nonempty P2PKH execution"
  let h := rows[0]!
  let a := rows[1]!
  let v := rows[2]!
  require ((← text h "kind") == "hash" && (← text h "algorithm") == "hash160") "hash event"
  require ((← text a "kind") == "attempt" && (← text v "kind") == "verify") "verification event"
  let c ← candidate a
  let t : VM.Trial := ⟨← candidate v, ← bytes v "der", UInt8.ofNat (← number v "tag")⟩
  let result ← IO.ofExcept ((← field v "result").getBool?)
  let es := [VM.Event.hash (← site h) .hash160 (← bytes h "input") (← bytes h "output"),
    .attempt c, .verify t (← bytes v "digest") result]
  require ((es.map eventJson).toArray == rows) "event fields are not canonical"
  require (t.tag == 1 && result) "expected successful SIGHASH_ALL"
  return es

private def checked (tx : ActionAuthorization.TxView) (coin : Output) (es : List VM.Event) : IO Unit := do
  let some wire := tx.supported.inputs[0]? | throw (IO.userError "missing original input")
  let plan := program tx 0 wire coin
  match VM.replay plan es with
  | .ok (.ok ()) => pure ()
  | _ => throw (IO.userError "original VM replay")
  match Zcash.Validation.Historical.ScriptDigest.check Zcash.Primitives.Blake2b256.hash tx [coin] 0 es with
  | .ok () => pure ()
  | _ => throw (IO.userError "original digest")
  let [h, a, .verify trial digest result] := es | throw (IO.userError "missing verification")
  let .hash _ .hash160 _ keyHash := h | throw (IO.userError "expected key hash")
  require (selectTrial (fun _ => keyHash) plan == some trial) "source does not select the observed trial"
  let change := fun (b : ByteArray) => b.set! 0 (b[0]! ^^^ 1)
  let wrongRequest := [h, a, VM.Event.verify {trial with candidate := {trial.candidate with operand := change trial.candidate.operand}} digest result]
  let wrongKey := [h, a, VM.Event.verify {trial with candidate := {trial.candidate with key := change trial.candidate.key}} digest result]
  let wrongDigest := [h, a, VM.Event.verify trial (change digest) result]
  match VM.replay plan wrongRequest with
  | .error .foreign => pure ()
  | _ => throw (IO.userError "request substitution accepted")
  match VM.replay plan wrongKey with
  | .error .foreign => pure ()
  | _ => throw (IO.userError "key substitution accepted")
  match Zcash.Validation.Historical.ScriptDigest.check Zcash.Primitives.Blake2b256.hash tx [coin] 0 wrongDigest with
  | .error .discrepancy => pure ()
  | _ => throw (IO.userError "digest substitution accepted")

private def consume (history : Array Json) (path : String) (height version : Nat) : IO Unit := do
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let instrumented ← field doc "instrumented"
  let observations ← array instrumented "observations"
  require (observations.size == 1) "observation count"
  let observation := observations[0]!
  let request ← field observation "request"
  let response ← field observation "response"
  let id := s!"original-{height}"
  let selectedRows ← history.filterM fun row => do
    let r ← field row "request" <|> pure Json.null
    return (← text r "id" <|> pure "") == id
  require (selectedRows.size == 1) "missing or duplicate accepted history row"
  let row := selectedRows[0]!
  require ((← text row "status") == "ok") "history not accepted"
  let installed ← field row "installed"
  require ((← number installed "height") == height) "wrong installed height"
  let rowRequest ← field row "request"
  let raw ← bytes request "sourceHex"
  require (raw == (← bytes rowRequest "sourceHex")) "foreign original block"
  let source ← field response "source"
  let start ← number source "start"
  let stop ← number source "stop"
  require (stop ≤ raw.size && start < stop) "invalid original transaction interval"
  require (raw.extract start stop == (← bytes source "wireHex")) "original transaction bytes"
  require ((← number source "occurrence") == 1 && (← number request "inputIndex") == 0) "wrong occurrence"
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨raw, start, stop⟩
  let tx ← if version == 5 then
      match Zcash.Transaction.V5.decodeExact cursor with
      | .ok v => pure (ActionAuthorization.TxView.v5 v)
      | .error _ => throw (IO.userError "V5 original decode")
    else
      match Zcash.Transaction.V6.decodeExact cursor with
      | .ok v => pure (ActionAuthorization.TxView.v6 v)
      | .error _ => throw (IO.userError "V6 original decode")
  let traces ← array row "scriptTrace"
  let selected ← traces.filterM fun t => do
    let job ← field t "job"
    return (← number job "txIndex") == 1
  require (selected.size == 1) "missing selected checked trace"
  let trace := selected[0]!
  require ((← number trace "version") == version) "wrong transaction version"
  let job ← field trace "job"
  let prev ← array job "previousOutputs"
  require (prev.size == 1) "wrong resolved output count"
  let previous := prev[0]!
  let coin : Output := ⟨Int.ofNat (← number previous "value"), ← bytes previous "scriptPubKey"⟩
  require ((← field request "previousOutputs") == .arr prev) "resolved output mismatch"
  let inputs ← array trace "inputs"
  require (inputs.size == 1 && (← number inputs[0]! "inputIndex") == 0) "wrong checked input"
  let rows ← array inputs[0]! "events"
  require ((← array observation "events") == rows) "independent observation differs from accepted trace"
  let es ← events rows
  checked tx coin es
  IO.println (Json.mkObj [("height", toJson height), ("txIndex", toJson (1 : Nat)),
    ("inputIndex", toJson (0 : Nat)), ("version", toJson version), ("eventIndex", toJson (2 : Nat)),
    ("event", rows[2]!), ("refused", toJson (["request", "key", "digest"] : List String))]).compress

end Downstream.ScriptExecution.Examples

public def main (args : List String) : IO UInt32 := do
  let [historyPath, v5, v6] := args | throw (IO.userError "expected history JSONL and V5/V6 observation files")
  let handle ← IO.FS.Handle.mk historyPath .read
  let mut history := #[]
  let mut done := false
  while !done do
    let line ← handle.getLine
    if line.isEmpty then done := true
    else unless line.trimAscii.isEmpty do
      let row ← IO.ofExcept (Json.parse line)
      if let .ok request := row.getObjVal? "request" then
        if let .ok (.str id) := request.getObjVal? "id" then
          if id == "original-300" || id == "original-425" then
            history := history.push row
  Downstream.ScriptExecution.Examples.consume history v5 300 5
  Downstream.ScriptExecution.Examples.consume history v6 425 6
  return 0
