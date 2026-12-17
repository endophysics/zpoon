module

import Std.Data.HashMap
import Zcash.Runtime.Historical.History
import Zcash.Runtime.Historical.NoteTree
import Zcash.Runtime.Historical.SaplingTree
import Zcash.Runtime.Historical.SaplingTreePureReplay
import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Validation.Historical.MixedBlockValidationExec
import Zcash.Primitives.Blake2b256.Exec
meta import Zcash.Runtime.Historical.History
meta import Zcash.Runtime.Historical.NoteTree
meta import Zcash.Runtime.Historical.SaplingTree
meta import Zcash.Runtime.Historical.SaplingTreePureReplay
meta import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Primitives.Blake2b256.Exec

/- Run unchanged under the baseline and each single-caller overlay. The parent
   comes from compatibility replay, not an assertion of source-bound history.
   The candidate uses exact bytes. Only one local verification bit changes. -/
open Lean Zcash.Runtime Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Primitives.Historical Zcash.Pools.Orchard.NoteTree

private abbrev blakeHash := Zcash.Primitives.Blake2b256.hash

private def readParent (backend : History.Backend) (path : String) : IO State :=
  IO.FS.withFile path .read fun handle => do
    let mut worker : Worker := .cold
    for _ in [:1024] do
      let line ← handle.getLine
      let (next, .single frame) ← Protocol.processLineWith (History.finalize backend) worker line
        | throw (IO.userError "not a prefix transition")
      let outcome := (frame.getObjValAs? String "outcome").toOption
      match worker, next, outcome with
      | .cold, .ready _ none, some "initialized"
      | .ready _ none, .ready _ (some _), some "prepared" => worker := next
      | .ready _ (some _), .ready state none, some "accepted" =>
        if state.height == 425 then return state
        worker := next
      | _, _, _ => throw (IO.userError "prefix transition refused")
    throw (IO.userError "missing parent")

private def stateRow (state : State) : Json := Json.mkObj [
  ("height", toJson state.height), ("tip", .str state.tip.displayHex),
  ("historyRoot", toJson (state.history.map (·.root.displayHex)))]

private def checkRow : Except ScriptExecution.Error Unit → IO Json
  | .ok () => pure (.str "ok")
  | .error (.script tx input .falseTop) => pure <| Json.mkObj [
      ("transaction", toJson tx), ("input", toJson input), ("failure", .str "falseTop")]
  | .error e => throw (IO.userError s!"unexpected Script error: {reprStr e}")

private def finishRow (before : State) (checked : List Receipt)
    (result : Except MixedBlockValidation.Error MixedBlockValidation.Accepted) : IO Json := do
  let outcome ← match result with
    | .ok accepted => do
      unless accepted.receipts == checked do throw (IO.userError "different receipt vector")
      pure (Json.str "accepted")
    | .error (.scriptExecution error) => checkRow (.error error)
    | .error _ => throw (IO.userError "non-Script finisher failure")
  return Json.mkObj [("outcome", outcome), ("published", stateRow (MixedBlockValidation.publishState before result))]

private def get (value : Except String α) : IO α :=
  match value with
  | .ok x => pure x
  | .error reason => throw (IO.userError reason)

private def observe (history : History.Backend) (notes sapling : NoteTree.Backend)
    (sha native prefixPath framePath : String) : IO Json := do
  let before ← readParent history prefixPath
  let frame ← get (Json.parse (← IO.FS.readFile framePath))
  let request ← get (frame.getObjVal? "request")
  let raw ← get (request.getObjVal? "sourceHex" >>= LegacyIdentity.decodeHex)
  let job ← get (request.getObjValAs? Nat "job")
  let received ← get (frame.getObjValAs? Nat "receivedAt")
  let finalize ← get (frame.getObjVal? "finalize")
  let .ok receipts := Protocol.decodeFinalizeFrame finalize.compress | throw (IO.userError "bad receipts")
  let trace ← IO.mkRef []
  let shaCall := fun batch => do
    let .ok replies ← (LegacyIdentity.exchange sha trace batch).run | throw (IO.userError "SHA transport")
    pure replies
  let blakeCall := fun batch => do
    let .ok replies ← (SignatureDigest.exchange history.path trace batch).run | throw (IO.userError "BLAKE transport")
    pure replies
  let .ok scope ← MixedBlockValidation.prepareExactM shaCall blakeCall job before ⟨raw, 0, raw.size⟩ received
    | throw (IO.userError "candidate did not prepare")
  let projection := scope.commitments.projection
  unless receipts.all (·.ok) && receipts.map (·.job) == scope.prepared.jobs do
    throw (IO.userError "native receipts do not cover the prepared jobs")
  let run ← ScriptTrace.capture native job projection scope.prepared receipts
  let altered ← ScriptTrace.challenge "wrong-result" run.receipts
  let mut rows := #[]
  -- The healthy staged execution supplies the finite interpretation for both
  -- pure calls. Never substitute empty trees on the refusing path.
  let table ← IO.mkRef (∅ : Std.HashMap (List Bool) (Option Node))
  for checked in [run.receipts, altered] do
    let .ok _ := MixedBlockValidation.planNotes scope checked | throw (IO.userError "completion or sigops")
    let direct ← checkRow (ScriptExecution.check blakeHash projection scope.prepared checked)
    run.position.set 0
    let staged ← checkRow (← ScriptExecution.checkM (run.exchange blakeCall) job projection scope.prepared checked)
    unless ← run.exhausted do throw (IO.userError "standalone check left unused signing batches")
    run.position.set 0
    let rounds ← IO.mkRef #[]
    let noteRounds ← IO.mkRef #[]
    let .ok noteJob ← notes.allocateJob | throw (IO.userError "note job")
    let noteCall := fun (request : NoteTreeStaged.Request) => do
      let reply ← notes.exchange (some noteRounds) request
      if let .ok [answer] := reply then
        let call := request.call
        let key := sourceMessage (layer call.level) call.left call.right
        if let some previous := (← table.get)[key]? then
          unless previous == answer.result do throw (IO.userError "inconsistent compression")
        else table.modify (·.insert key answer.result)
      return reply
    let .ok saplingJob ← sapling.allocateJob | throw (IO.userError "Sapling job")
    unless saplingJob == noteJob do throw (IO.userError "inconsistent tree job")
    let recorder ← SaplingTreePureReplay.create
    let saplingCall := fun request => do
      let response ← SaplingTree.exchange sapling none request
      if let .ok replies := response then SaplingTreePureReplay.recordSapling recorder request replies
      return response
    let result ← MixedBlockValidation.finishM (run.exchange blakeCall) (history.exchange rounds) noteCall
      saplingCall job noteJob scope checked
    let pedersen ← get (← SaplingTreePureReplay.interpretation recorder)
    let answers ← table.get
    let sinsemilla : Sinsemilla := fun d message => if d == domain then answers[message]?.join else none
    let pureResult := MixedBlockValidation.finish blakeHash sinsemilla pedersen scope checked
    rows := rows.push <| Json.mkObj [("checked", ScriptTrace.traceJson checked),
      ("check", direct), ("checkM", staged), ("finish", ← finishRow before checked pureResult),
      ("finishM", ← finishRow before checked result), ("consumed", toJson (← run.position.get)),
      ("historyTrace", .arr (← rounds.get)), ("noteTreeTrace", .arr (← noteRounds.get))]
  return Json.mkObj [("before", stateRow before), ("preparedJobs", Protocol.encodeJobs scope.prepared.jobs),
    ("cases", .arr rows)]

public def main (args : List String) : IO Unit := do
  let [sha, blake, native, prefixPath, framePath] := args | throw (IO.userError "expected providers, prefix and frame")
  let history ← History.Backend.create blake
  let notes ← NoteTree.Backend.create native
  let sapling ← NoteTree.Backend.createSapling native
  try
    IO.println (← observe history notes sapling sha native prefixPath framePath).compress
  finally
    sapling.stop
    notes.stop
    history.stop
