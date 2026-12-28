module

public import Std.Data.HashMap
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.Historical.SaplingTreePureReplay
public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Primitives.Blake2b256.Exec

public section

namespace Zcash.Runtime.Historical.ScriptProbe

open Lean Zcash.Validation.Historical Zcash.Pools.Transparent.Script
open Zcash.Primitives.Historical
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Pools.Orchard.NoteTree
open Zcash.Validation.Historical.NoteTreeStaged (Request Reply)

abbrev NoteObservation := Request × Reply

/-- Derive a finite interpretation from exactly the staged compression calls.
Reject omitted, additional or inconsistent replies, including a different
result for the same primitive input at a different site. -/
private def replayNotes (plan : NoteTreeStaged.Program α) (rows : List NoteObservation) :
    Option Sinsemilla := do
  let mut remaining := plan
  let mut table : Std.HashMap (List Bool) (Option Node) := ∅
  for (request, reply) in rows do
    let .call call resume := remaining | return ← none
    guard (request.call = call ∧ reply.echo = request)
    let key := sourceMessage (layer call.level) call.left call.right
    if let some previous := table[key]? then
      guard (previous = reply.result)
    else
      table := table.insert key reply.result
    remaining := resume (reply.result.getD exceptional)
  let .done _ := remaining | return ← none
  return fun d message => if d == domain then table[message]?.join else none

private def outcome : Except ScriptExecution.Error Unit → Json
  | .ok _ => .str "ok"
  | .error (.script tx i cause) => Json.mkObj [("transaction", toJson tx), ("input", toJson i),
      ("failure", .str ((reprStr cause).splitOn ".").getLast!)]
  | .error (.signing .discrepancy) => .str "message-disagreement"
  | .error (.transcript cause) => .str ((reprStr cause).splitOn ".").getLast!
  | .error .association => .str "association"
  | .error e => .str (reprStr e)

/-- Isolated consumer checks, not candidate receipts. Keep the actual P2PKH
unlock and selected transaction, but replace its one previous locking program.
SWAP DROP leaves the original public key; the second SWAP puts it over a
malformed signature or a valid DER encoding with a prohibited suffix. -/
private def withoutVerification (scope : MixedBlockValidation.Prepared) (job : Nat)
    (receipts : List Receipt) : IO Json := do
  let projection := scope.commitments.projection
  let some r := receipts.find? (fun r => r.scriptExecution.any (·.version ≥ 5) && !r.job.previousOutputs.isEmpty)
    | throw (IO.userError "missing signing input")
  let some tx := ScriptExecution.selected projection scope.prepared r.job | throw (IO.userError "expected modern input")
  let [wire] := tx.supported.inputs | throw (IO.userError "expected a single input")
  let [coin] := r.job.previousOutputs | throw (IO.userError "expected one resolved coin")
  let some t := r.scriptExecution | throw (IO.userError "missing execution")
  let mut rows := #[]
  for lock in [ByteArray.mk #[0x6a], ByteArray.mk #[0x7c,0x75,1,1,0x7c,0xac],
      ByteArray.mk #[0x7c,0x75,9,0x30,6,2,1,1,2,1,1,4,0x7c,0xac]] do
    let supplied := {coin with scriptPubKey := lock}
    let changed := {r.job with previousOutputs := [supplied]}
    let plan := ScriptExecution.program tx 0 wire supplied
    let (events, _) ← ScriptTrace.drive (fun _ _ => throw (IO.userError "unexpected primitive")) plan
    let localInput := [{r with job := changed, scriptExecution := some {t with job := changed, inputs := [⟨0, events, []⟩]}}]
    let direct := ScriptExecution.check Zcash.Primitives.Blake2b256.hash projection scope.prepared localInput
    let staged ← ScriptExecution.checkM (fun _ => throw (IO.userError "unexpected BLAKE request"))
      job projection scope.prepared localInput
    rows := rows.push (Json.mkObj [("lock", .str (encodeHex lock)), ("pure", outcome direct),
      ("staged", outcome staged), ("events", .arr (events.toArray.map ScriptBackend.eventJson))])
  return .arr rows

/-- Observe the actual staged result and independently run the pure consumer
on precisely the checked vector. Only the qualification mode requests this
extra work. In particular a native refusal is not an interpreted VM failure. -/
def observe (scope : MixedBlockValidation.Prepared) (job : Nat) (run : ScriptTrace.Capture)
    (checked : List Receipt) (challenge : Option String)
    (result : Except MixedBlockValidation.Error MixedBlockValidation.Accepted)
    (notes : List NoteObservation) (readPedersen : IO (Except String Zcash.Pools.Sapling.NoteTree.Pedersen))
    (snapshot : Zcash.Validation.Historical.State → IO Json)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) : IO Json := do
  let value : Except ScriptExecution.Error Unit ← match result with
    | .ok _ => pure (.ok ())
    | .error (.scriptExecution e) => pure (.error e)
    | .error _ => return .null
  let pedersen ← IO.ofExcept (← readPedersen)
  let direct := ScriptExecution.check Zcash.Primitives.Blake2b256.hash scope.commitments.projection scope.prepared checked
  let finish interpretation := match sprout with
    | none => MixedBlockValidation.finish Zcash.Primitives.Blake2b256.hash interpretation pedersen scope checked
    | some ready => MixedBlockValidation.finishSprout Zcash.Primitives.Blake2b256.hash interpretation pedersen scope ready checked
  let pureFinish ← match result, ← run.replayMismatch with
    -- An altered signing batch stops staged replay before the modern tree
    -- exchanges. It is not a VM refusal of the captured Script events.
    | .error _, true => pure Json.null
    | .error _, false => do
      -- Sapling precedes Script; only the modern trees and MMR are still unreached.
      unless notes.isEmpty do throw (IO.userError "note work after Script refusal")
      match finish (fun _ _ => none) with
      | .error (.scriptExecution error) => pure (outcome (.error error))
      | _ => throw (IO.userError "pure finish missed Script refusal")
    | .ok staged, _ => do
      let .ok planned := MixedBlockValidation.planNotes scope checked
        | throw (IO.userError "missing checked note plan")
      let some interpretation := replayNotes (NoteTreeValidation.plan planned.inputs planned.native) notes
        | throw (IO.userError "inconsistent checked note observations")
      let .ok accepted := finish interpretation
        | throw (IO.userError "pure finish rejected staged success")
      pure <| Json.mkObj [("receipts", toJson (accepted.receipts == staged.receipts)),
        ("state", toJson ((← snapshot accepted.after) == (← snapshot staged.after)))]
  let batches := run.replies.map fun replies => Json.arr <| replies.toArray.map fun reply =>
    Json.mkObj [("request", Zcash.Runtime.SignatureDigest.requestJson reply.request),
      ("digest", .str (encodeHex reply.digest))]
  let localCases ← if challenge == some "wrong-digest-false" then withoutVerification scope job run.receipts
    else pure (.arr #[])
  return Json.mkObj [("pure", outcome direct), ("staged", outcome value),
    ("pureFinish", pureFinish),
    ("challenge", toJson challenge), ("checked", ScriptTrace.traceJson checked),
    ("captured", if challenge.isSome then ScriptTrace.traceJson run.receipts else .null),
    ("batches", .arr batches), ("consumed", toJson (← run.position.get)), ("local", localCases)]

end Zcash.Runtime.Historical.ScriptProbe
