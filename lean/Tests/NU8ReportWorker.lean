module

import all Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8MonetaryReadback

namespace Tests.NU8ReportWorker
open Lean Zcash.Types Zcash.Runtime Zcash.Runtime.Historical
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical (UtxoTable HashSet TreeState)

private abbrev HistoricalState := Zcash.Validation.Historical.State

private def require (condition : Bool) (reason : String) : IO Unit :=
  unless condition do throw (IO.userError reason)

private def supplied (count width : Nat) : IO (NU8Prefix.Replay × HistoricalState) := do
  let source := include_str "../../profiles/configured-regtest-nu7.json"
  let original ← IO.ofExcept (Json.parse source >>= (·.getObjVal? "consensus"))
  let profile ← IO.ofExcept (NU8Prefix.decodeProfile source.toUTF8)
  let tree : TreeState := ⟨0,⟨#[1,254]⟩,3⟩
  let anchors : HashSet := (({} : HashSet).insert 0 1).insert 2 3
  let script := ByteArray.mk (Array.replicate width 166)
  let mut utxos : UtxoTable := {}
  for i in [:count] do
    let k : OutPoint := ⟨0,(count - i).toUInt32⟩
    utxos := utxos.insert k ⟨k,⟨(i+1 : Nat),script⟩,i,i % 2 == 0,4⟩
  -- The historical snapshot cursor addresses the prefix by height, from
  -- genesis through the tip, not by ordinal in an arbitrary sparse map.
  let height := 81
  let mut history : Std.TreeMap Nat Zcash.Validation.Historical.PrefixEntry := {}
  for h in [:height + 1] do
    history := history.insert h ⟨h,1,2⟩
  let s : HistoricalState := {
    profile, height, tip := 1, chainWork := 700, headers := #[], utxos,
    sprout := ⟨tree,({} : Std.TreeMap Hash32 TreeState).insert 0 tree,anchors,19⟩,
    sapling := ⟨true,tree,anchors,anchors,6⟩,
    orchard := ⟨true,tree,anchors,{},7⟩,
    ironwood := ⟨false,tree,anchors,anchors,0⟩,
    history := none, transparentValueBalance := (count * (count + 1) / 2 : Nat),
    deferredValueBalance := 8, nsmValueBalance := 100,
    «prefix» := history }
  return (⟨s,original,⟨⟨s,[]⟩,81⟩⟩,s)

private def checkObservation (r : NU8Prefix.Replay) (s : HistoricalState) : IO Unit := do
  let expected ← BranchProbe.observe r.initial r.consensus s
  let history ← NU8Report.collect (NU8Prefix.observe r (.historical s))
  require ((history.getObjVal? "historical").toOption == some expected)
    "legacy/page/map projection differs from the original full report"
  let typed := Acceptance.embed s
  let k : OutPoint := ⟨0,100⟩
  let pq : Coins.Coin := ⟨k,.pq ⟨11,1,2,3⟩,s.height,false,7,none⟩
  let modern := {typed with entries := typed.entries ++ [(k,pq)], fdldf := 43}
  let observation ← NU8Report.collect (NU8Prefix.observe r (.modern modern))
  require ((observation.getObjVal? "historical").toOption == some expected &&
    (observation.getObjValAs? Nat "fdldf").toOption == some 43)
    "modern historical projection included PQ output or lost a separate coordinate"
  let legacy ← IO.ofExcept (history.getObjValAs? (List Json) "entries")
  let all ← IO.ofExcept (observation.getObjValAs? (List Json) "entries")
  let some last := all.getLast? | throw (IO.userError "missing PQ coin")
  let payload ← IO.ofExcept (last.getObjVal? "payload")
  require (all.dropLast == legacy && (payload.getObjValAs? String "kind").toOption == some "pq" &&
    (payload.getObjValAs? Nat "scheme").toOption == some 2) "typed rows lost plurality or historical ordering"
  let balances ← NU8Report.collect (NU8MonetaryReadback.balances (.modern modern))
  require ((balances.getObjValAs? Int "typedCoinValue").toOption == some (s.transparentValueBalance + 11) &&
    (balances.getObjValAs? Int "storedReserve").toOption == some 100) "incorrect typed physical value or reserve"

private def reader (lines : List String) : IO Frames.Reader := do
  let ref ← IO.mkRef ({data := (String.join lines).toUTF8} : IO.FS.Stream.Buffer)
  Frames.Reader.ofStream (IO.FS.Stream.ofBuffer ref) 180

private def command (g : Nat) (op : String) (extra : List (String × Json) := []) : String :=
  (Json.mkObj ([("op",toJson op),("session",toJson (7 : Nat)),("generation",toJson g)] ++ extra)).compress ++ "\n"

private def block (raw : String) (time : Nat) : List (String × Json) :=
  [("block",Json.mkObj [("sourceHex",toJson raw),("receivedAt",toJson time)])]

private def checkStaging (s : HistoricalState) : IO Unit := do
  let c := Retained.Controller.start 7 s
  let r ← reader [command 0 "switchDetach" [("handle",toJson (31 : Nat))],
    command 0 "switchBlock" (block "0102" 13), command 0 "switchBlock" (block "0201" 29), command 0 "switchEnd"]
  let (.ok (.change [31] [x,y]),width,none) ← NU8Acceptance.assemble r c {frameBytes := 1}
    | throw (IO.userError "could not reconstruct a staged change")
  require (x.raw == ⟨#[1,2]⟩ && x.receivedAt == 13 && y.raw == ⟨#[2,1]⟩ && y.receivedAt == 29 &&
    width == (command 0 "switchBlock" (block "0201" 29)).utf8ByteSize) "staged block extents or order changed"
  let r ← reader [command 1 "switchBlock" (block "ff" 17), command 0 "switchBlock" (block "00" 19),
    command 0 "switchEnd",command 0 "observe"]
  let (.error (.stale _),_,none) ← NU8Acceptance.assemble r c {frameBytes := 1}
    | throw (IO.userError "failed stage did not refuse exactly once")
  let (.ok (some ⟨7,0,.observe⟩),_) ← NU8Acceptance.readCommand r
    | throw (IO.userError "refused stage consumed the next command")
  let r ← reader [command 0 "switchBlock" (block "abcd" 31), command 0 "switchCancel"]
  let (cancel,_,none) ← NU8Acceptance.assemble r c {frameBytes := 1}
    | throw (IO.userError "cancelled switch left a follower")
  let check : Retained.Checker IO := fun _ => throw (IO.userError "cancel entered validator")
  let cancelled ← NU8Acceptance.operate check c none none cancel
  require (cancelled.status == "cancelled" && !cancelled.committed && cancelled.outcome.published.generation == 0)
    "staged cancel retired or published a consensus attempt"
  let retired ← NU8Acceptance.operate check c (some (Retained.pending c x)) none (.ok .cancel)
  require (retired.pending.isNone && retired.outcome.published.generation == 1 && !retired.committed)
    "cancelled prepare left an authorized job"
  let resumed ← NU8Acceptance.operate check retired.outcome.published retired.pending none (.ok (.resume x))
  require (decide (resumed.outcome.failure = some (.stale "no outstanding job"))) "cancelled job was reusable"

/-- The growth case deliberately uses supplied state, not purported chain history.
The from-state projector and actual framed writer both run; memory stays bounded
in the output sink rather than encoding/reassembling a giant report there. -/
private def growth (stream : Bool) : IO Unit := do
  let (r,s) ← supplied 12 (1024 * 1024)
  let c := {Retained.Controller.start 7 s with generation := 3}
  let result : NU8Acceptance.Result := {outcome := ⟨c,none,0⟩, pending := none, status := "initialized"}
  let o := NU8Acceptance.outcomeFrameData 0 result
  let body := NU8Acceptance.replyDocument "supplied-state" r r.controller.active result none none
  if stream then
    NU8Report.deliver o 0 body
    return
  let extent ← NU8Report.measure o 0 body
  require (extent.bytes > 64 * 1024 * 1024 && extent.highWater.outputPayloadBytes == NU8Report.payloadBytes &&
    extent.highWater.outputFrameBytes < 8500) "large supplied state did not use bounded framed output"
  IO.println ((Json.mkObj [("basis",toJson "supplied-state"),("bytes",toJson extent.bytes),
    ("frames",toJson extent.frames),("wireBytes",toJson extent.wireBytes),
    ("outputPayloadBytes",toJson extent.highWater.outputPayloadBytes),
    ("outputFrameBytes",toJson extent.highWater.outputFrameBytes)]).compress)

public def _root_.main : List String → IO Unit
  | [] => do
    let (r,s) ← supplied 7 211
    checkObservation r s
    checkStaging s
  | ["--supplied-growth"] => growth false
  | ["--supplied-stream"] => growth true
  | _ => throw (IO.userError "expected --supplied-growth, --supplied-stream or no arguments")

end Tests.NU8ReportWorker
