module

import all Zcash.Runtime.NU8Acceptance
meta import Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8RedJubjub
import Zcash.Runtime.NU8SpendReadback
meta import Zcash.Runtime.NU8SpendReadback

namespace Tests.NU8OriginalLedger

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8SpendBatch
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def require (condition : Bool) (detail : String) : IO Unit :=
  unless condition do throw (IO.userError detail)

private def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def block (raw : ByteArray) (request : Json) : IO Retained.Input := do
  let source ← IO.ofExcept (request.getObjVal? "block")
  let captured ← IO.ofExcept (source.getObjVal? "sourceHex" >>= decodeHex)
  require (captured == raw) "retained block request differs from the original wire bytes"
  return ⟨raw, ← IO.ofExcept (source.getObjValAs? Nat "receivedAt")⟩

private def unwrap (stage : String) : Except Failure α → IO α
  | .ok value => pure value
  | .error failure => throw (IO.userError s!"{stage}: {reprStr failure}")

private abbrev lockFile := "crates/bonsai-native/Cargo.lock"

private def prepare (parentDir originalDir : System.FilePath)
    (sha blake native pq pqSha lockSha shielded : String) (selection : Json) : IO Parallel.Plan := do
  let originalRequest ← readJson (originalDir / "original.request")
  let [sourceSession, generation, _] ← IO.ofExcept (originalRequest.getObjValAs? (List Nat) "owner")
    | throw (IO.userError "missing original source owner")
  let h601 ← block (← IO.FS.readBinFile (originalDir / "h601.raw")) originalRequest
  let lines ← IO.FS.Handle.mk (parentDir / "worker-production" / "requests.jsonl") .read
  let _ ← lines.getLine -- policy
  let _ ← lines.getLine -- receive
  let parentRequest ← IO.ofExcept (Json.parse (← lines.getLine))
  let h600 ← block (← IO.FS.readBinFile (parentDir / "h600.raw")) parentRequest
  let replay ← NU8Prefix.replay
    ⟨parentDir / "profile.json", parentDir / "initialize.jsonl", parentDir / "advance.jsonl", sha, blake, native⟩
    true (localSinsemilla := true)
  let before := (Retained.Controller.start sourceSession replay.controller.active.state).active.state.view
  require (before.height == 599 && replay.controller.generation + 1 == generation) "wrong H599 predecessor"
  let scripts ← NU8PolicyProviders.setup native pq pqSha lockSha lockFile true true {}
  let k := NU8MixedShieldedWire.productionLimits
  let providers : NU8Acceptance.Providers := ⟨scripts,
    (← Zcash.Runtime.Historical.NoteTree.Backend.createSapling native).strict,
    (← Zcash.Runtime.Historical.NoteTree.Backend.create native).strict,
    shielded, #["python3", "-I", "-S", "-B", "tools/nu8_header_provider.py"], ← IO.mkRef 60000,
    ← IO.mkRef k, ← IO.mkRef NU8OldScript.maxTranscriptBytes, some 2, none, true, true, false, .native, {}⟩
  try
    let parent ← unwrap "original H600 parent" (← NU8Acceptance.attempt providers sourceSession (← IO.mkRef #[]) id
      (scope before replay.controller.generation h600))
    let claimedParent ← IO.ofExcept (selection.getObjValAs? String "parent")
    require (parent.after.height == 600 && encodeHex parent.after.tip.toWireBytes == claimedParent) "wrong H600 parent"
    let q := scope parent.after generation h601
    unless decide (Supported q) do throw (IO.userError "unsupported original H601 source")
    let candidate ← unwrap "H601 economics and resolution" (Economics.staged (Digest.send Digest.sha) q)
    let logs ← IO.mkRef []
    let header ← Header.checkM (NU8Acceptance.headerExchange .native providers.headerCommand
      providers.headerDeadline sourceSession logs) q candidate.prepared.block
    let work ← unwrap "H601 header and shielded preparation" (beginWithHeader q candidate header)
    let b := scripts.pq.identity
    let limits : Parallel.Limits := {
      workers := 2
      oldTranscriptBytes := NU8OldScript.maxTranscriptBytes
      shielded := ⟨k.requestBytes, k.outputBytes, k.stderrBytes, k.deadlineMs, k.itemBound⟩ }
    return Parallel.Plan.ofPrepared sourceSession ⟨native, pq, lockFile, b, .localBonsai b, shielded, "native"⟩
      limits candidate work.plan
  finally NU8Acceptance.close providers

private def width : Width := ⟨2, by decide, by decide⟩
private def quota : Quota := ⟨0, by decide⟩

private def reservation (g : Parallel.SpendBatch.Group p) (c : CollectionContext) : Option ReservedChunk := do
  let admitted := fun (m : Member) => keyAdmitted m && decide (m.signature.size = 64)
  if h : 0 < g.members.length ∧ g.members.length ≤ 16 ∧ g.members.all admitted = true then
    have admits (m) (mem : m ∈ g.members) : m.ActionKeyAdmitted ∧ m.signature.size = 64 := by
      simpa only [admitted, Bool.and_eq_true, keyAdmitted_iff, decide_eq_true_eq] using List.all_eq_true.mp h.2.2 m mem
    match parts : g.chunks width with
    | [xs] =>
      let s : Opportunity := ⟨p, g, width, [], xs, [], parts, h.2.1, fun m mem => (admits m mem).1,
        DrawHistory.empty, Nat.le_refl 0⟩
      return ⟨s, .conditional, quota, c.lane, c.invocation, c.requestBytes,
        ⟨h.1, h.2.1, fun m mem => (admits m mem).1, fun m mem => (admits m mem).2⟩,
        fun impossible => by cases impossible⟩
    | _ => none
  else none

private def checkSource (g : Parallel.SpendBatch.Group p) (plan : Json) : Except String CollectionContext := do
  let job ← NU8RedJubjub.request p.owner.session p.mixed NU8MixedShieldedWire.productionLimits g.position (.modern g.modern)
  let prep := p.owner.candidate.prepared
  let request ← plan.getObjVal? "request"
  let expected := Json.mkObj [
    ("session", toJson (toString p.owner.session)), ("generation", toJson p.owner.generation),
    ("occurrence", toJson g.occurrence), ("source", toJson prep.block.fingerprint.displayHex),
    ("context", toJson (encodeHex (Digest.sha job.compress.toUTF8).val)),
    ("pool", toJson "ironwood"), ("revision", toJson "PostNu6_3"), ("role", toJson "actionSignature")]
  let (base, members) ← readMembers request
  let epoch ← plan.getObjValAs? Nat "epoch"
  unless epoch == 1 && (← plan.getObjValAs? String "lane") == "local" &&
      (← plan.getObjValAs? String "sourceKind") == "original" &&
      (← plan.getObjValAs? String "parent") == encodeHex p.owner.parent.tip.toWireBytes &&
      (← request.getObjVal? "group") == expected && g.occurrence == 3 &&
      base == 0 && members == g.members && members.length == 2 &&
      (← request.getObjValAs? String "mode") == "conditional" &&
      (← request.getObjValAs? Nat "width") == width.val && (← request.getObjValAs? Nat "quota") == quota.val do
    throw "frozen selection differs from the original prepared group"
  return ⟨epoch, ← frozenBytes plan, .local⟩

private def checkTransport (dir : System.FilePath) (input plan : Json) : IO Unit := do
  let [row] ← IO.ofExcept (input.getObjValAs? (List Json) "issued")
    | throw (IO.userError "expected one transported ticket")
  let invocation ← IO.ofExcept do
    let fields ← ["session", "plan", "epoch", "serial", "start", "count"].mapM fun k => do
      return (k, ← row.getObjVal? k)
    pure (Json.mkObj (("operation", toJson "aggregate") :: fields))
  let frame (path : System.FilePath) : IO Json := do
    let file ← IO.FS.Handle.mk (dir / path) .read
    repeat
      let line ← file.getLine
      if line.isEmpty then throw (IO.userError "missing transported aggregate frame")
      let entry ← IO.ofExcept (Json.parse line)
      if (entry.getObjVal? "invocation").toOption == some invocation then return entry
    throw (IO.userError "missing transported aggregate frame")
  let q ← frame "original.requests"
  let reply ← frame "original.replies"
  IO.ofExcept do
    let sent ← q.getObjVal? "request"
    let trial ← row.getObjVal? "trial"
    unless (← sent.getObjValAs? String "operation") == "aggregate" &&
        (← sent.getObjVal? "allocation") == (← trial.getObjVal? "allocation") &&
        (← sent.getObjVal? "history") == (← trial.getObjVal? "history") &&
        (← sent.getObjVal? "members") == (← (← plan.getObjVal? "request").getObjVal? "members") &&
        (← reply.getObjVal? "result") == (← row.getObjVal? "aggregateReply") do
      throw "aggregate request/reply differs from the ledger checkpoint"

/-- The probability statement is for a coupled experiment supplied by the
consumer. A checked transcript is one coordinate, not evidence for the law
or for source/recorder authenticity. -/
private theorem originalAction {p : Parallel.Plan} {g : Parallel.SpendBatch.Group p} {ledger : ClosedLedger} {i : Nat}
    {s : OwnedSession ledger.cap} {path : s.Coordinates} {c : CollectionContext}
    {checked : CheckedGroup ledger s path g width quota c}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (decoded : readClosedLedger raw = .ok ledger)
    (accepted : ledger.accept s path g width quota c = some checked)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.probability (OwnedActionError g width quota c a) ≤
      (ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) :=
  (ClosedLedger.original_action_error_le source selected decoded accepted δnonneg μnonneg law).2.2.2.1

/-- Embed only the recorded coordinate. This row function is not a model
of fresh draws, and is never supplied with a `Law` proof. -/
private def observed (a : OwnedAttempt) (w : a.World) :
    (cap : Nat) → Option (Sigma (@OwnedSession.Coordinates cap))
  | 1 => some ⟨.issue a (fun _ => .stop), .issue w .stop⟩
  | _ => none

private def report (ledger : ClosedLedger) (g : Parallel.SpendBatch.Group p) (c : CollectionContext)
    (r : ReservedChunk) : IO Unit := do
  let [row] := ledger.issued | throw (IO.userError "expected one original ticket")
  require ledger.controlTickets.isEmpty "unexpected primitive control"
  let .bytes allocation := row.allocation | throw (IO.userError "original allocation not delivered")
  if extent : 16 * r.opportunity.drawCount = allocation.size then
    let a : OwnedAttempt := ⟨r, 0, fun _ => row⟩
    let some ⟨s, path⟩ := observed a (r.opportunity.rawOfAllocation allocation extent, 0) ledger.cap
      | throw (IO.userError "expected cap 1")
    let some checked := ledger.accept s path g width quota c
      | throw (IO.userError "original ledger replay or checked group collector failed")
    let [entry] := checked.back.entries | throw (IO.userError "expected one checked entry")
    let .allocation used _ := entry.trial.input | throw (IO.userError "checked entry has no delivered allocation")
    require (used == allocation) "checked trial did not use the transported allocation"
    let run := checked.run
    let ranges := run.certified.map fun e => (e.request.range.1, e.request.range.2, e.row.sequence)
    let actual ← match run.verdict with
      | .ok none => pure "accepted"
      | .ok (some _) => pure "rejected"
      | .error _ => pure "refused"
    require (actual == "accepted" && ranges == [(0, 2, 0)] && run.observedIndividuals.isEmpty &&
        ledger.conditionalTickets == run.certified.map (·.row.sequence)) "unexpected original conditional verdict/ranges"
    if claimed : 0 ∈ ledger.conditionalTickets then
      have _equation := ledger.reported checked.replayed claimed
      IO.println (Json.mkObj [("height", toJson (601 : Nat)), ("occurrence", toJson g.occurrence),
        ("status", toJson actual), ("conditionalRanges", toJson (ranges.map fun (start, count, ticket) => [start, count, ticket])),
        ("allocation", toJson (encodeHex used)), ("charged", toJson checked.back.entries.length),
        ("cap", toJson ledger.cap), ("publication", toJson "none")]).compress
    else throw (IO.userError "the checked equation ticket was not reported")
  else throw (IO.userError "original allocation does not cover the entered prefix")

public def _root_.main (args : List String) : IO Unit := do
  let [evidenceDir, originalDir, parentDir, sha, blake, native, pq, pqSha, lockSha, shielded] := args
    | throw (IO.userError "expected evidence-dir original-dir parent-dir sha blake native pq pq-sha lock-sha shielded")
  let evidenceDir : System.FilePath := evidenceDir
  let input ← readJson (evidenceDir / "session.json")
  let ledger ← IO.ofExcept (readClosedLedger input)
  let [plan] ← IO.ofExcept (input.getObjValAs? (List Json) "plans")
    | throw (IO.userError "expected one original selection")
  checkTransport evidenceDir input plan
  let p ← prepare parentDir originalDir sha blake native pq pqSha lockSha shielded plan
  let some g := select p 0 | throw (IO.userError "missing original H601 Ironwood group")
  let c ← IO.ofExcept (checkSource g plan)
  let some r := reservation g c | throw (IO.userError "original group did not admit its full chunk")
  report ledger g c r

end Tests.NU8OriginalLedger
