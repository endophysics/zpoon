module

import all Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8BatchWire

namespace Tests.NU8BatchLiveControls

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8Acceptance
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def require (condition : Bool) (detail : String) : IO Unit :=
  unless condition do throw (IO.userError detail)

private def field [FromJson α] (j : Json) (name : String) : IO α :=
  IO.ofExcept ((j.getObjValAs? α name).mapError fun e => s!"{name}: {e}")

private def jsonFile (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- The sealed pre-wave packet has logical JSONL; newly captured packets
contain the physical report stream. Reconstruct only the single test row. -/
private def logicalReport (stream : IO.FS.Handle) : IO Json := do
  let begin ← IO.ofExcept (Json.parse (← stream.getLine))
  if (begin.getObjValAs? String "protocol").toOption != some NU8Report.protocol then return begin
  let invocation : Nat ← field begin "invocation"
  require ((← field (α := String) begin "event") == "outcome") "missing report outcome"
  let mut bytes := ByteArray.empty
  repeat
    let j ← IO.ofExcept (Json.parse (← stream.getLine))
    require ((← field (α := String) j "protocol") == NU8Report.protocol &&
      (← field (α := Nat) j "invocation") == invocation) "foreign report fragment"
    let event : String ← field j "event"
    if event == "complete" then
      require ((← field (α := Nat) j "bytes") == bytes.size) "incomplete logical report"
      let some body := String.fromUTF8? bytes | throw (IO.userError "report is not UTF-8")
      return ← IO.ofExcept (Json.parse body)
    let chunk ← IO.ofExcept (j.getObjVal? "hex" >>= decodeHex)
    require (event == "chunk" && (← field (α := Nat) j "offset") == bytes.size &&
      !chunk.isEmpty && chunk.size ≤ NU8Report.payloadBytes) "invalid report interval"
    bytes := bytes ++ chunk
  throw (IO.userError "incomplete report")

private def source (raw : ByteArray) (receivedAt : Nat) : Json :=
  .mkObj [("sourceHex", toJson (encodeHex raw)), ("receivedAt", toJson receivedAt)]

private def original (dir : System.FilePath) (cases : List Json) (name : String) : IO Json := do
  let some row := cases.find? (fun j => (j.getObjValAs? String "id").toOption == some name)
    | throw (IO.userError s!"missing original {name}")
  let raw ← IO.FS.readBinFile (dir / (name ++ ".raw"))
  let fixture ← IO.ofExcept (row.getObjVal? "rawHex" >>= decodeHex)
  require (raw == fixture) s!"publication inputs differ from the original {name} bytes"
  return source raw (← field row "receivedAt")

private def command (c : Retained.Controller) (op : String) (extra : List (String × Json)) : String :=
  (Json.mkObj ([("op", toJson op), ("session", toJson c.session),
    ("generation", toJson c.generation)] ++ extra)).compress

private structure Result where
  outcome : Retained.Outcome
  attempts : Array Json

/-- Use the same command decoder, selected attempt, provider exchanges and
retained installer as the acceptance worker. Only the test's owner may supply
controlled entropy. No alternate validation or installation path is used. -/
private def change (p : Providers) (c : Retained.Controller) (detach : List Nat)
    (blocks : List Json) : IO Result := do
  let log ← IO.mkRef #[]
  let line := command c "switch" [("detach", toJson detach), ("blocks", toJson blocks)]
  let parsed ← IO.ofExcept (NU8Acceptance.decode line)
  let result ← operate (attemptSelected p c.session log id) c none p.batch (.ok parsed.op)
  return ⟨result.outcome, ← log.get⟩

private def accepted (r : Result) (count : Nat) (height : Nat) : IO Retained.Controller := do
  let c := r.outcome.published
  require (r.outcome.failure.isNone && r.outcome.progress == count && c.active.state.view.height == height)
    s!"expected {count} installed records at H{height}, got {reprStr r.outcome.failure}"
  return c

private def refused (before : Retained.Controller) (r : Result) (reason : Failure) : IO Unit := do
  let after := r.outcome.published
  require (decide (r.outcome.failure = some reason) && r.outcome.progress == 0 &&
    decide (after.active.state.ConsensusEq before.active.state) && after.session == before.session &&
    after.generation > before.generation &&
    after.active.records.map (·.issued) == before.active.records.map (·.issued))
    s!"refusal changed retained state or had the wrong category: {reprStr r.outcome.failure}"

private def ticketState (owner : NU8BatchOwner.Handle) (used pending aggregates : Nat) : IO Json := do
  let report ← NU8BatchOwner.report owner
  require ((← field report "attempts") == used && (← field report "pending") == pending &&
    (← field report "aggregateCalls") == aggregates && (← field report "individualCalls") == (0 : Nat))
    "wrong charged opportunities or reached verifier calls"
  return report

private def oneAttempt (r : Result) : IO Json := do
  let #[a] := r.attempts | throw (IO.userError "expected exactly one original worker attempt")
  return a

private structure OriginalJob where
  bundle : Json
  sourceHex : String

private def residual (r : Result) (originalJob : OriginalJob) (stages : List String) : IO Unit := do
  let attempt ← oneAttempt r
  let [row] ← field attempt "shielded" | throw (IO.userError "expected H601 shielded job")
  let q : Json ← field row "request"
  let rs : Json ← field row "response"
  let e : Json ← field rs "residual"
  let calls : List Json ← field e "calls"
  let actualScope : Json ← field q "scope"
  let owner : Json ← field actualScope "owner"
  require ((← field attempt "stages") == stages && (← field q "pool") == "ironwood" &&
    (← field q "revision") == "PostNu6_3" && (← field q "skipSpendAuth") == true &&
    (← field owner "transaction") == (3 : Nat) && (← field owner "version") == (7 : Nat) &&
    (← field owner "original") == originalJob.sourceHex && (← field q "bundle") == originalJob.bundle &&
    (← calls.mapM (field · "role")) == ["aggregateProof", "binding"] &&
    (← calls.mapM (field · "accepted")) == [true, true])
    "H601 did not reach the original residual-only SpendAuth path"

private def earlyStages : List String := ["admitted", "prepared", "planned"]
private def allStages := earlyStages ++ ["collected", "authorized", "built", "constructed"]
private def maxWidth : Width := ⟨16, by decide, by decide⟩
private def noQuota : Quota := ⟨0, by decide⟩
private def limb (n : UInt8) : ByteArray := ⟨#[n] ++ Array.replicate 15 0⟩

private def screen (p : Providers) (parent : Retained.Controller) (h601 : Json)
    (originalJob : OriginalJob) (duplicate : Bool) : IO Json := do
  let width := if duplicate then (⟨1, by decide, by decide⟩ : Width) else maxWidth
  let cap := if duplicate then 2 else 1
  let bytes := if duplicate then limb 3 else limb 0 ++ limb 0
  let draws ← IO.mkRef (#[] : Array Nat)
  let h ← NU8BatchOwner.createForTest parent.session ⟨cap, width, noQuota, .conditional⟩ fun n => do
    draws.modify (·.push n)
    return bytes
  let r ← change {p with batch := some h} parent [] [h601]
  refused parent r (.operational "SpendAuth batch coefficient screening")
  residual r originalJob earlyStages
  let report ← ticketState h cap 0 cap
  let rows ← NU8BatchOwner.sessionTrace h
  let some (_, last) := rows.getLast? | throw (IO.userError "screening never charged")
  require ((← draws.get) == (if duplicate then #[16, 16] else #[32]) && rows.length == cap &&
    rows.all (fun (request, row) => row.check request && row.individual == .notRun) &&
    last.aggregate == .reply ⟨.error .drawCheck, some bytes.size⟩ && last.allocation == .bytes bytes &&
    last.history == some (if duplicate then bytes else ByteArray.empty) &&
    (!duplicate || rows.head?.any (fun (_, first) => first.aggregate == .reply ⟨.ok true, some 16⟩)))
    "screening lost the exact live allocation or the earlier positive prefix"
  return .mkObj [("case", toJson (if duplicate then "synthetic-cross-chunk-duplicate" else "synthetic-zero")),
    ("height", toJson r.outcome.published.active.state.view.height), ("batch", report)]

private def awaitGate (signal : IO.Promise Unit) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 60000
  while !(← IO.hasFinished signal.result?) do
    if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "live callback rendezvous timed out")
    IO.sleep 1

private def latest (c : Retained.Controller) : IO Retained.Edge :=
  match c.active.records with
  | e :: _ => pure e
  | [] => throw (IO.userError "missing retained edge")

private def aba (oldProviders newProviders : Providers) (parent : Retained.Controller)
    (h600 rival600 h601 : Json) (originalJob : OriginalJob) (allocation : ByteArray) : IO (Retained.Controller × Json) := do
  let oldEntered ← IO.Promise.new (α := Unit)
  let oldRelease ← IO.Promise.new (α := Unit)
  let newEntered ← IO.Promise.new (α := Unit)
  let newRelease ← IO.Promise.new (α := Unit)
  let draw ← IO.mkRef 0
  let h ← NU8BatchOwner.createForTest parent.session ⟨2, maxWidth, noQuota, .conditional⟩ fun n => do
    require (n == 32 && allocation.size == n) "unexpected original entropy extent"
    let i ← draw.modifyGet fun i => (i, i + 1)
    match i with
    | 0 => oldEntered.resolve (); awaitGate oldRelease
    | 1 => newEntered.resolve (); awaitGate newRelease
    | _ => throw (IO.userError "extra charged callback")
    return allocation
  let oldProviders := {oldProviders with batch := some h}
  let newProviders := {newProviders with batch := some h}
  let old ← IO.asTask (change oldProviders parent [] [h601]) (prio := .dedicated)
  try
    awaitGate oldEntered
    let before ← ticketState h 1 1 0
    let sibling ← accepted (← change newProviders parent [(← latest parent).issued] [rival600]) 1 600
    require (sibling.active.state.view.tip != parent.active.state.view.tip) "schedule did not switch siblings"
    let returned ← accepted (← change newProviders sibling [(← latest sibling).issued] [h600]) 1 600
    require (decide (returned.active.state.ConsensusEq parent.active.state) && returned.generation > parent.generation)
      "schedule did not return to the same parent at a fresh generation"
    let new ← IO.asTask (change newProviders returned [] [h601]) (prio := .dedicated)
    try
      awaitGate newEntered
      let overlap ← ticketState h 2 1 0
      oldRelease.resolve ()
      let oldResult ← IO.ofExcept old.get
      refused parent oldResult (.stale "SpendAuth batch stale generation")
      residual oldResult originalJob earlyStages
      let afterLate ← ticketState h 2 1 0
      require (afterLate == overlap) "late old callback changed the successor's pending ticket"
      newRelease.resolve ()
      let newResult ← IO.ofExcept new.get
      let published ← accepted newResult 1 601
      residual newResult originalJob allStages
      let installed ← latest published
      let [(request0, lost), (request1, good)] ← NU8BatchOwner.sessionTrace h
        | throw (IO.userError "ABA did not preserve both debits")
      require (lost.check request0 && lost.sequence == 0 && lost.allocation == .missing .abandoned &&
        lost.aggregate == .missing .abandoned && lost.prefix == some 2 && lost.individual == .notRun &&
        good.check request1 && good.sequence == 1 && good.allocation == .bytes allocation &&
        good.aggregate == .reply ⟨.ok true, some 32⟩ && good.individual == .notRun &&
        request0.invocation != request1.invocation &&
        request0.opportunity.plan.owner.generation == parent.generation &&
        request1.opportunity.plan.owner.generation == returned.generation &&
        installed.checked.assurance.tickets == [1]) "wrong ticket was retained after the late callback"
      let exhausted ← change newProviders published [installed.issued] [h601]
      refused published exhausted (.operational "SpendAuth batch attempt cap")
      residual exhausted originalJob earlyStages
      require ((← draw.get) == 2) "abandonment restored attempt credit"
      let last ← ticketState h 2 0 1
      return (published, .mkObj [("case", toJson "synthetic-overlap-original-sibling-return"),
        ("parent", toJson parent.active.state.view.tip.displayHex),
        ("sibling", toJson sibling.active.state.view.tip.displayHex),
        ("returned", toJson returned.active.state.view.tip.displayHex),
        ("heights", toJson [oldResult.outcome.published.active.state.view.height,
           published.active.state.view.height, exhausted.outcome.published.active.state.view.height]),
        ("before", before), ("late", afterLate), ("batch", last)])
    finally
      newRelease.resolve ()
      discard (IO.ofExcept new.get)
  finally
    oldRelease.resolve ()
    discard (IO.ofExcept old.get)

/-- A sizing fault only at the collector input. Repeat original rows without
inventing new original intervals or valid proofs. Exercise both real native
routes, which must refuse these synthetic rosters before charging an owner. -/
private def groupLimit (p : Providers) (plan : Parallel.Plan) (n : Nat) : IO Json := do
  let some original := select plan 0 | throw (IO.userError "missing original Ironwood job")
  let some action := original.bundle.actions.head? | throw (IO.userError "missing sizing seed")
  let actions := (List.replicate n action)
  let job := {original.modern with bundle := .protocol {original.bundle with actions}}
  let plan := {plan with mixed := {plan.mixed with rows := [.modern [job]]}}
  let h ← NU8BatchOwner.create plan.owner.session ⟨1, maxWidth, noQuota, .conditional⟩
  let trace ← IO.mkRef []
  let live ← NU8BatchOwner.begin h plan
  let r ← try
    let observe : NU8RedJubjub.Observers := ⟨fun _ => pure (), none⟩
    NU8BatchWire.run h live NU8MixedShieldedWire.productionLimits p.shielded trace
      (batchFullCheck p observe) (batchResidualCheck observe)
    finally NU8BatchOwner.retire h live
  let [wire] ← trace.get | throw (IO.userError "sizing control did not reach the native provider")
  let q : Json ← field wire "request"
  let response : Json ← field wire "response"
  let fault : Json ← field response "failure"
  let bundle : Json ← field q "bundle"
  let seen : List Json ← field bundle "actions"
  let (kind, code, expectedFailure) := if n == 16 then
    ("unsupported", "capability", Failure.unsupported "shielded request")
    else ("invalid", "proof-length", Failure.rejected "shielded input")
  require (seen.length == n && (q.getObjValAs? Bool "skipSpendAuth").toOption == (if n == 16 then some true else none) &&
    (← field fault "kind") == kind && (← field fault "code") == code &&
    (match r with | .error e => decide (e = expectedFailure) | .ok _ => false))
    "native request did not enforce the 16/17 Action dispatch boundary"
  let report ← ticketState h 0 0 0
  return .mkObj [("case", toJson "synthetic-sizing-only-not-a-publication"), ("members", toJson n),
    ("residual", toJson (n == 16)), ("nativeFailure", fault), ("batch", report)]

private def originalOutsideBatch (p : Providers) (parent : Retained.Controller)
    (h603 : Json) (version : Nat) : IO Json := do
  let h ← NU8BatchOwner.create parent.session ⟨1, maxWidth, noQuota, .conditional⟩
  let r ← change {p with batch := some h} parent [] [h603]
  let c ← accepted r 1 603
  let attempt ← oneAttempt r
  let rows : List Json ← field attempt "shielded"
  let calls ← rows.mapM fun row => do
    let q : Json ← field row "request"
    let response : Json ← field row "response"
    let scope : Json ← field q "scope"
    let owner : Json ← field scope "owner"
    let calls : List Json ← field response "calls"
    require ((← field owner "version") == version &&
      (q.getObjVal? "skipSpendAuth").isOk == false && (← calls.mapM (field · "accepted")).all id)
      "ineligible shielded job lost its individual authorization"
    return ((← field (α := String) q "pool"), ← calls.mapM (field (α := String) · "role"))
  require (calls == [("sapling", ["spendProof", "spendSignature", "outputProof", "outputProof", "binding"]),
      ("orchard", ["aggregateProof", "actionSignature", "actionSignature", "binding"])] &&
    (← latest c).checked.assurance.tickets.isEmpty) "original Sapling or Orchard did not keep its full call inventory"
  return .mkObj [("case", toJson s!"original-v{version}-sapling-orchard-source-exclusion"),
    ("height", toJson c.active.state.view.height),
    ("calls", toJson calls), ("batch", ← ticketState h 0 0 0)]

private def providers (native pq pqSha lockSha shielded : String) : IO Providers := do
  return ⟨← NU8PolicyProviders.setup native pq pqSha lockSha "crates/bonsai-native/Cargo.lock" true true {},
    (← Zcash.Runtime.Historical.NoteTree.Backend.createSapling native).strict,
    (← Zcash.Runtime.Historical.NoteTree.Backend.create native).strict, shielded,
    #["python3", "-I", "-S", "-B", "tools/nu8_header_provider.py"], ← IO.mkRef 60000,
    ← IO.mkRef NU8MixedShieldedWire.productionLimits, ← IO.mkRef NU8OldScript.maxTranscriptBytes,
    some 2, none, true, true, false, .native, {}, none, none⟩

public def _root_.main (args : List String) : IO Unit := do
  let [packet, integrated, h603V7Path, sha, blake, native, pq, pqSha, lockSha, shielded] := args
    | throw (IO.userError "expected publication-packet integrated-owner original-h603-v7 sha blake native pq pq-sha lock-sha shielded")
  let publication : System.FilePath := packet
  let dir := publication / "inputs" / "legacy"
  let cases ← field (← jsonFile "fixtures/nu8-acceptance/suffix.json") "cases"
  let h600 ← original dir cases "h600"
  let rival600 ← original dir cases "h600-competing"
  let h601 ← original dir cases "h601"
  let h602 ← original dir cases "h602"
  let historical ← jsonFile "fixtures/nu8-acceptance/suffix-spends.json"
  let h603 := Json.mkObj [("sourceHex", ← field historical "rawHex"), ("receivedAt", ← field historical "receivedAt")]
  let h603V7Cases : Json ← field (← jsonFile "fixtures/nu8-acceptance/alt-spends.json") "cases"
  let h603V7Row : Json ← field h603V7Cases "h603-v7"
  let v7Raw ← IO.FS.readBinFile h603V7Path
  require (encodeHex (Digest.sha v7Raw).val == (← field h603V7Row "sha256")) "foreign original V7 H603 bytes"
  let h603V7 := source v7Raw (← field h603V7Row "receivedAt")
  let stream ← IO.FS.Handle.mk (publication / "lanes" / "serial" / "replies.jsonl") .read
  let _ ← logicalReport stream -- initialization
  let _ ← logicalReport stream -- original H600 installation
  let serial ← logicalReport stream
  let [attempt] ← field serial "attempts" | throw (IO.userError "missing original serial H601 attempt")
  let [job] ← field attempt "shielded" | throw (IO.userError "missing original serial H601 request")
  let request : Json ← field job "request"
  let scope : Json ← field request "scope"
  let raw ← IO.ofExcept (h601.getObjVal? "sourceHex" >>= decodeHex)
  let [start, stop] ← field (α := List String) scope "source"
    | throw (IO.userError "missing retained original H601 transaction interval")
  let some begin := start.toNat? | throw (IO.userError "invalid original transaction start")
  let some endPos := stop.toNat? | throw (IO.userError "invalid original transaction end")
  require (begin < endPos && endPos ≤ raw.size && (← field scope "ordinal") == "3")
    "foreign original H601 transaction interval"
  let originalJob : OriginalJob := ⟨← field request "bundle", encodeHex (raw.extract begin endPos)⟩
  -- Tests.NU8OriginalLedger already checked the exact original ticket. Reuse
  -- its delivered allocation as test data only, not a fresh entropy claim.
  let ledger ← jsonFile (System.FilePath.mk integrated / "reply")
  let allocation ← IO.ofExcept (ledger.getObjVal? "allocation" >>= decodeHex)
  require ((← field ledger "publication") == "none" && (← field ledger "occurrence") == (3 : Nat) &&
    (← field ledger "status") == "accepted" && allocation.size == 32)
    "integrated Tests.NU8OriginalLedger observation does not match the H601 coordinate"
  let invalidWidth ← (NU8Acceptance.run ["--spend-batch", "conditional", "1", "17", "0"]).toBaseIO
  require ((match invalidWidth with
    | .error e => e.toString == "expected SpendAuth batch width 1..16" | .ok _ => false))
    "width 17 passed the actual worker options"
  -- Both streams use production providers. Reserve one stream for the paused
  -- callback, so the rival, return and successor do not share its tree jobs.
  let replay ← NU8Prefix.replay
    ⟨dir / "profile.json", dir / "initialize.jsonl", dir / "advance.jsonl", sha, blake, native⟩
    true (localSinsemilla := true)
  let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
  let root : Retained.Controller := ⟨⟨.historical replay.controller.active.state, []⟩,
    replay.controller.generation, session⟩
  let p ← providers native pq pqSha lockSha shielded
  try
    let parent ← accepted (← change p root [] [h600]) 1 600
    IO.println (← screen p parent h601 originalJob false).compress
    IO.println (← screen p parent h601 originalJob true).compress
    let (published, stale) ← do
      let other ← providers native pq pqSha lockSha shielded
      try aba p other parent h600 rival600 h601 originalJob allocation
      finally close other
    require ((← NU8Report.collect (NU8Prefix.observe replay published.active.state)) ==
      (← field (α := Json) serial "observed"))
      "successful retry differs from the original serial worker state"
    let [entry] := (← latest published).checked.assurance.entries
      | throw (IO.userError "expected a single retained original certificate")
    IO.println stale.compress
    IO.println (← groupLimit p entry.request.opportunity.plan 16).compress
    IO.println (← groupLimit p entry.request.opportunity.plan 17).compress
    let at602 ← accepted (← change p published [] [h602]) 1 602
    IO.println (← originalOutsideBatch p at602 h603 5).compress
    IO.println (← originalOutsideBatch p at602 h603V7 7).compress
  finally close p

end Tests.NU8BatchLiveControls
