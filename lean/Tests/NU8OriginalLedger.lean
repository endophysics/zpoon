module

import all Zcash.Runtime.NU8Acceptance
meta import Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8BatchOwner
import Zcash.Runtime.NU8RedJubjub
import Zcash.Runtime.NU8SelectedMixedCapacity
public import Zcash.Runtime.NU8SpendReadback
meta import Zcash.Runtime.NU8SpendReadback

namespace Tests.NU8OriginalLedger

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Parallel.SpendBatch
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives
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
    ← IO.mkRef k, ← IO.mkRef NU8OldScript.maxTranscriptBytes, some 2, none, true, true, false, .native, {}, none, none⟩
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

private def reservation (g : Parallel.SpendBatch.Group p) (c : CollectionContext) :
    Option {r : ReservedChunk // r.opportunity.plan = p} := do
  let admitted := fun (m : Member) => keyAdmitted m && decide (m.signature.size = 64)
  if h : 0 < g.members.length ∧ g.members.length ≤ 16 ∧ g.members.all admitted = true then
    have admits (m) (mem : m ∈ g.members) : m.ActionKeyAdmitted ∧ m.signature.size = 64 := by
      simpa only [admitted, Bool.and_eq_true, keyAdmitted_iff, decide_eq_true_eq] using List.all_eq_true.mp h.2.2 m mem
    match parts : g.chunks width with
    | [xs] =>
      let s : Opportunity := ⟨p, g, width, [], xs, [], parts, h.2.1, fun m mem => (admits m mem).1,
        DrawHistory.empty, Nat.le_refl 0⟩
      return ⟨⟨s, .conditional, quota, c.lane, c.invocation, c.requestBytes,
        ⟨h.1, h.2.1, fun m mem => (admits m mem).1, fun m mem => (admits m mem).2⟩,
        fun impossible => by cases impossible⟩, rfl⟩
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

/-- Lay out each ideal `Fin` coordinate in exactly sixteen little-endian bytes. -/
private def encodeAllocation (raw : Draws coefficientSpace n) : ByteArray :=
  let slots := (byteDrawsEquiv n).symm raw
  ⟨Array.ofFn fun i : Fin (16 * n) =>
    UInt8.ofNat (slots ⟨i.val / 16, by have := i.isLt; omega⟩
      ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩).val⟩

private theorem encodeAllocation_size (raw : Draws coefficientSpace n) :
    16 * n = (encodeAllocation raw).size := by
  simp [encodeAllocation, ByteArray.size]

private theorem decodeEncodeAllocation (raw : Draws coefficientSpace n) :
    localDraws (encodeAllocation raw) n (encodeAllocation_size raw) = raw := by
  rw [localDraws_eq_byteDraws]
  apply (byteDrawsEquiv n).symm.injective
  simp only [Equiv.symm_apply_apply]
  funext j k
  apply Fin.ext
  have within : 16 * j.val + k.val < 16 * n := by have := j.isLt; have := k.isLt; omega
  change ((encodeAllocation raw).data[16 * j.val + k.val]'(by
    change 16 * j.val + k.val < (encodeAllocation raw).size
    rwa [← encodeAllocation_size raw])).toNat = _
  simp only [encodeAllocation, Array.getElem_ofFn]
  have div : (16 * j.val + k.val) / 16 = j.val := by have := k.isLt; omega
  have mod : (16 * j.val + k.val) % 16 = k.val := by have := k.isLt; omega
  simp only [div, mod]
  exact Nat.mod_eq_of_lt (Fin.isLt _)

/-- Every world delivers exactly that coordinate's bytes to the executable
local sampler. The sealed row and its aggregate bit are not inputs to this
function. This one-slot example starts at empty group history. -/
private def localAttempt (r : ReservedChunk) (session : Nat) : OwnedAttempt := ⟨r, 0, fun (raw, _) =>
  let bytes := encodeAllocation raw
  let t : LocalTrial r.opportunity :=
    ⟨.allocation bytes (encodeAllocation_size raw), raw, .local⟩
  let reply := t.expected
  let individual := match reply.verdict with
    | .error _ => .notRun
    | .ok bit =>
      if (r.mode == .strict || !bit) && r.opportunity.members.length ≤ r.quota.val then
        .reply (r.opportunity.members.map Member.individual)
      else .notRun
  let gate : EntryGate := ⟨session, r.invocation, r.requestBytes, r.lane, r.range,
    r.mode, r.quota, r.opportunity.width⟩
  ⟨0, gate, r.opportunity.members, some r.opportunity.drawCount, some ByteArray.empty,
    .bytes bytes, .reply reply, individual⟩⟩

private def oneSlot (a : OwnedAttempt) (cap : Nat) (one : cap = 1) : OwnedSession cap :=
  one.symm ▸ (.issue a (fun _ => .stop) : OwnedSession 1)

private def oneCoordinate (a : OwnedAttempt) (w : a.World) (one : cap = 1) :
    (oneSlot a cap one).Coordinates := by
  subst cap
  exact .issue w .stop

private theorem oneSlotPlan (a : OwnedAttempt) (one : cap = 1)
    (trace : (oneSlot a cap one).toSession.Trace os) (o : Observation) (mem : o ∈ os) :
    o.opportunity.plan = a.request.opportunity.plan := by
  subst cap
  change (Session.step a.coupled (fun _ => .stop)).Trace os at trace
  cases trace with
  | step _ _ w tail =>
    cases tail
    exact congrArg (·.opportunity.plan) (List.mem_singleton.mp mem)

/-- A separate deterministic control exercises the same model with an all-zero
allocation. It must own its abort at that coordinate, and must not substitute
for the original successful delivery at the captured coordinate. -/
private def checkDrawCheck (input : Json) (r : ReservedChunk) (session : Nat)
    (captured : r.opportunity.Raw) (used : ByteArray) : IO Unit := do
  let control ← IO.ofExcept (readClosedLedger input)
  let [row] := control.issued | throw (IO.userError "expected one draw-check control ticket")
  let .bytes bytes := row.allocation | throw (IO.userError "draw-check control has no allocation")
  require (control.cap == 1 && bytes.data.all (· == 0) && bytes != used &&
    control.controlTickets.isEmpty && control.conditionalTickets.isEmpty) "not the zero-draw original control"
  if extent : 16 * r.opportunity.drawCount = bytes.size then
    let zeros := localDraws bytes r.opportunity.drawCount extent
    let a := localAttempt r session
    let alternate := a.row (zeros, 0)
    require (alternate.allocation == .bytes bytes &&
        alternate.aggregate == .reply ⟨.error .drawCheck, some bytes.size⟩ &&
        alternate.individual == .notRun && alternate.check r) "alternate coordinate did not screen and abort"
    let controlAttempt := localAttempt r control.session
    let controlTree := oneSlot controlAttempt 1 rfl
    require (controlTree.readback control.session (oneCoordinate controlAttempt (zeros, 0) rfl) [row]).isSome
      "draw-check control did not match its own attempted coordinate"
    let s := oneSlot a 1 rfl
    require (s.readback session (oneCoordinate a (captured, 0) rfl) [alternate]).isNone
      "another allocation replaced the ticket at the captured coordinate"
  else throw (IO.userError "draw-check control allocation extent differs from the original prefix")

/-- Successful terminal checking keeps the exact prepared selection, coupling
coordinate and typed collector result together. It confers no publication. -/
public structure OriginalResult (input : Json) (p : Parallel.Plan) where
  private mk ::
  group : Parallel.SpendBatch.Group p
  selectedGroup : select p 0 = some group
  action : Action
  selectedAction : group.bundle.actions[0]? = some action
  context : CollectionContext
  width : Width
  quota : Quota
  ledger : ClosedLedger
  decoded : readClosedLedger input = .ok ledger
  session : OwnedSession ledger.cap
  coordinate : session.Coordinates
  checked : CheckedGroup ledger session coordinate group width quota context
  accepted : ledger.accept session coordinate group width quota context = some checked
  ownerExact : ∀ e ∈ checked.back.entries.filter (fun e => e.row.gate.epoch == context.invocation),
    e.request.opportunity.plan.owner = p.owner
  allocation : ByteArray
  issuedAllocation : ledger.issued[0]?.map (·.allocation) = some (.bytes allocation)
  reported : 0 ∈ ledger.conditionalTickets
  certified : 0 ∈ checked.run.certified.map (·.row.sequence)

/-- This equation is for the collector's own ticket and the original
transported bytes, not just another evaluation on the same roster. -/
@[expose] public def OriginalResult.ExactEquation (result : OriginalResult input p) : Prop :=
  ∃ e ∈ result.checked.run.certified, result.checked.back.entries[0]? = some e ∧
    ∃ (extent : 16 * e.request.opportunity.drawCount = result.allocation.size),
      e.trial.input = .allocation result.allocation extent ∧
      ∃ (full : e.request.opportunity.drawCount = e.request.opportunity.members.length)
        (d : Fin e.request.opportunity.members.length → RedPallas.DecodedInputs),
        (∀ j : Fin e.request.opportunity.members.length, e.request.opportunity.members[j.val].decode = some (d j)) ∧
        signedMSM e.request.opportunity.members d (fun j => e.trial.sample.raw (Fin.cast full.symm j)) = .identity

public theorem OriginalResult.equation (result : OriginalResult input p) : result.ExactEquation := by
  obtain ⟨e, inRange, ticket⟩ := List.mem_map.mp result.certified
  have entry := result.checked.back.certified_at_ticket inRange |>.1
  rw [ticket] at entry
  obtain ⟨_, e', atTicket, issued, _, _, _, _, _, ⟨bytes, extent, received, consumed⟩, equation⟩ :=
    result.ledger.reported result.checked.replayed result.reported
  have same := Option.some.inj (entry.symm.trans atTicket)
  subst e'
  have allocation : bytes = result.allocation := by
    simpa [issued, received] using result.issuedAllocation
  subst bytes
  exact ⟨e, inRange, entry, extent, consumed, equation⟩

/-- Assurance for Action 0 of the actual selected original group. Its local
equation is exact; the error bound is unconditional over the declared
experiment, not posterior after the captured success. Plan coverage and
the law, including their applicability to the original runtime, are
external. The checked capture proves no OS entropy or recorder fidelity. -/
public theorem OriginalResult.guarantee (result : OriginalResult input p)
    (source : p.Coverage sha q) (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport)
    (law : result.session.Law δ μtransport) :
    result.ExactEquation ∧
    result.session.probability (OwnedActionError result.group result.width result.quota result.context result.action) ≤
      (result.ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) ∧
    result.session.toSession.probability (ActionError result.group result.width result.quota result.action) ≤
      (result.ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) :=
  ⟨result.equation, (ClosedLedger.original_action_error_le source result.selectedAction
    result.decoded result.accepted δnonneg μnonneg law).2.2.2.1,
    (ClosedLedger.execution_bound source result.selectedAction result.decoded result.accepted
      result.ownerExact δnonneg μnonneg law).2.2⟩

private def expectPlan (input : Json) : IO Json := do
  let [plan] ← IO.ofExcept (input.getObjValAs? (List Json) "plans")
    | throw (IO.userError "expected one original selection")
  return plan

public def checkOriginal (input drawCheck : Json) (p : Parallel.Plan) : IO (OriginalResult input p) := do
  let plan ← expectPlan input
  match decoded : readClosedLedger input with
  | .error err => throw (IO.userError err)
  | .ok ledger =>
    match selectedGroup : select p 0 with
    | none => throw (IO.userError "missing original H601 Ironwood group")
    | some g =>
      match selectedAction : g.bundle.actions[0]? with
      | none => throw (IO.userError "missing original first Ironwood Action")
      | some action => do
        let c ← IO.ofExcept (checkSource g plan)
        let some r := reservation g c | throw (IO.userError "original group did not admit its full chunk")
        if one : ledger.cap = 1 then
          require ledger.controlTickets.isEmpty "unexpected primitive control"
          match issued : ledger.issued with
          | [row] =>
            match delivered : row.allocation with
            | .bytes allocation =>
              if extent : 16 * r.val.opportunity.drawCount = allocation.size then
                let raw := localDraws allocation r.val.opportunity.drawCount extent
                let a := localAttempt r.val ledger.session
                let s := oneSlot a ledger.cap one
                let coordinate := oneCoordinate a (raw, 0) one
                match accepted : ledger.accept s coordinate g width quota c with
                | none => throw (IO.userError "original ledger replay or checked group collector failed")
                | some checked => do
                  checkDrawCheck drawCheck r.val ledger.session raw allocation
                  if reported : 0 ∈ ledger.conditionalTickets then
                    if tickets : ledger.conditionalTickets = checked.run.certified.map (·.row.sequence) then
                      return {
                        group := g, selectedGroup, action, selectedAction, context := c, width, quota
                        ledger, decoded, session := s, coordinate, checked, accepted, allocation, reported
                        certified := tickets ▸ reported
                        issuedAllocation := by simp [issued, delivered]
                        ownerExact := by
                          intro e mem
                          have inTrace := List.mem_map_of_mem (f := OwnedEntry.observation) (List.mem_filter.mp mem).1
                          exact congrArg (·.owner) ((oneSlotPlan a one checked.back.trace _ inTrace).trans r.property)
                      }
                    else throw (IO.userError "reported and certified tickets differ")
                  else throw (IO.userError "the checked equation ticket was not reported")
              else throw (IO.userError "original allocation does not cover the entered prefix")
            | _ => throw (IO.userError "original allocation not delivered")
          | _ => throw (IO.userError "expected one original ticket")
        else throw (IO.userError "expected cap 1")

private def report (result : OriginalResult input p) : IO Unit := do
  -- Same source, generation and Action list, different typed worker limits.
  let other := { p with owner := { p.owner with limits := { p.owner.limits with workers := p.owner.limits.workers + 1 } } }
  let some alternate := select other 0 | throw (IO.userError "missing alternate owner selection")
  require (alternate.members == result.group.members &&
    (collect alternate result.width .conditional result.quota result.context result.checked.back.entries).isNone)
    "collector accepted an identically encoded group with a different owner"
  let run := result.checked.run
  let ranges := run.certified.map fun e => [e.request.range.1, e.request.range.2, e.row.sequence]
  require (ranges == [[0, 2, 0]] && run.observedIndividuals.isEmpty) "unexpected original conditional ranges"
  IO.println (Json.mkObj [("height", toJson (601 : Nat)), ("occurrence", toJson result.group.occurrence),
    ("status", toJson "accepted"), ("conditionalRanges", toJson ranges),
    ("allocation", toJson (encodeHex result.allocation)), ("charged", toJson result.checked.back.entries.length),
    ("cap", toJson result.ledger.cap), ("publication", toJson "none")]).compress

private def failedAs (expected : Failure) : Except Failure α → Bool
  | .error actual => actual == expected
  | .ok _ => false

private def limbs (first : UInt8) : ByteArray := ⟨(Array.replicate 16 (0 : UInt8)).set! 0 first⟩

/-- Flip a low scalar bit in both original signatures for a nonpublishing
collector control. The local verifier, quota checks and debits are unchanged. -/
private def ownerFallbackControls (p : Parallel.Plan) : IO Unit := do
  let some g := select p 0 | throw (IO.userError "missing original group for fallback controls")
  let [first, second] := g.bundle.actions | throw (IO.userError "expected two original Actions")
  let flip (bytes : ByteArray) (action : Action) :=
    let i := action.auth.site.record.signature.start + 32
    bytes.set! i (bytes[i]! ^^^ 1)
  let bytes := flip (flip first.auth.site.owner.authCursor.bytes first) second
  let mutate (action : Action) : Action :=
    let owner := action.auth.site.owner
    { action with auth.site.owner := { owner with envelope.cursor.bytes := bytes } }
  let bundle := { g.bundle with actions := [mutate first, mutate second] }
  let job := { g.modern with bundle := .protocol bundle }
  let testPlan := { p with mixed.rows := [.modern [job]] }
  let some bad := select testPlan 0 | throw (IO.userError "missing controlled fallback group")
  let single : Width := ⟨1, by decide, by decide⟩
  let one : Quota := ⟨1, by decide⟩
  let two : Quota := ⟨2, by decide⟩
  let rejected := Failure.rejected (.actionSpend bad.occurrence .ironwood 0)
  let exhausted := Failure.quota ⟨.spendAuthLifetime, some 1, some 0, some 1⟩
  let unbudgeted := Failure.quota ⟨.spendAuthFallback, some 1, some 0, none⟩
  for (cap, budget, expected, individuals) in [
      (2, one, unbudgeted, [.reply [false], .notRun]),
      (2, two, rejected, [.reply [false], .reply [false]]),
      (1, two, exhausted, [.reply [false]])] do
    let fills ← IO.mkRef (1 : UInt8)
    let owner ← NU8BatchOwner.createForTest p.owner.session ⟨cap, single, budget, .conditional⟩ fun n => do
      require (n == 16) "fallback control expected a decodable singleton"
      let coefficient ← fills.modifyGet fun i => (i, i + 1)
      return limbs coefficient
    let token ← NU8BatchOwner.begin owner testPlan
    require (failedAs expected (← NU8BatchOwner.run owner token bad) && !(← NU8BatchOwner.claim owner token))
      s!"fallback did not respect refusal precedence for cap {cap}, quota {budget.val}"
    let trace ← NU8BatchOwner.sessionTrace owner
    let rows := trace.map Prod.snd
    require (rows.map (·.sequence) == List.range cap &&
      rows.map (fun row => row.members.map Member.index) == (List.range cap).map (fun i => [i]) &&
      rows.map (·.individual) == individuals &&
      rows.map (·.history) == (List.range cap).map (fun i => some (if i == 0 then ByteArray.empty else limbs 1)) &&
      trace.all (fun (r,row) => row.check r && row.aggregate == .reply ⟨.ok false, some 16⟩))
      "fallback lost ordered decisions, coefficient history or debits"
    if expected == rejected then
      let before ← NU8BatchOwner.report owner
      require (failedAs (.stale "SpendAuth batch stale generation") (← NU8BatchOwner.runChecked owner token bad) &&
        (← NU8BatchOwner.report owner) == before && (← fills.get) == 3)
        "stale funded fallback retry requested coefficients or changed the paid terminal rows"

private def strictAttemptControls (p : Parallel.Plan) : IO Unit := do
  let some g := select p 0 | throw (IO.userError "missing original group for strict attempt controls")
  let width : Width := ⟨1, by decide, by decide⟩
  let quota : Quota := ⟨2, by decide⟩
  require ((g.chunks width).map (·.map Member.index) == [[0], [1]])
    "strict attempt controls require the two original H601 chunks"
  for (cap, used) in [(1, 0), (2, 2), (3, 2)] do
    let fills ← IO.mkRef (0 : Nat)
    let owner ← NU8BatchOwner.createForTest p.owner.session ⟨cap, width, quota, .strict⟩ fun n => do
      require (n == 16) "expected one coefficient per strict chunk"
      let i ← fills.modifyGet fun i => (i, i + 1)
      return limbs (UInt8.ofNat (i + 1))
    let token ← NU8BatchOwner.begin owner p
    if used > 0 then
      let .ok (.inl receipts) ← NU8BatchOwner.run owner token g
        | throw (IO.userError s!"strict group with {cap} slots did not complete")
      let trace ← NU8BatchOwner.sessionTrace owner
      require (receipts.map (·.accepted) == [true, true] &&
        trace.map (fun (_, row) => row.sequence) == [0, 1] &&
        trace.all (fun (r, row) => row.check r && row.prefix == some 1 &&
          row.aggregate == .reply ⟨.ok true, some 16⟩ && row.individual == .reply [true]) &&
        (← fills.get) == used)
        "funded strict group lost an original decision or charge"
    let before ← NU8BatchOwner.report owner
    let count := before.getObjValAs? Nat
    require (count "attempts" == .ok used && count "pending" == .ok 0 &&
      count "aggregateCalls" == .ok used && count "individualCalls" == .ok used &&
      count "logicalCoefficientBytes" == .ok (16 * used))
      "strict audit report disagrees with the initial or depleted budget"
    if cap != used then
      let exhausted := Failure.quota ⟨.spendAuthLifetime, some 2, some (cap - used), some used⟩
      require (failedAs exhausted (← NU8BatchOwner.run owner token g) &&
        (← NU8BatchOwner.report owner) == before && (← fills.get) == used &&
        !(← NU8BatchOwner.claim owner token))
        s!"strict group started an underfunded prefix with {cap - used} attempt left"
    else
      require (← NU8BatchOwner.claim owner token) "exactly funded strict group did not settle"

/-- Controlled interleaving and entropy, on the original prepared H601 plan.
This exercises the actual owner and reducer, not the pilot transport. -/
private def ownerControls (p : Parallel.Plan) : IO Unit := do
  let some g := select p 0 | throw (IO.userError "missing original group for owner controls")
  let session := p.owner.session
  let stale := Failure.stale "SpendAuth batch stale generation"
  let exhausted := Failure.quota ⟨.spendAuthLifetime, some 1, some 0, some 2⟩
  let hook ← IO.mkRef (pure () : IO Unit)
  let next ← IO.mkRef (none : Option (NU8BatchOwner.Token p))
  let owner ← NU8BatchOwner.createForTest session ⟨2, width, quota, .conditional⟩ fun n => do
    require (n == 32) "unexpected H601 coefficient prefix"
    (← hook.get)
    return limbs 1 ++ limbs 2
  let old ← NU8BatchOwner.begin owner p
  hook.set do
    hook.set (pure ())
    require (failedAs (.operational "SpendAuth batch group already running") (← NU8BatchOwner.run owner old g))
      "a second group entered during the controlled entropy call"
    next.set (some (← NU8BatchOwner.begin owner p))
  require (failedAs stale (← NU8BatchOwner.run owner old g)) "superseded fill authorized its old generation"
  let some retry ← next.get | throw (IO.userError "missing re-entry into the same plan")
  NU8BatchOwner.retire owner old
  require (failedAs stale (← NU8BatchOwner.run owner old g)) "stale token was revived by the same plan"
  let .ok (.inr cert) ← NU8BatchOwner.run owner retry g
    | throw (IO.userError "original H601 conditional retry did not complete")
  NU8BatchOwner.setMode owner none
  NU8BatchOwner.setMode owner (some .conditional)
  require (failedAs stale (← NU8BatchOwner.run owner retry g)) "mode switch revived the previous token"
  let fresh ← NU8BatchOwner.begin owner p
  require (failedAs exhausted (← NU8BatchOwner.run owner fresh g)) "retirement or mode change restored attempt credit"
  let [(abandoned, lost), (issued, delivered)] ← NU8BatchOwner.sessionTrace owner
    | throw (IO.userError "expected the abandoned and successful charged tickets")
  require (abandoned.invocation != issued.invocation && lost.allocation == .missing .abandoned &&
    lost.aggregate == .missing .abandoned && lost.prefix == some 2 && lost.check abandoned &&
    delivered.check issued && delivered.individual == .notRun && cert.tickets == [1])
    "loss/readback detached from its charged invocation or positive retry ran individuals"
  let [first,second] := delivered.members | throw (IO.userError "expected two distinct Action occurrences")
  let substituted : Member := {first with index := second.index}
  let foreignIndex : Member := {second with index := first.index}
  for roster in [[first], [first,first], [second,first], [first,substituted], [first,foreignIndex]] do
    require (!({delivered with members := roster} : TicketReadback).check issued)
      "omitted, duplicated, reordered or substituted physical Action read back as the original ticket"

  let claimant ← NU8BatchOwner.createForTest session ⟨1, width, quota, .conditional⟩
    (fun _ => pure (limbs 4 ++ limbs 5))
  let openToken ← NU8BatchOwner.begin claimant p
  let .ok (.inr _) ← NU8BatchOwner.run claimant openToken g
    | throw (IO.userError "original H601 publication claim did not finish")
  let sameParent ← NU8BatchOwner.begin claimant p
  require (!(← NU8BatchOwner.claim claimant openToken) && (← NU8BatchOwner.claim claimant sameParent) &&
    !(← NU8BatchOwner.claim claimant sameParent))
    "superseded or already claimed batch generation authorized publication"
  NU8BatchOwner.retire claimant sameParent
  require (!(← NU8BatchOwner.claim claimant sameParent) && (← NU8BatchOwner.sessionRows claimant).length == 1)
    "retiring a consumed claim re-enabled it or rewound its charged journal"

  let single : Width := ⟨1, by decide, by decide⟩
  let audit ← NU8BatchOwner.createForTest session ⟨2, single, ⟨1, by decide⟩, .strict⟩
    (fun _ => throw (IO.userError "strict underquota requested entropy"))
  let auditToken ← NU8BatchOwner.begin audit p
  let underfunded := Failure.quota ⟨.spendAuthStrictAudit, some 2, some 1, none⟩
  require (failedAs underfunded (← NU8BatchOwner.run audit auditToken g) &&
    (← NU8BatchOwner.sessionRows audit).isEmpty) "strict audit entered an underfunded prefix"

  let screened := Failure.operational "SpendAuth batch coefficient screening"
  for (coefficient, cap) in [(0, 1), (3, 2)] do
    let controlled ← NU8BatchOwner.createForTest session ⟨cap, single, quota, .conditional⟩
      (fun _ => pure (limbs coefficient))
    let token ← NU8BatchOwner.begin controlled p
    require (failedAs screened (← NU8BatchOwner.run controlled token g))
      "zero or earlier-group duplicate coefficient did not abort"
    let rows ← NU8BatchOwner.sessionTrace controlled
    let some (_, refused) := rows.getLast? | throw (IO.userError "missing charged draw refusal")
    require (rows.length == cap && rows.all (fun (r, row) => row.check r && row.individual == .notRun) &&
      refused.aggregate == .reply ⟨.error .drawCheck, some 16⟩ &&
      refused.history == some (if cap == 1 then ByteArray.empty else limbs coefficient))
      "sampling refusal lost its exact allocation, prior history or attempt charge"

  let failed ← NU8BatchOwner.createForTest session ⟨1, width, quota, .conditional⟩
    (fun _ => throw (IO.userError "controlled fill refused"))
  let token ← NU8BatchOwner.begin failed p
  require (failedAs (.operational "SpendAuth batch entropy fill") (← NU8BatchOwner.run failed token g))
    "fill refusal was interpreted as a signature verdict"
  let [(request, row)] ← NU8BatchOwner.sessionTrace failed | throw (IO.userError "fill refusal lost its charge")
  require (row.check request && row.allocation == .fillFailure && row.individual == .notRun &&
    row.aggregate == .missing .notDispatched && failedAs stale (← NU8BatchOwner.run failed token g))
    "fill refusal did not retire the generation and preserve the terminal row"

private def selectedLimits (p : Parallel.Plan) : IO Unit := do
  let k := NU8MixedShieldedWire.productionLimits
  let slots ← IO.ofExcept (NU8Capacity.Transport.batchSlots p false false k)
  let offered q := NU8ParallelWire.admitFrom q NU8Capacity.Transport.MixedSlot.packet slots
  let priced := NU8Capacity.Transport.batchMixedExtent p false false []
  let packets := slots.filterMap NU8Capacity.Transport.MixedSlot.packet
  require (packets.any (fun q => q.getObjValAs? Bool "skipSpendAuth" == .ok true))
    "emitted eligible residual was absent from the source-sized batch"
  require (packets.all fun q => (q.getObjVal? "scope" >>= (·.getObjVal? "owner")).isOk)
    "owner-bearing batch was budgeted against unowned requests"
  require (priced.requests.bytes > 1 && offered priced.requests.bytes && !offered (priced.requests.bytes - 1))
    "source-sized batch failed the exact/one-byte-short admission boundary"
  let localSlots ← IO.ofExcept (NU8Capacity.Transport.batchSlots p false true k)
  require (localSlots.length == slots.length &&
    (localSlots.filterMap NU8Capacity.Transport.MixedSlot.packet).length < packets.length)
    "local Action failed to omit the residual native frame while retaining the occurrence"

public def _root_.main (args : List String) : IO Unit := do
  let [evidenceDir, originalDir, parentDir, sha, blake, native, pq, pqSha, lockSha, shielded] := args
    | throw (IO.userError "expected evidence-dir original-dir parent-dir sha blake native pq pq-sha lock-sha shielded")
  let evidenceDir : System.FilePath := evidenceDir
  let input ← readJson (evidenceDir / "session.json")
  let drawCheck ← readJson (evidenceDir / "draw-check.json")
  let plan ← expectPlan input
  checkTransport evidenceDir input plan
  let p ← prepare parentDir originalDir sha blake native pq pqSha lockSha shielded plan
  selectedLimits p
  ownerControls p
  ownerFallbackControls p
  strictAttemptControls p
  report (← checkOriginal input drawCheck p)

end Tests.NU8OriginalLedger
