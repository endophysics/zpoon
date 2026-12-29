module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedAction
public import Zcash.Runtime.NU8SpendBatch
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.NU8SpendBatch

open Lean Zcash.Experimental.NU8.Parallel.SpendBatch
open Zcash.Runtime.LegacyIdentity (decodeHex)

/-- Only the delivered positive counts, never a discarded worker reply. -/
public def deliveredPositive (row : TicketReadback) : Bool :=
  match row.allocation, row.aggregate with
  | .bytes bytes, .reply ⟨.ok true, _⟩ => decide (16 * encodingPrefixLength row.members = bytes.size)
  | _, _ => false

/-- Read the owner's sealed transcript, not the pilot summary. Sequence numbers
are local to this session. A control consumes a real slot even if no original
Action theorem is applicable to the changed message. -/
public structure ClosedLedger where
  session : Nat
  cap : Nat
  issued : List TicketReadback
  controlTickets : List Nat
  conditionalTickets : List Nat
  acceptedGroups : List (Nat × List Nat)
  delivered : ∀ i ∈ conditionalTickets, issued[i]?.any deliveredPositive = true

private def loss : String → TicketLoss
  | "transport-timeout" => .timeout
  | "cancelled" => .cancelled
  | "abandoned" => .abandoned
  | cause => .transport cause

private def readTrial (j : Json) (cause : String) :
    Except String (Option Nat × Option ByteArray × AllocationReadback) := do
  if j == .null then return (none, none, .missing (loss cause))
  let n ← j.getObjValAs? Nat "prefix"
  let prior ← decodeHex (← j.getObjVal? "history")
  let raw ← j.getObjVal? "allocation"
  if raw == .null then
    if cause == "entropy" then return (some n, some prior, .fillFailure)
    return (some n, some prior, .missing (loss cause))
  return (some n, some prior, .bytes (← decodeHex raw))

private def readAggregate (j : Json) (outcome : String) : Except String AggregateReadback := do
  if j == .null then
    if outcome == "equation" || outcome == "draw-check" then throw "missing worker verdict"
    return .missing (if outcome == "entropy" then .notDispatched else loss outcome)
  if let .ok error := j.getObjVal? "error" then
    if outcome == "equation" || outcome == "draw-check" then throw "worker error is not an equation"
    return .missing (.transport (← error.getStr?))
  let count ← j.getObjValAs? (Option Nat) "randomBytes"
  let result ← j.getObjValAs? (Option Bool) "aggregate"
  let abort ← j.getObjValAs? (Option String) "abort"
  let verdict : Except SamplerAbort Bool ← match result, abort with
    | some b, none => pure (.ok b)
    | none, some "drawCheck" => pure (.error .drawCheck)
    | none, some "unavailable" => pure (.error .unavailable)
    | none, some "fillFailure" => pure (.error .fillFailure)
    | none, some "transport" => pure (.error .transport)
    | none, some "underread" => pure (.error .underread)
    | none, some "overread" => pure (.error .overread)
    | none, some "wrongCall" => pure (.error .wrongCall)
    | none, some "allocationSize" => throw "unexpected allocation extent"
    | _, _ => throw "malformed aggregate receipt"
  let reply := SamplerReply.mk verdict count
  if outcome == "equation" || outcome == "draw-check" then
    unless (outcome == "equation" && abort.isNone) ||
        (outcome == "draw-check" && abort == some "drawCheck") do throw "contradictory aggregate terminal state"
    return .reply reply
  return .discarded reply (loss outcome)

private def individualReply (chunk : Json) : Except String IndividualReadback := do
  let values ← chunk.getObjValAs? (List Bool) "individual"
  let error ← chunk.getObjValAs? (Option String) "individualError"
  match values, error with
  | [], none => return .notRun
  | [], some e => return .failure e
  | _, none => return .reply values
  | _, some _ => throw "ambiguous individual result"

private def laneOf (plan : Json) : Except String Lane := do
  match ← plan.getObjValAs? String "lane" with
  | "local" => return .local
  | "compare" => return .compare
  | _ => throw "unknown equation lane"

/-- Only fields from the frozen selection, never an edited report or a
subsequent retry. `epoch` distinguishes two identical selections. -/
public def frozenBytes (plan : Json) : Except String ByteArray := do
  let fields ← ["parent", "lane", "sourceKind", "request"].mapM plan.getObjVal?
  return (toJson fields).compress.toUTF8

private def readTicket (serial session : Nat) (plan row : Json) (chunk : Option Json)
    (expectedStart : Nat) (prior : ByteArray) : Except String TicketReadback := do
  let epoch ← plan.getObjValAs? Nat "epoch"
  let request ← plan.getObjVal? "request"
  let width ← request.getObjValAs? Nat "width"
  let mode ← request.getObjValAs? String "mode"
  let (base, members) ← readMembers request
  let part := (members.drop expectedStart).take width
  unless base == 0 && !part.isEmpty &&
      (mode == "conditional" || mode == "audit") do throw "invalid entered range"
  let quota ← request.getObjValAs? Nat "quota"
  if mode == "audit" && quota < members.length then
    throw "underfunded strict issuance"
  let start ← row.getObjValAs? Nat "start"
  let count ← row.getObjValAs? Nat "count"
  unless start == expectedStart && count == part.length && (← row.getObjValAs? Nat "serial") == serial &&
      (← row.getObjVal? "plan") == (← plan.getObjVal? "plan") && (← laneOf row) == (← laneOf plan) do
    throw "reservation differs from the frozen chunk"
  let cause ← row.getObjValAs? String "outcome"
  let (n, history, allocation) ← readTrial (← row.getObjVal? "trial") cause
  if let some bytes := history then
    unless bytes == prior do throw "substituted coefficient history"
  let observed ← row.getObjVal? "aggregateReply"
  let aggregate ← readAggregate observed cause
  if cause == "entropy" then
    let eq ← row.getObjVal? "equation"
    unless n.isSome && (← eq.getObjValAs? (Option Nat) "prefix") == n &&
        (← eq.getObjValAs? Nat "randomBytes") == 0 && (← eq.getObjVal? "allocation") == .null &&
        (← eq.getObjVal? "aggregate") == .null && (← eq.getObjValAs? String "reason") == cause &&
        allocation == .fillFailure && observed == .null do throw "ambiguous fill failure"
  if cause == "equation" || cause == "draw-check" then
    let completed ← row.getObjVal? "equation"
    let trial ← row.getObjVal? "trial"
    for key in ["allocation", "prefix"] do
      unless (← completed.getObjVal? key) == (← trial.getObjVal? key) do throw "different trial at retirement"
    for key in ["aggregate", "randomBytes"] do
      unless (← completed.getObjVal? key) == (← observed.getObjVal? key) do throw "different worker result at retirement"
    let reason ← completed.getObjValAs? (Option String) "reason"
    unless reason == (if cause == "equation" then none else some "draw-check") do throw "different retirement reason"
  let individual ← match chunk with
    | some detail => do
      unless (← detail.getObjValAs? Nat "ticket") == serial && (← detail.getObjValAs? Nat "start") == start &&
          (← detail.getObjValAs? Nat "count") == count do throw "foreign collector ticket"
      let reported ← detail.getObjValAs? (Option Bool) "aggregate"
      let actual := match aggregate with | .reply ⟨.ok b, _⟩ => some b | _ => none
      unless reported == actual do throw "collector/worker aggregate disagreement"
      individualReply detail
    | none => do
      unless cause == "abandoned" do throw "missing entered chunk"
      pure .notRun
  if h : 0 < width ∧ width ≤ 16 then
    let gate : EntryGate := ⟨session, epoch, ← frozenBytes plan, ← laneOf plan, (start, count),
      if mode == "audit" then .strict else .conditional, ⟨min quota 16, Nat.min_le_right ..⟩, ⟨width, h⟩⟩
    let ticket : TicketReadback := ⟨serial, gate, part, n, history, allocation, aggregate, individual⟩
    unless TicketReadback.checkWire part ticket do throw "ticket failed local equation or individual readback"
    return ticket
  else throw "invalid chunk width"

/-- Recompute the public verdict from the ordered deliveries. The raw report
may not replace a failed fallback, label quota exhaustion a rejection, or
claim a conditional range after its owner has been retired. -/
private def checkReport (report : Json) (issued : Array Json) (cap used entered : Nat) : Except String Unit := do
  let req ← report.getObjVal? "request"
  let (_, members) ← readMembers req
  let mode ← req.getObjValAs? String "mode"
  let width ← req.getObjValAs? Nat "width"
  unless width > 0 && width ≤ 16 && ["audit", "serial", "conditional"].contains mode do
    throw "invalid report policy"
  let conditional := mode == "conditional"
  let serial := mode == "serial"
  let reason ← report.getObjValAs? (Option String) "reason"
  let stale := reason == some "stale-binding"
  let mut remaining := min 16 (← req.getObjValAs? Nat "quota")
  let mut failed := false
  let mut refusal := if !conditional && remaining < members.length then some "quota" else none
  let mut positives := #[]
  let mut offset := 0
  let chunks ← report.getObjValAs? (Array Json) "chunks"
  -- The key gate and native open precede reservation. These failures have
  -- no ticket, even if the same source later enters under a new epoch.
  if refusal.isNone && chunks.isEmpty && entered == 0 then
    if let some cause := reason then
      if ["transport-retired", "transport-io", "transport-frame", "transport-eof", "transport-timeout",
          "lean-association", "lean-keys"].contains cause ||
          (cause == "native-open" && (← laneOf report) == .compare) then refusal := reason
  for chunk in chunks do
    let n ← chunk.getObjValAs? Nat "count"
    let ticket ← chunk.getObjValAs? (Option Nat) "ticket"
    let bit ← chunk.getObjValAs? (Option Bool) "aggregate"
    unless refusal.isNone && (← chunk.getObjValAs? Nat "start") == offset && n > 0 &&
        n == min width (members.length - offset) && serial == ticket.isNone do throw "invalid collector coverage"
    let values ← chunk.getObjValAs? (List Bool) "individual"
    let error ← chunk.getObjValAs? (Option String) "individualError"
    let checked := !values.isEmpty
    let all := values.all id
    unless (← chunk.getObjValAs? Bool "fallback") == (checked && conditional) &&
        (← chunk.getObjValAs? Bool "discrepancy") == (checked && bit.any (· != all)) do
      throw "invalid fallback or discrepancy"
    if serial && bit.isSome then throw "serial aggregate"
    if !serial && bit.isNone then
      let some i := ticket | throw "uncharged chunk"
      let some entry := issued[i]? | throw "foreign collector ticket"
      let cause ← entry.getObjValAs? String "outcome"
      refusal := some (if cause == "abandoned" then "stale-binding" else cause)
    else if conditional && bit == some true then
      if !stale then positives := positives.push (toJson (← ["start", "count", "ticket"].mapM chunk.getObjVal?))
    else if remaining < n then refusal := some "quota"
    else if error.isSome then refusal := error
    else if !stale || checked then
      unless values.length == n do throw "missing individual delivery"
      if serial && values != ((members.drop offset).take n).map Member.individual then throw "serial verdict mismatch"
      remaining := remaining - n
      failed := failed || !all
    if (refusal.isSome || (conditional && bit == some true)) && checked then throw "unexpected individual results"
    if error.isSome && error != refusal then throw "unexpected individual error"
    offset := offset + n
  if stale then refusal := some "stale-binding"
  if refusal.isNone && offset < members.length then
    unless !serial && used == cap do throw "incomplete report"
    refusal := some "attempt-budget"
  let status := if refusal.isSome then "operational" else if failed then "rejected" else "accepted"
  unless (← report.getObjValAs? String "status") == status && reason == refusal do throw "wrong terminal verdict"
  unless (← report.getObjVal? "conditionalRanges") == .arr positives do throw "unowned positive range"

private def checkReports (session : String) (plans reports : Array Json) :
    Except String (Array (Option Json)) := do
  let mut byEpoch := Array.replicate plans.size (none : Option Json)
  for report in reports do
    let epoch ← report.getObjValAs? Nat "epoch"
    let some plan := plans[epoch - 1]? | throw "unknown report epoch"
    unless epoch != 0 && byEpoch[epoch - 1]?.join.isNone && (← report.getObjValAs? String "session") == session &&
        (← report.getObjValAs? String "publication") == "none" do throw "unowned or repeated report"
    for key in ["epoch", "plan", "parent", "sourceKind", "request", "lane"] do
      unless (← report.getObjVal? key) == (← plan.getObjVal? key) do throw "changed report selection"
    byEpoch := byEpoch.set! (epoch - 1) (some report)
  return byEpoch

/-- Join reservations in issue order to frozen plans and to independently
ordered terminal reports. Never insert an extra observation for an unentered
quota/budget refusal. Caller authenticates the original source and the ledger. -/
public def readClosedLedger (ledger : Json) : Except String ClosedLedger := do
  let id ← ledger.getObjValAs? String "session"
  let raw ← decodeHex (.str id)
  let session := raw.data.foldl (fun (n : Nat) b => n * 256 + b.toNat) 0
  let cap ← ledger.getObjValAs? Nat "cap"
  let plans ← ledger.getObjValAs? (Array Json) "plans"
  let issued ← ledger.getObjValAs? (Array Json) "issued"
  unless raw.size == 16 && cap ≤ 1024 && issued.size ≤ cap && (← ledger.getObjValAs? Bool "closed") do
    throw "unsettled or over-budget session"
  let reports ← checkReports id plans (← ledger.getObjValAs? (Array Json) "reports")
  let mut tickets := #[]
  let mut controls := #[]
  let mut groups := #[]
  let mut positives := #[]
  for plan in plans, report in reports, pos in [:plans.size] do
    let epoch := pos + 1
    unless (← plan.getObjValAs? Nat "epoch") == epoch do throw "unordered plan ledger"
    let mut start := 0
    let mut prior := ByteArray.empty
    let mut terminal := false
    let chunks ← match report with
      | none => pure #[]
      | some r => r.getObjValAs? (Array Json) "chunks"
    let mode ← (← plan.getObjVal? "request").getObjValAs? String "mode"
    let mut entered := 0
    for serial in [tickets.size:issued.size] do
      let row := issued[serial]!
      if (← row.getObjValAs? Nat "epoch") != epoch then break
      unless !terminal && (← row.getObjValAs? String "session") == id do throw "unowned or post-failure issuance"
      let ticket ← readTicket serial session plan row chunks[entered]? start prior
      let kind ← plan.getObjValAs? String "sourceKind"
      if kind == "primitive-control" then controls := controls.push ticket.sequence
      else unless kind == "original" do throw "unknown source domain"
      match ticket.aggregate, ticket.allocation with
      | .reply ⟨.ok _, _⟩, .bytes b => prior := prior ++ b
      | _, _ => terminal := true
      start := start + ticket.gate.range.2
      tickets := tickets.push ticket
      entered := entered + 1
    if mode != "serial" && chunks.size > entered then throw "report for an unissued ticket"
    if let some r := report then
      checkReport r issued cap tickets.size entered
      let mut certified := #[]
      for range in (← r.getObjValAs? (List (List Nat)) "conditionalRanges") do
        let [_, _, serial] := range | throw "invalid positive range"
        positives := positives.push serial
        certified := certified.push serial
      if mode == "conditional" && (← r.getObjValAs? String "sourceKind") == "original" &&
          (← r.getObjValAs? String "status") == "accepted" then groups := groups.push (epoch, certified.toList)
  unless tickets.size == issued.size do throw "unassociated reservation"
  let rows := tickets.toList
  if h : positives.toList.all (fun i => rows[i]?.any deliveredPositive) = true then
    return ⟨session, cap, rows, controls.toList, positives.toList, groups.toList, List.all_eq_true.mp h⟩
  else throw "reported positive is not a delivered equation"

/-- Replay every decoded row against the externally selected original plans
and the actual coupling coordinates, not a second list of observations. -/
public def ClosedLedger.replay (ledger : ClosedLedger) (s : OwnedSession ledger.cap) (path : s.Coordinates) :=
  s.readback ledger.session path ledger.issued

private theorem delivered_trial (e : OwnedEntry) (checked : e.row.check e.request = true)
    (yes : deliveredPositive e.row = true) : e.trial.sample.reply.verdict = .ok true := by
  have same := TicketReadback.checked_members checked
  unfold deliveredPositive at yes
  split at yes
  · rename_i bytes count alloc reply
    rw [same, decide_eq_true_eq] at yes
    have extent : 16 * e.request.opportunity.drawCount = bytes.size := yes
    simp only [OwnedEntry.trial, TicketReadback.trial, alloc, reply, dite_eq_left extent, LocalTrial.sample]
  · contradiction

/-- Every conditional range reported by this terminal ledger comes from
its own charged and retired row, even if a later reservation was refused. -/
public theorem ClosedLedger.reported {ledger : ClosedLedger} {s : OwnedSession ledger.cap}
    {path : s.Coordinates} {back : s.Replay (Owner.start ReservedChunk ledger.session ledger.cap) ledger.issued}
    (_recorded : ledger.replay s path = some back) (claimed : i ∈ ledger.conditionalTickets) :
    ledger.issued.length ≤ ledger.cap ∧
    ∃ e, back.entries[i]? = some e ∧ ledger.issued[i]? = some e.row ∧
      back.owner.issued.toList[i]? = some e.request ∧ e.row.sequence = i ∧ i ∈ back.owner.settled ∧
      e.row.gate.Allows ledger.session e.request ∧
      e.row.aggregate = .reply ⟨.ok true, some (16 * e.request.opportunity.drawCount)⟩ ∧
      (∃ allocation extent, e.row.allocation = .bytes allocation ∧
        e.trial.input = .allocation allocation extent) ∧
      ∃ (full : e.request.opportunity.drawCount = e.request.opportunity.members.length)
        (d : Fin e.request.opportunity.members.length → Zcash.Primitives.RedPallas.DecodedInputs),
        (∀ j : Fin e.request.opportunity.members.length, e.request.opportunity.members[j.val].decode = some (d j)) ∧
        signedMSM e.request.opportunity.members d (fun j => e.trial.sample.raw (Fin.cast full.symm j)) = .identity := by
  have yes := ledger.delivered i claimed
  rw [← back.rowsExact, List.getElem?_map] at yes
  cases found : back.entries[i]? with
  | none => simp [found] at yes
  | some e =>
    simp only [found, Option.map_some, Option.any_some] at yes
    have hit := delivered_trial e (back.checked e (List.mem_of_getElem? found)) yes
    exact ⟨back.length_le, e, rfl, back.reported_range_equation found hit⟩

open Zcash.Experimental.NU8.Parallel (Plan)
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives

/-- A terminal invocation occupies one contiguous segment in issue order.
Do not splice two runs with the same label around an intervening ticket. -/
private def oneSegment (selected : α → Bool) (inside : Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    if selected x then oneSegment selected true xs
    else if inside then !(xs.any selected) else oneSegment selected false xs

private theorem segment_parts {selected : α → Bool} {xs : List α} {inside : Bool}
    (ok : oneSegment selected inside xs = true) :
    ∃ before after, xs = before ++ xs.filter selected ++ after ∧ (inside = true → before = []) := by
  induction xs generalizing inside with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons x xs ih =>
    by_cases keep : selected x = true
    · obtain ⟨before, after, cut, atHead⟩ := ih (inside := true) (by simpa [oneSegment, keep] using ok)
      specialize atHead rfl
      subst before
      exact ⟨[], after, by simpa [List.filter_cons, keep] using congrArg (x :: ·) cut, by simp⟩
    · cases inside with
      | false =>
        obtain ⟨before, after, cut, _⟩ := ih (inside := false) (by simpa [oneSegment, keep] using ok)
        exact ⟨x :: before, after, by simpa [List.filter_cons, keep] using congrArg (x :: ·) cut, by simp⟩
      | true =>
        have empty : xs.filter selected = [] := by
          apply List.filter_eq_nil_iff.mpr
          simpa [oneSegment, keep, List.any_eq_true] using ok
        exact ⟨[], x :: xs, by simp [keep, empty], by simp⟩
/-- The selected original report must be accepted by both the terminal
reader and the typed collector, with exactly the same certified tickets. -/
public structure CheckedGroup (ledger : ClosedLedger) (s : OwnedSession ledger.cap) (path : s.Coordinates)
    (g : Zcash.Experimental.NU8.Parallel.SpendBatch.Group p) (width : Width) (quota : Quota) (c : CollectionContext) where
  back : s.Replay (Owner.start ReservedChunk ledger.session ledger.cap) ledger.issued
  run : OwnedGroupRun g width c back.entries
  replayed : ledger.replay s path = some back
  collected : collect g width .conditional quota c back.entries = some run
  accepted : run.verdict = .ok none
  attributed : (c.invocation, run.certified.map (·.row.sequence)) ∈ ledger.acceptedGroups
  interval : ∃ before after, back.entries = before ++
    (back.entries.filter fun e => e.row.gate.epoch == c.invocation) ++ after

public def ClosedLedger.accept (ledger : ClosedLedger) (s : OwnedSession ledger.cap) (path : s.Coordinates)
    (g : Zcash.Experimental.NU8.Parallel.SpendBatch.Group p) (width : Width) (quota : Quota) (c : CollectionContext) :
    Option (CheckedGroup ledger s path g width quota c) :=
  match seen : ledger.replay s path with
  | none => none
  | some back =>
    match got : collect g width .conditional quota c back.entries with
    | none => none
    | some run =>
      match verdict : run.verdict with
      | .ok none =>
        if reported : (c.invocation, run.certified.map (·.row.sequence)) ∈ ledger.acceptedGroups then
          if single : oneSegment (fun e : OwnedEntry => e.row.gate.epoch == c.invocation) false back.entries then
            some ⟨back, run, seen, got, verdict, reported, by
              obtain ⟨before, after, cut, _⟩ := segment_parts single
              exact ⟨before, after, cut⟩⟩
          else none
        else none
      | _ => none

/-- End-to-end conditional application, with the original, attribution and
entropy/transport law explicit. The bound is over the unconditioned session,
not a posterior guarantee for a particular tape that passed this reader. -/
public theorem ClosedLedger.original_action_error_le {p : Plan} {g : Zcash.Experimental.NU8.Parallel.SpendBatch.Group p} {a : Action} {i : Nat}
    {ledger : ClosedLedger} {s : OwnedSession ledger.cap} {path : s.Coordinates}
    {width : Width} {quota : Quota} {c : CollectionContext}
    {checked : CheckedGroup ledger s path g width quota c}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (_decoded : readClosedLedger raw = .ok ledger)
    (_accepted : ledger.accept s path g width quota c = some checked)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    s.toSession.Trace (checked.back.entries.map OwnedEntry.observation) ∧ ledger.issued.length ≤ ledger.cap ∧
    (c.invocation, checked.run.certified.map (·.row.sequence)) ∈ ledger.acceptedGroups ∧
    s.probability (OwnedActionError g width quota c a) ≤
      (ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) ∧
    (¬ TranscriptBad (checked.back.entries.map OwnedEntry.observation) →
      ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
        RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature) := by
  obtain ⟨⟨_, _, seen, budget, valid⟩, errorBound⟩ :=
    OwnedSession.original_action_error_le source selected checked.replayed checked.collected δnonneg μnonneg law
  exact ⟨seen, budget, checked.attributed, errorBound, valid checked.accepted⟩

/-- Consume the original `Execution` and session error event, not an
independently chosen batch result. Full typed owner equality includes the
prepared candidate, which is not recoverable from public JSON bytes. -/
public theorem ClosedLedger.execution_bound {p : Plan} {g : Zcash.Experimental.NU8.Parallel.SpendBatch.Group p}
    {a : Action} {i : Nat} {ledger : ClosedLedger} {s : OwnedSession ledger.cap} {path : s.Coordinates}
    {width : Width} {quota : Quota} {c : CollectionContext}
    {checked : CheckedGroup ledger s path g width quota c}
    (source : p.Coverage sha q) (selected : g.bundle.actions[i]? = some a)
    (_decoded : readClosedLedger raw = .ok ledger)
    (_accepted : ledger.accept s path g width quota c = some checked)
    (owner : ∀ e ∈ checked.back.entries.filter (fun e => e.row.gate.epoch == c.invocation),
      e.request.opportunity.plan.owner = p.owner)
    (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μtransport) (law : s.Law δ μtransport) :
    let segment := (checked.back.entries.filter fun e => e.row.gate.epoch == c.invocation).map OwnedEntry.observation
    (∃ (r : Execution g width .conditional quota) (work : Run.Accounting Member.canDecode r)
        (before after : List Observation),
      checked.back.entries.map OwnedEntry.observation = before ++ segment ++ after ∧
      r.Observed segment ∧ r.IndividualsMatch Member.individual ∧ r.verdict = .ok none ∧
      work.aggregateCalls ≤ (g.members.length + (width.val - 1)) / width.val ∧
      work.individualMembers.length ≤ min quota.val r.attemptedMembers.length ∧
      work.logicalCoefficientBytes ≤ 16 * r.attemptedMembers.length ∧
      r.attemptedMembers.length ≤ g.members.length) ∧
    (¬ RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature →
        ActionError g width quota a (checked.back.entries.map OwnedEntry.observation)) ∧
    s.toSession.probability (ActionError g width quota a) ≤
      (ledger.cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μtransport) := by
  obtain ⟨projection⟩ := OwnedGroupRun.project checked.collected checked.accepted owner
  obtain ⟨before, after, cut⟩ := checked.interval
  have mapped := congrArg (List.map OwnedEntry.observation) cut
  simp only [List.map_append] at mapped
  refine ⟨⟨projection.execution, projection.accounting, _, _, mapped, projection.observed,
    projection.individuals, projection.accepted, projection.accounting.prefix_cost⟩, ?_,
    Session.original_action_error_le _ source selected δnonneg μnonneg law⟩
  exact projection.actionError cut

end Zcash.Runtime.NU8SpendBatch
