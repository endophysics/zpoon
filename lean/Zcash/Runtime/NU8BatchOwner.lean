module

public import Lean.Data.Json
public import Zcash.Runtime.NU8Report
public import Zcash.Experimental.NU8.Parallel.SpendBatch.Publication
import Std.Sync.Mutex
import Zcash.Runtime.NU8SpendBatch
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.NU8BatchOwner

open Lean Zcash.Experimental.NU8
open Parallel.SpendBatch
open Authorization.Shielded (Receipt)
open Zcash.Runtime.LegacyIdentity (encodeHex)

public structure Options where
  cap : Nat
  width : Width
  quota : Quota
  mode : Mode

public def options : List String → Except String (Option Options × List String)
  | "--spend-batch" :: name :: cap :: width :: quota :: rest => do
    let mode ← match name with
      | "conditional" => pure Mode.conditional
      | "audit" => pure Mode.strict
      | _ => throw "expected conditional or audit after --spend-batch"
    let some cap := cap.toNat? | throw "expected SpendAuth attempt cap"
    unless cap ≤ 1024 do throw "expected SpendAuth attempt cap 0..1024"
    let some width := width.toNat? | throw "expected SpendAuth batch width"
    let some quota := quota.toNat? | throw "expected SpendAuth group quota"
    if fits : 0 < width ∧ width ≤ 16 then
      return (some ⟨cap, ⟨width, fits⟩, ⟨min quota 16, Nat.min_le_right ..⟩, mode⟩, rest)
    else throw "expected SpendAuth batch width 1..16"
  | "--spend-batch" :: _ => .error "expected --spend-batch {conditional|audit} CAP WIDTH QUOTA"
  | args => .ok (none, args)

private structure Pending where
  ticket : Ticket
  row : TicketReadback

private structure Live where
  key : IO.Ref Unit
  busy : Bool := false
  pending : Option Pending := none

public structure State (session cap : Nat) where private mk ::
  owner : BatchOwner session cap
  private mode : Option Mode
  private live : Option Live := none
  private invocation : Nat := 0
  rows : Array TicketReadback := #[]

public def State.initial (session cap : Nat) (mode : Mode) : State session cap :=
  ⟨Owner.start ReservedChunk session cap, some mode, none, 0, #[]⟩

@[expose] public def State.trace (state : State session cap) : List (ReservedChunk × TicketReadback) :=
  state.owner.issued.toList.zip state.rows.toList

public structure Handle where private mk ::
  session : Nat
  private config : Options
  private state : Std.Mutex (State session config.cap)
  private acquire : Nat → IO ByteArray
  private controlled : Bool

public def Handle.cap (h : Handle) : Nat := h.config.cap

/-- The private identity is fresh even when the exact original plan is retried.
The plan index prevents a token for one candidate being used with another's group. -/
public structure Token (_p : Parallel.Plan) where private mk ::
  private key : IO.Ref Unit

private def createWith (session : Nat) (o : Options) (acquire : Nat → IO ByteArray)
    (controlled : Bool) : IO Handle := do
  unless o.cap ≤ 1024 do throw (IO.userError "expected SpendAuth attempt cap 0..1024")
  let state ← Std.Mutex.new (State.initial session o.cap o.mode)
  return ⟨session, o, state, acquire, controlled⟩

public def create (session : Nat) (o : Options) : IO Handle :=
  createWith session o (fun n => IO.getRandomBytes n.toUSize) false

/-- Controlled fault/ordering tests only. No CLI uses this constructor, and its
reports explicitly distinguish the injected source from OS acquisition. -/
public def createForTest (session : Nat) (o : Options) (acquire : Nat → IO ByteArray) : IO Handle :=
  createWith session o acquire true

private def State.finish (state : State session cap) (live : Live) (pending : Pending)
    (row : TicketReadback) : Option (State session cap) := do
  let (_, after) ← state.owner.retire pending.ticket
  return { state with
    owner := after
    rows := state.rows.push row
    live := some { live with pending := none } }

private def State.retire (state : State session cap) (cause : TicketLoss) : State session cap :=
  let settled := state.live.bind fun live => live.pending.bind fun pending =>
    state.finish live pending { pending.row with
      allocation := .missing cause, aggregate := .missing cause }
  { settled.getD state with live := none }

private def Live.matches (live : Live) (t : Token p) : BaseIO Bool := live.key.ptrEq t.key

private def State.begin (state : State session cap) (key : IO.Ref Unit) : State session cap :=
  { state.retire .abandoned with live := some { key } }

private def State.setMode (state : State session cap) (selected : Option Mode) : State session cap :=
  if selected = state.mode then state else { state.retire .abandoned with mode := selected }

private abbrev Update (session cap : Nat) (α : Type) := α × Option (State session cap)

@[inline] private def locked (h : Handle) (step : State h.session h.config.cap → Update h.session h.config.cap α) :
    IO α := h.state.atomically do
  let (result, next) := step (← get)
  if let some after := next then set after
  return result

@[inline] private def withLive (h : Handle) (t : Token p) (stale : α)
    (step : State h.session h.config.cap → Live → Update h.session h.config.cap α) : IO α :=
  h.state.atomically do
    let state ← get
    let some live := state.live | return stale
    unless ← live.matches t do return stale
    let (result, next) := step state live
    if let some after := next then set after
    return result

public def begin (h : Handle) (p : Parallel.Plan) : IO (Token p) := do
  let key ← IO.mkRef ()
  locked h fun state => (⟨key⟩, some (state.begin key))

private def State.beginSelected (key : IO.Ref Unit) (mode : Mode) (state : State session cap) :
    Update session cap (Except Acceptance.Failure (Token p)) :=
  if state.mode = some mode then (.ok ⟨key⟩, some (state.begin key))
  else (.error (.stale "SpendAuth batch mode changed"), none)

/-- The selected mode must still be current when the attempt acquires its
token. Subsequent mode changes retire that token without resetting the ledger. -/
public def beginSelected (h : Handle) (p : Parallel.Plan) (mode : Mode) :
    IO (Except Acceptance.Failure (Token p)) := do
  let key ← IO.mkRef ()
  locked h (State.beginSelected key mode)

public def retire (h : Handle) (t : Token p) : IO Unit :=
  withLive h t () fun state _ => ((), some (state.retire .cancelled))

private def State.claim (state : State session cap) (live : Live) : Update session cap Bool :=
  if live.busy || live.pending.isSome then (false, none)
  else (true, some {state with live := none})

/-- Authorization does not escape its live generation between collection and
the last candidate gate. Claim the still-current, fully settled owner once. -/
public def claim (h : Handle) (t : Token p) : IO Bool := withLive h t false State.claim

public def mode (h : Handle) : IO (Option Mode) := locked h fun state => (state.mode, none)

/-- Disable or change batching without restoring any attempt credit or
upgrading the assurance of previously returned evidence. -/
public def setMode (h : Handle) (selected : Option Mode) : IO Unit :=
  locked h fun state => ((), some (state.setMode selected))

private def stale : Acceptance.Failure := .stale "SpendAuth batch stale generation"

private def State.startGroup (state : State session cap) (live : Live) (planSession : Nat) :
    Update session cap (Except Acceptance.Failure (Mode × Nat)) := Id.run do
  unless planSession = session do return (.error stale, none)
  let some mode := state.mode | return (.error (.unsupported "SpendAuth batching is disabled"), none)
  if live.busy then return (.error (.operational "SpendAuth batch group already running"), none)
  return (.ok (mode, state.invocation),
    some { state with invocation := state.invocation + 1, live := some { live with busy := true } })

private def startGroup (h : Handle) (t : Token p) : IO (Except Acceptance.Failure (Mode × Nat)) :=
  withLive h t (.error stale) fun state live => state.startGroup live p.owner.session

private def State.finishGroup (state : State session cap) (live : Live) : State session cap :=
  { state with live := some { live with busy := false } }

private def finishGroup (h : Handle) (t : Token p) : IO Bool :=
  withLive h t false fun state live => (true, some (state.finishGroup live))

@[expose] public def lifetimeQuota (requested available reached : Nat) : Acceptance.Failure :=
  .quota ⟨.spendAuthLifetime, some requested, some available, some reached⟩

def fallbackQuota (requested available : Nat) : Acceptance.Failure :=
  .quota ⟨.spendAuthFallback, some requested, some available, none⟩

def strictAuditQuota (requested available : Nat) : Acceptance.Failure :=
  .quota ⟨.spendAuthStrictAudit, some requested, some available, none⟩

private abbrev State.auditShort (state : State session cap) (request : ReservedChunk) : Prop :=
  request.mode = .strict ∧ request.opportunity.before.isEmpty ∧
    cap < state.owner.issued.size + (request.opportunity.after.length + 1)

private def State.reserve (state : State session cap) (live : Live) (request : ReservedChunk) :
    Update session cap (Except Acceptance.Failure Ticket) := Id.run do
  if live.pending.isSome then return (.error stale, none)
  -- Budget the entire strict group at its first reservation. Another group
  -- cannot spend from this owner without superseding this busy token.
  if state.auditShort request then
    return (.error (lifetimeQuota (request.opportunity.after.length + 1)
      (cap - state.owner.issued.size) state.owner.issued.size), none)
  let gate : EntryGate := ⟨session, request.invocation, request.requestBytes, request.lane,
    request.range, request.mode, request.quota, request.opportunity.width⟩
  let some (ticket, owner) := state.owner.reserveEntered (some gate) (some request)
    | return (.error (lifetimeQuota 1 (cap - state.owner.issued.size) state.owner.issued.size), none)
  let row : TicketReadback := ⟨ticket.sequence, gate, request.opportunity.members, none, none,
    .missing .notDispatched, .missing .notDispatched, .notRun⟩
  return (.ok ticket, some { state with owner, live := some { live with pending := some ⟨ticket, row⟩ } })

private def reserve (h : Handle) (t : Token p) (request : ReservedChunk) :
    IO (Except Acceptance.Failure Ticket) :=
  withLive h t (.error stale) fun state live => state.reserve live request

private def Live.atTicket (live : Live) (ticket : Ticket) : Option Pending := do
  let pending ← live.pending
  if pending.ticket.sequence = ticket.sequence then some pending else none

private def State.checkpoint (state : State session cap) (live : Live) (ticket : Ticket)
    (count : Nat) (history : ByteArray) : Update session cap Bool := Id.run do
  let some pending := live.atTicket ticket | return (false, none)
  let row := { pending.row with «prefix» := some count, history := some history }
  let live := { live with pending := some { pending with row } }
  return (true, some { state with live := some live })

private def checkpoint (h : Handle) (t : Token p) (ticket : Ticket) (count : Nat) (history : ByteArray) : IO Bool :=
  withLive h t false fun state live => state.checkpoint live ticket count history

private def samplerError : SamplerAbort → Acceptance.Failure
  | .fillFailure => .operational "SpendAuth batch entropy fill"
  | .drawCheck => .operational "SpendAuth batch coefficient screening"
  | .unavailable => .operational "SpendAuth batch local equation unavailable"
  | _ => .operational "SpendAuth batch local equation transport"

private def exactOps : Operations := ⟨.available, .exact⟩

private inductive ChunkAnswer (s : Opportunity) : Mode → Type where
  | audit (rs : List Receipt) (exact : rs = serialReceipts Member.individual s.members) : ChunkAnswer s .strict
  | positive (e : OwnedEntry) (sample : NativeSample s)
      (exact : e.observation = ⟨s, sample⟩) (yes : sample.reply.verdict = .ok true)
      (matching : sample.Matches) : ChunkAnswer s .conditional
  | fallback (firstRejected : Nat) : ChunkAnswer s .conditional

private def ChunkAnswer.individualCost {s : Opportunity} {mode : Mode} : ChunkAnswer s mode → Nat
  | .positive .. => 0
  | .audit .. | .fallback .. => s.members.length

private def ChunkAnswer.entry? {mode : Mode} : ChunkAnswer s mode → Option OwnedEntry
  | .positive e .. => some e
  | .audit .. | .fallback .. => none

private theorem ChunkAnswer.entry?_cast {mode mode' : Mode} (h : mode = mode') (a : ChunkAnswer s mode) :
    (h ▸ a : ChunkAnswer s mode').entry? = a.entry? := by
  cases h
  rfl

private structure Completed (s : Opportunity) (mode : Mode) where
  answer : ChunkAnswer s mode
  next : DrawHistory
  grows : next.size = s.prior.size + s.drawCount
  bytes : ByteArray

private def complete (r : ReservedChunk) (left : Nat) (count : Nat)
    (countExact : r.opportunity.drawCount = count) (history : ByteArray)
    (allocation : Except Unit ByteArray) (row : TicketReadback) :
    TicketReadback × Except Acceptance.Failure (Completed r.opportunity r.mode) := Id.run do
  let s := r.opportunity
  let .ok bytes := allocation | return ({ row with allocation := .fillFailure }, .error (samplerError .fillFailure))
  if size : 16 * count = bytes.size then
    let raw := localDraws bytes count size
    let reply := evaluateLocalCore s.members count s.prior raw exactOps
    let row := { row with allocation := .bytes bytes, aggregate := .reply reply }
    let sample : NativeSample s := ⟨fun i => raw (Fin.cast countExact i), exactOps, reply, s.site⟩
    have extent : 16 * r.opportunity.drawCount = bytes.size := by rw [countExact]; exact size
    have agrees : sample.Matches := by
      cases countExact
      exact s.evaluateLocal_matches raw exactOps
    match found : reply.verdict with
    | .error cause => return (row, .error (samplerError cause))
    | .ok ok =>
      have completedVerdict : (s.evaluate sample.raw sample.operations).verdict = .ok ok := agrees.2 ▸ found
      let next := s.prior.append sample.raw (s.completed completedVerdict).1
      let allBytes := history ++ bytes
      match hmode : r.mode with
      | .strict =>
        let rs := serialReceipts Member.individual s.members
        return ({ row with individual := .reply (rs.map Receipt.accepted) },
          .ok ⟨hmode.symm ▸ ChunkAnswer.audit rs rfl, next, rfl, allBytes⟩)
      | .conditional =>
        if yes : ok = true then
          let e : OwnedEntry := ⟨r, row, sample.raw⟩
          have exactRead : e.observation = ⟨s, sample⟩ := by
            simp only [e, row, OwnedEntry.observation, OwnedEntry.trial, TicketReadback.trial,
              dite_eq_left extent, LocalTrial.sample, LocalInput.raw, LocalInput.operations]
            cases countExact
            rfl
          return (row, .ok ⟨hmode.symm ▸ ChunkAnswer.positive e sample exactRead
            (found.trans (congrArg Except.ok yes)) agrees, next, rfl, allBytes⟩)
        else if left < s.members.length then
          return (row, .error (fallbackQuota s.members.length left))
        else
          let rs := serialReceipts Member.individual s.members
          have notAll : s.members.all Member.individual ≠ true := by
            intro valid
            have all : s.evaluate sample.raw exactOps = _ :=
              s.all_valid_positive sample.raw (s.completed completedVerdict).1 valid
            have same : (s.evaluate sample.raw exactOps).verdict = .ok ok := completedVerdict
            rw [all] at same
            exact yes (Except.ok.inj same).symm
          let row := { row with individual := .reply (rs.map Receipt.accepted) }
          match first : firstRejected rs with
          | some i => return (row, .ok ⟨hmode.symm ▸ ChunkAnswer.fallback i, next, rfl, allBytes⟩)
          | none => (notAll ((firstRejected_none Member.individual _).mp first)).elim
  else
    let loss := TicketLoss.transport s!"allocation length {bytes.size}"
    return ({ row with allocation := .missing loss, aggregate := .missing loss },
      .error (.operational "SpendAuth batch entropy allocation size"))

private theorem complete_row (r : ReservedChunk) (left count : Nat)
    (countExact : r.opportunity.drawCount = count) (history : ByteArray)
    (allocation : Except Unit ByteArray) (row : TicketReadback) :
    let out := (complete r left count countExact history allocation row).1
    out.sequence = row.sequence ∧ out.gate = row.gate ∧ out.members = row.members := by
  simp only [complete, Id.run]
  repeat' first | exact ⟨rfl, rfl, rfl⟩ | contradiction | split

private theorem complete_positive (r : ReservedChunk) (left count : Nat)
    (countExact : r.opportunity.drawCount = count) (history : ByteArray)
    (allocation : Except Unit ByteArray) (row : TicketReadback)
    {done : Completed r.opportunity r.mode} {e : OwnedEntry}
    (returned : (complete r left count countExact history allocation row).2 = .ok done)
    (entry : done.answer.entry? = some e) :
    e.request = r ∧ e.row = (complete r left count countExact history allocation row).1 := by
  revert returned
  simp only [complete, Id.run]
  repeat' first
    | (intro h; contradiction)
    | (intro h; injection h with same; subst done
       change (Eq.ndrec _ _ : ChunkAnswer r.opportunity r.mode).entry? = some e at entry
       rw [ChunkAnswer.entry?_cast] at entry
       first | contradiction
             | (injection entry with same; subst e; exact ⟨rfl, rfl⟩))
    | split

private def State.deliver (state : State session cap) (live : Live) (ticket : Ticket)
    (r : ReservedChunk) (left : Nat) (count : Nat) (exact : r.opportunity.drawCount = count)
    (history : ByteArray) (allocation : Except Unit ByteArray) :
    Update session cap (Except Acceptance.Failure (Completed r.opportunity r.mode)) := Id.run do
  let some pending := live.atTicket ticket | return (.error stale, none)
  let (row, outcome) := complete r left count exact history allocation pending.row
  let some after := state.finish live pending row | return (.error stale, none)
  return (outcome, some after)

private def acquire (h : Handle) (n : Nat) : IO (Except Unit ByteArray) :=
  if n = 0 then pure (.ok ByteArray.empty) else do
    try pure (.ok (← h.acquire (16 * n))) catch _ => pure (.error ())

private def runChunk (h : Handle) (t : Token p) (r : ReservedChunk) (left : Nat)
    (history : ByteArray) : IO (Except Acceptance.Failure (Completed r.opportunity r.mode)) := do
  match ← reserve h t r with
  | .error e => return .error e
  | .ok ticket =>
    -- No signature prefix evaluation or entropy acquisition before the debit.
    let n := r.opportunity.drawCount
    unless ← checkpoint h t ticket n history do return .error stale
    let allocation ← acquire h n
    -- Only bounded local work runs under the lock. A late fill cannot
    -- substitute either another generation or another reserved ticket.
    withLive h t (.error stale) fun state live => state.deliver live ticket r left n rfl history allocation

private structure PositiveSlice (g : Parallel.SpendBatch.Group p) (chunks : List (List Member)) where
  observations : List Observation
  ordered : observations.flatMap (fun o => o.opportunity.members) = chunks.flatten
  bound : ∀ o ∈ observations, o.opportunity.plan = p ∧ o.opportunity.group.position = g.position
  positive : ∀ o ∈ observations, o.sample.reply.verdict = .ok true
  matching : ∀ o ∈ observations, o.sample.Matches
  entries : List OwnedEntry
  entriesExact : entries.map OwnedEntry.observation = observations

/-- An individual rejection in conditional mode is a completed decision, not
a refusal to collect. It is returned only after every chunk has completed. -/
private def Collected (g : Parallel.SpendBatch.Group p) (mode : Mode) (chunks : List (List Member)) : Type :=
  match mode with
  | .strict => { rs : List Receipt // rs = serialReceipts Member.individual chunks.flatten }
  | .conditional => Except Nat (PositiveSlice g chunks)

private def Collected.entries : {mode : Mode} → Collected g mode chunks → List OwnedEntry
  | .strict, _ | .conditional, .error _ => []
  | .conditional, .ok r => r.entries

private def Collected.nil (g : Parallel.SpendBatch.Group p) (mode : Mode) : Collected g mode [] := match mode with
  | .strict => ⟨[], rfl⟩
  | .conditional => .ok ⟨[], rfl, by simp, by simp, by simp, [], rfl⟩

private def Collected.cons {g : Parallel.SpendBatch.Group p} {s : Opportunity} {mode : Mode}
    (same : s.plan = p ∧ s.group.position = g.position)
    (head : ChunkAnswer s mode) (tail : Collected g mode chunks) : Collected g mode (s.members :: chunks) :=
  match head with
  | .audit rs exactReceipts =>
    ⟨rs ++ tail.val, by simp [List.flatten_cons, serialReceipts, exactReceipts, tail.property]⟩
  | .fallback i => .error i
  | .positive e sample exactEntry yes agree =>
    (show Except Nat _ from tail).map fun rest =>
      { observations := ⟨s, sample⟩ :: rest.observations
        ordered := by simp [rest.ordered]
        bound := by
          intro o member
          rcases List.mem_cons.mp member with rfl | later
          · exact same
          · exact rest.bound o later
        positive := by
          intro o member
          rcases List.mem_cons.mp member with rfl | later
          · exact yes
          · exact rest.positive o later
        matching := by
          intro o member
          rcases List.mem_cons.mp member with rfl | later
          · exact agree
          · exact rest.matching o later
        entries := e :: rest.entries
        entriesExact := by simp [exactEntry, rest.entriesExact] }

private def walk (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p) (admitted : g.WorkerAdmitted)
    (mode : Mode) (invocation : Nat) (funded : mode = .strict → g.members.length ≤ h.config.quota.val)
    (before chunks : List (List Member)) (exact : g.chunks h.config.width = before ++ chunks)
    (prior : DrawHistory) (fits : prior.size ≤ before.flatten.length) (history : ByteArray) (left : Nat) :
    IO (Except Acceptance.Failure (Collected g mode chunks)) :=
  match chunks with
  | [] => pure (.ok (Collected.nil g mode))
  | head :: rest => do
    let s : Opportunity := ⟨p, g, h.config.width, before, head, rest, exact, admitted.withinWorker,
      admitted.admittedKeys, prior, fits⟩
    -- This lane has no wire request. Full typed ownership lives in `s`.
    let r : ReservedChunk := ⟨s, mode, h.config.quota, .local, invocation, ByteArray.empty, admitted, funded⟩
    match ← runChunk h t r left history with
    | .error e => return .error e
    | .ok done =>
      have nextFits : done.next.size ≤ (before ++ [head]).flatten.length := by
        have draws : s.drawCount ≤ head.length := encodingPrefixLength_le head
        simp only [done.grows, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.length_append]
        exact Nat.add_le_add fits draws
      let more ← walk h t g admitted mode invocation funded (before ++ [head]) rest
        (by simpa only [List.append_assoc, List.singleton_append] using exact) done.next nextFits done.bytes
        (left - done.answer.individualCost)
      -- A later operational refusal takes precedence over any collected rejection.
      return more.map (Collected.cons ⟨rfl, rfl⟩ done.answer)

public abbrev AuditSpends (g : Parallel.SpendBatch.Group p) :=
  {rs : List Receipt // rs = serialReceipts Member.individual g.members}

public abbrev CheckedSpends (g : Parallel.SpendBatch.Group p) := Sum (AuditSpends g) (Positive g)

private def Collected.result (g : Parallel.SpendBatch.Group p) (width : Width) (audit : AuditSpends g → α) :
    (mode : Mode) → Collected g mode (g.chunks width) → Except Acceptance.Failure (Sum α (Positive g))
  | .strict, rs => .ok (.inl (audit ⟨rs.val,rs.property.trans (congrArg (serialReceipts Member.individual)
      (partition_exact width g.members))⟩))
  | .conditional, .error i => .error (.rejected (.actionSpend g.occurrence .ironwood i))
  | .conditional, .ok r => .ok (.inr ⟨r.observations,
      r.ordered.trans (partition_exact width g.members), r.bound, r.positive, r.matching, r.entries, r.entriesExact⟩)

private def collectWithResult (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p)
    (audit : AuditSpends g → α) (mode : Mode) (invocation : Nat) :
    IO (Except Acceptance.Failure (Sum α (Positive g))) := do
  let members := g.members
  if nonempty : 0 < members.length then
    if within : members.length ≤ 16 then
      if keys : members.all NU8SpendBatch.keyAdmitted = true then
        if sizes : members.all (fun m => decide (m.signature.size = 64)) = true then
          if funded : mode = .strict → members.length ≤ h.config.quota.val then
            let admitted : g.WorkerAdmitted := ⟨nonempty, within,
              fun m mem => (NU8SpendBatch.keyAdmitted_iff m).mp (List.all_eq_true.mp keys m mem),
              fun m mem => of_decide_eq_true (List.all_eq_true.mp sizes m mem)⟩
            let out ← walk h t g admitted mode invocation funded [] (g.chunks h.config.width) rfl
              DrawHistory.empty (Nat.le_refl 0) ByteArray.empty h.config.quota.val
            return out.bind (Collected.result g h.config.width audit mode)
          else return .error (strictAuditQuota members.length h.config.quota.val)
        else return .error (.provider "SpendAuth batch signature size")
      else return .error (.rejected (.actionKey g.occurrence .ironwood))
    else return .error (.unsupported "SpendAuth batch group size")
  else return .error (.unsupported "SpendAuth batch group size")

private def collect (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p) :
    Mode → Nat → IO (Except Acceptance.Failure (Sum (List Receipt) (Positive g))) :=
  collectWithResult h t g Subtype.val

private def runWith (h : Handle) (t : Token p)
    (collectGroup : Mode → Nat → IO (Except Acceptance.Failure α)) : IO (Except Acceptance.Failure α) := do
  match ← startGroup h t with
  | .error e => return .error e
  | .ok (selected, invocation) =>
    try
      match ← collectGroup selected invocation with
      | .error e =>
        retire h t
        return .error e
      | .ok result =>
        if ← finishGroup h t then return .ok result else return .error stale
    catch e =>
      retire h t
      throw e

public def run (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p) :
    IO (Except Acceptance.Failure (Sum (List Receipt) (Positive g))) :=
  runWith h t (collect h t g)

/-- Expose the exact ordered outcomes already obtained by the live audit,
without rerunning individual verification or changing the owner's debits. -/
public def runChecked (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p) :
    IO (Except Acceptance.Failure (CheckedSpends g)) :=
  runWith h t (collectWithResult h t g id)

/-- Terminal rows in issue order. An in-flight reservation is already charged
but has no terminal row until it completes or is retired. -/
public def sessionRows (h : Handle) : IO (List TicketReadback) := do
  let rows ← h.state.atomically do return (← get).rows
  return rows.toList

/-- A single snapshot of the terminal readback and the actual typed issued
requests. No reconstructed wire roster is used for ownership. -/
public def sessionTrace (h : Handle) : IO (List (ReservedChunk × TicketReadback)) := do
  let state ← locked h fun state => (state, none)
  return state.trace

private def modeName : Option Mode → String
  | none => "serial"
  | some .strict => "audit"
  | some .conditional => "conditional"

private def abortName : SamplerAbort → String
  | .unavailable => "unavailable"
  | .transport => "transport"
  | .fillFailure => "fillFailure"
  | .drawCheck => "drawCheck"
  | .underread => "underread"
  | .overread => "overread"
  | .wrongCall => "wrongCall"

private def lossName : TicketLoss → String
  | .timeout => "timeout"
  | .cancelled => "cancelled"
  | .abandoned => "abandoned"
  | .notDispatched => "notDispatched"
  | .transport _ => "transport"

open Zcash.Runtime.Report (Document array object value json hex)

private def rowDocument (r : ReservedChunk) (row : TicketReadback) : Document :=
  let (aggregate, randomBytes, abort, loss) := match row.aggregate with
    | .reply ⟨.ok bit, bytes⟩ => (some bit, bytes, none, none)
    | .reply ⟨.error e, bytes⟩ => (none, bytes, some (abortName e), none)
    | .missing e | .discarded _ e =>
      let abort := match row.allocation with
        | .fillFailure => "fillFailure"
        | .unavailable => "unavailable"
        | _ => lossName e
      (none, none, some abort, some (match e with | .transport reason => reason | _ => lossName e))
  let allocation := match row.allocation with | .bytes bs => hex bs | _ => json .null
  let individual := match row.individual with
    | .reply values => array fun emit => do for accepted in values do emit (value accepted)
    | _ => json .null
  object [
    ("sequence",value row.sequence),("generation",value r.opportunity.plan.owner.generation),
    ("mode",value (modeName (some r.mode))),("invocation",value r.invocation),
    ("group",value r.opportunity.group.position),("chunk",value r.opportunity.before.length),
    ("members",array fun emit => do for member in row.members do emit (value member.index)),
    ("prefix",value row.prefix),("history",row.history.elim (json .null) hex),("allocation",allocation),
    ("randomBytes",value randomBytes),("aggregate",value aggregate),("abort",value abort),
    ("loss",value loss),("individual",individual)]

/-- Snapshot the independent ticket ledger at the command completion boundary.
Issued rows, including refused/cancelled attempts, are never diagnostic-truncated. -/
public def reportDocument (h : Handle) : IO Document := do
  let state ← h.state.atomically get
  let rows := state.rows
  let mut aggregateCalls := 0
  let mut individualCalls := 0
  let mut logicalCoefficientBytes := 0
  for row in rows do
    match row.aggregate with
    | .missing _ => pure ()
    | .reply _ | .discarded .. => aggregateCalls := aggregateCalls + 1
    if let .reply values := row.individual then individualCalls := individualCalls + values.length
    logicalCoefficientBytes := logicalCoefficientBytes + 16 * row.prefix.getD 0
  return object [
    ("session",value h.session),("mode",value (modeName state.mode)),
    ("entropy",value (if h.controlled then "controlled" else "os-after-freeze")),
    ("cap",value h.config.cap),("width",value h.config.width.val),("quota",value h.config.quota.val),
    ("attempts",value state.owner.issued.size),("pending",value (state.owner.issued.size - rows.size)),
    ("aggregateCalls",value aggregateCalls),("individualCalls",value individualCalls),
    ("logicalCoefficientBytes",value logicalCoefficientBytes),("rows",array fun emit => do
      let mut i := 0
      for row in rows do
        if let some request := state.owner.issued[i]? then emit (rowDocument request row)
        i := i + 1)]

public def report (h : Handle) : IO Json := do
  Report.collect (← reportDocument h)

end Zcash.Runtime.NU8BatchOwner
