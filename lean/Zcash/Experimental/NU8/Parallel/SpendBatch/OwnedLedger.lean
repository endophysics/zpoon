module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- The issued sequence number is local to one named owner. The transport
maps its opaque handle to this ticket, not the other way around. -/
structure Ticket where
  private mk ::
  session : Nat
  sequence : Nat

/-- Model of the authoritative owner behind the runtime lock. Keeping a
copy of an old Lean value is not a transition of that owner. The process
boundary must abandon this owner on loss; a new one needs a fresh name. -/
structure Owner (Request : Type) (session cap : Nat) where
  private mk ::
  issued : Array Request
  bounded : issued.size ≤ cap
  settled : List Nat
  closed : Bool

namespace Owner

variable {Request : Type} {session cap : Nat}

@[no_expose] def start (Request : Type) (session cap : Nat) : Owner Request session cap :=
  ⟨#[], Nat.zero_le _, [], false⟩

/-- `none` is a deterministic pre-dispatch refusal. A successful answer is
already debited: this transition has no sampler or aggregate argument. -/
@[no_expose] def reserve (state : Owner Request session cap) (ready : Option Request) :
    Option (Ticket × Owner Request session cap) :=
  match ready with
  | none => none
  | some request =>
    if state.closed = false then
      if room : state.issued.size < cap then
        some (⟨session, state.issued.size⟩,
          ⟨state.issued.push request, by simpa using room, state.settled, false⟩)
      else none
    else none

/-- Take the exact frozen request from the ledger, not from an echo. Even
an operational failure (including cancellation) consumes the ticket once.
A failed/foreign echo may be retired by the owner using its own handle. -/
@[no_expose] def retire (state : Owner Request session cap) (ticket : Ticket) :
    Option (Request × Owner Request session cap) :=
  if state.closed = false ∧ ticket.session = session ∧ ticket.sequence ∉ state.settled then
    (state.issued[ticket.sequence]?).map fun request =>
      (request, ⟨state.issued, state.bounded, ticket.sequence :: state.settled, state.closed⟩)
  else none

@[no_expose] def close (state : Owner Request session cap) : Owner Request session cap :=
  { state with closed := true }

@[simp] theorem start_issued (Request : Type) (session cap : Nat) :
    (start Request session cap).issued = #[] := by simp [start]

theorem refused (state : Owner Request session cap) : state.reserve none = none := by simp [reserve]

theorem full (state : Owner Request session cap) (spent : state.issued.size = cap) (request : Request) :
    state.reserve (some request) = none := by
  simp [reserve, spent]

theorem closed_reserve (state : Owner Request session cap) (request : Option Request) :
    state.close.reserve request = none := by cases request <;> simp [reserve, close]

theorem closed_retire (state : Owner Request session cap) (ticket : Ticket) :
    state.close.retire ticket = none := by simp [retire, close]

theorem foreign (state : Owner Request session cap) (ticket : Ticket) (wrong : ticket.session ≠ session) :
    state.retire ticket = none := by simp [retire, wrong]

theorem reserved {state next : Owner Request session cap} {request : Request} {ticket : Ticket}
    (ok : state.reserve (some request) = some (ticket, next)) :
    ticket.session = session ∧ ticket.sequence = state.issued.size ∧
      next.issued = state.issued.push request ∧ next.settled = state.settled ∧
      next.issued[ticket.sequence]? = some request := by
  simp only [reserve] at ok
  split at ok
  · split at ok
    · cases ok
      simp
    · contradiction
  · contradiction

theorem retired {state next : Owner Request session cap} {ticket : Ticket} {request : Request}
    (ok : state.retire ticket = some (request, next)) :
    ticket.session = session ∧ state.issued[ticket.sequence]? = some request ∧
      next.issued = state.issued ∧ next.settled = ticket.sequence :: state.settled := by
  unfold retire at ok
  split at ok
  · rename_i h
    cases found : state.issued[ticket.sequence]? with
    | none => simp [found] at ok
    | some expected =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨h.2.1, rfl, rfl, rfl⟩
  · contradiction

/-- Only these mutations of a live logical owner are permitted. A new
request (revalidation, retry, another parent/generation) always reserves
from its current state. Closing preserves the issued ledger. -/
inductive Step : Owner Request session cap → Owner Request session cap → Prop where
  | issue (ok : state.reserve (some r) = some (ticket, next)) : Step state next
  | finish (ok : state.retire ticket = some (r, next)) : Step state next
  | close : Step state state.close
  | refused (noSlot : state.reserve ready = none) : Step state state

inductive Continues : Owner Request session cap → Owner Request session cap → Prop where
  | same : Continues state state
  | later (past : Continues source state) (step : Step state next) : Continues source next

theorem Step.monotone (step : Step state next) :
    (state.issued.toList <+: next.issued.toList) ∧ (∀ j ∈ state.settled, j ∈ next.settled) := by
  cases step with
  | issue ok =>
    obtain ⟨_, _, ledger, settled, _⟩ := reserved ok
    rw [ledger, settled, Array.toList_push]
    exact ⟨⟨_, rfl⟩, fun _ mem => mem⟩
  | finish ok =>
    obtain ⟨_, _, ledger, settled⟩ := retired ok
    exact ⟨by rw [ledger], fun j mem => by rw [settled]; exact List.mem_cons_of_mem _ mem⟩
  | close => simp [Owner.close]
  | refused => exact ⟨List.prefix_rfl, fun _ mem => mem⟩

theorem Continues.trans (first : Continues source state) (later : Continues state next) :
    Continues source next := by
  induction later with
  | same => exact first
  | later _ step ih => exact .later ih step

theorem Continues.monotone (history : Continues state next) :
    (state.issued.toList <+: next.issued.toList) ∧ (∀ j ∈ state.settled, j ∈ next.settled) := by
  induction history with
  | same => exact ⟨List.prefix_rfl, fun _ mem => mem⟩
  | later _ step ih =>
    exact ⟨ih.1.trans step.monotone.1, fun j mem => step.monotone.2 j (ih.2 j mem)⟩

theorem issue_before_retry {a b c d : Owner Request session cap}
    (first : a.reserve (some x) = some (firstTicket, b)) (between : b.Continues c)
    (second : c.reserve (some y) = some (secondTicket, d)) :
    firstTicket.sequence < secondTicket.sequence := by
  obtain ⟨_, firstSeq, grew, _, _⟩ := reserved first
  rw [firstSeq, (reserved second).2.1]
  have h := between.monotone.1.length_le
  simpa [grew] using h

/-- Cutting off a response, retrying or advancing the original plan cannot
revive any ticket retired before the intervening owner steps. -/
theorem retire_once {state next future : Owner Request session cap} {ticket : Ticket} {request : Request}
    (done : state.retire ticket = some (request, next)) (history : next.Continues future) :
    future.retire ticket = none := by
  have used : ticket.sequence ∈ future.settled :=
    history.monotone.2 _ (by simp [(retired done).2.2.2])
  simp [retire, used]

end Owner

/-- Own the exact typed plan/group/chunk, with the original canonical runtime
request retained for comparison. Its serialization and authenticity are
separate readback obligations at the Python/Lean boundary. -/
inductive Lane where
  | local | compare
  deriving DecidableEq

structure ReservedChunk where
  opportunity : Opportunity
  mode : Mode
  quota : Quota
  lane : Lane
  /-- The owner assigns this per freeze, not per generation or payload.
  Retries of byte-identical groups are separate invocations. -/
  invocation : Nat
  requestBytes : ByteArray
  admitted : opportunity.group.WorkerAdmitted
  funded : mode = .strict → opportunity.group.members.length ≤ quota.val

abbrev BatchOwner (session cap : Nat) := Owner ReservedChunk session cap

def ReservedChunk.range (r : ReservedChunk) : Nat × Nat :=
  (r.opportunity.before.length * r.opportunity.width.val, r.opportunity.members.length)

/-- An admitted roster still cannot issue in underfunded strict mode. The
same release gate leaves conditional fallback quota to the existing `Run`
collector; it is not the aggregate-attempt budget. -/
def ReservedChunk.preflight (s : Opportunity) (mode : Mode) (quota : Quota)
    (lane : Lane) (invocation : Nat) (requestBytes : ByteArray)
    (admitted : s.group.WorkerAdmitted) : Option ReservedChunk :=
  if h : mode = .strict → s.group.members.length ≤ quota.val then
    some ⟨s, mode, quota, lane, invocation, requestBytes, admitted, h⟩
  else none

theorem ReservedChunk.strict_uncharged (state : BatchOwner session cap) (s : Opportunity) (quota : Quota)
    (lane : Lane) (invocation : Nat) (bytes : ByteArray) (admitted : s.group.WorkerAdmitted)
    (short : quota.val < s.group.members.length) :
    state.reserve (ReservedChunk.preflight s .strict quota lane invocation bytes admitted) = none := by
  simp [ReservedChunk.preflight, Nat.not_le.mpr short, Owner.refused]

/-- Snapshot of the runtime's active, entered chunk under the owner lock.
No gate is present for serial requests or a pre-dispatch failure. -/
structure EntryGate where
  session : Nat
  epoch : Nat
  canonicalRequest : ByteArray
  lane : Lane
  range : Nat × Nat
  mode : Mode
  quota : Quota
  width : Width
  deriving DecidableEq

def EntryGate.Allows (gate : EntryGate) (session : Nat) (r : ReservedChunk) : Prop :=
  gate.session = session ∧ gate.epoch = r.invocation ∧ gate.canonicalRequest = r.requestBytes ∧
    gate.lane = r.lane ∧ gate.range = r.range ∧ gate.mode = r.mode ∧ gate.quota = r.quota ∧
    gate.width = r.opportunity.width

instance (gate : EntryGate) (session : Nat) (r : ReservedChunk) : Decidable (gate.Allows session r) := by
  unfold EntryGate.Allows
  infer_instance

/-- The gate must be read and consumed by the authoritative runtime owner
under the same lock as reservation. Comparing merely the source or tip
would allow a stale epoch to launch after revalidation. -/
def Owner.reserveEntered (state : BatchOwner session cap) (gate : Option EntryGate)
    (ready : Option ReservedChunk) : Option (Ticket × BatchOwner session cap) :=
  state.reserve (do
    let allowed ← gate
    let request ← ready
    if allowed.Allows session request then some request else none)

theorem Owner.not_entered (state : BatchOwner session cap) (ready : Option ReservedChunk) :
    state.reserveEntered none ready = none := by simp [reserveEntered, refused]

theorem Owner.wrong_context (state : BatchOwner session cap) (gate : EntryGate) (r : ReservedChunk)
    (wrong : ¬ gate.Allows session r) : state.reserveEntered (some gate) (some r) = none := by
  simp [reserveEntered, wrong, refused]

theorem Owner.entered (state next : BatchOwner session cap) (gate : EntryGate) (r : ReservedChunk)
    (ok : state.reserveEntered (some gate) (some r) = some (ticket, next)) :
    gate.Allows session r ∧ state.reserve (some r) = some (ticket, next) := by
  by_cases allowed : gate.Allows session r
  · exact ⟨allowed, by simpa [reserveEntered, allowed] using ok⟩
  · simp [reserveEntered, allowed, refused] at ok

theorem Owner.start_entered_retired (r : ReservedChunk) (gate : EntryGate)
    (allowed : gate.Allows session r) :
    ∃ (ticket : Ticket) (opened after : BatchOwner session (cap + 1)),
      (Owner.start ReservedChunk session (cap + 1)).reserveEntered (some gate) (some r) =
        some (ticket, opened) ∧ ticket.sequence = 0 ∧ opened.retire ticket = some (r, after) := by
  let opened : BatchOwner session (cap + 1) := ⟨#[r], Nat.succ_le_succ (Nat.zero_le cap), [], false⟩
  let after : BatchOwner session (cap + 1) := { opened with settled := [0] }
  exact ⟨⟨session, 0⟩, opened, after,
    by simp [reserveEntered, reserve, start, opened, allowed],
    rfl, by simp [retire, opened, after]⟩

end Zcash.Experimental.NU8.Parallel.SpendBatch
