module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8StrictOwner
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
public import Zcash.Runtime.NU8StrictOwner
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

namespace Zcash.Runtime.NU8BatchOwner

open Zcash.Experimental.NU8 Parallel.SpendBatch
open Acceptance (Failure returned_bind)

variable {session cap : Nat} {s next : State session cap} {live : Live} {mode : Mode}

private def State.pending (s : State session cap) : Option Pending := s.live.bind Live.pending

private def RowOwns (session i : Nat) (request : ReservedChunk) (row : TicketReadback) : Prop :=
  row.sequence = i ∧ row.gate.Allows session request ∧ row.members = request.opportunity.members

private def SameHeader (row other : TicketReadback) : Prop :=
  row.sequence = other.sequence ∧ row.gate = other.gate ∧ row.members = other.members

private theorem RowOwns.replace (ok : RowOwns session i r row) (same : SameHeader other row) :
    RowOwns session i r other := ⟨same.1.trans ok.1, same.2.1 ▸ ok.2.1, same.2.2.trans ok.2.2⟩

/-- At most one debit is unfinished. The terminal rows are exactly the settled
prefix, and their immutable headers come from the corresponding issued requests. -/
private structure State.Valid (s : State session cap) : Prop where
  openOwner : s.owner.closed = false
  settled : ∀ i, i ∈ s.owner.settled ↔ i < s.rows.size
  numbered : ∀ i row, s.rows[i]? = some row → ∃ r, s.owner.issued[i]? = some r ∧ RowOwns session i r row
  pending : match s.pending with
    | none => s.owner.issued.size = s.rows.size
    | some p => s.owner.issued.size = s.rows.size + 1 ∧
        p.ticket.sequence = s.rows.size ∧ p.ticket.session = session ∧
        ∃ r, s.owner.issued[p.ticket.sequence]? = some r ∧ RowOwns session p.ticket.sequence r p.row

private theorem State.valid_initial : (State.initial session cap mode).Valid := by
  constructor <;> simp [State.initial, Owner.start, State.pending]

private theorem State.Valid.same (ok : s.Valid) (owner : next.owner = s.owner) (rows : next.rows = s.rows)
    (pending : next.pending = s.pending) : next.Valid := by
  constructor
  · simpa only [owner] using ok.openOwner
  · simpa only [owner, rows] using ok.settled
  · simpa only [owner, rows] using ok.numbered
  · simpa only [owner, rows, pending] using ok.pending

private theorem State.finish_value {pending : Pending} {row : TicketReadback}
    (done : s.finish live pending row = some next) :
    ∃ r owner, s.owner.retire pending.ticket = some (r, owner) ∧
      next = { s with owner, rows := s.rows.push row, live := some { live with pending := none } } := by
  simp only [State.finish, bind, Option.bind_eq_some_iff] at done
  obtain ⟨⟨r, owner⟩, retired, eq⟩ := done
  exact ⟨r, owner, retired, (Option.some.inj eq).symm⟩

private theorem State.finish_ledger {pending : Pending} {row : TicketReadback}
    (done : s.finish live pending row = some next) :
    s.owner.Continues next.owner ∧ next.owner.issued = s.owner.issued ∧ next.rows = s.rows.push row := by
  obtain ⟨_, _, retired, rfl⟩ := finish_value done
  exact ⟨.later .same (.finish retired), (Owner.retired retired).2.2.1, rfl⟩

private theorem State.pending_of (ok : s.Valid) (active : s.live = some live) (pending : live.pending = some p) :
    s.owner.issued.size = s.rows.size + 1 ∧ p.ticket.sequence = s.rows.size ∧ p.ticket.session = session ∧
      ∃ r, s.owner.issued[p.ticket.sequence]? = some r ∧ RowOwns session p.ticket.sequence r p.row := by
  simpa only [State.pending, active, Option.bind_some, pending] using ok.pending

private theorem State.finish_valid {p : Pending} {row : TicketReadback} (ok : s.Valid) (active : s.live = some live)
    (pending : live.pending = some p) (same : SameHeader row p.row) (done : s.finish live p row = some next) :
    next.Valid := by
  obtain ⟨size, seq, _, r, issued, owns⟩ := pending_of ok active pending
  obtain ⟨_, _, retired, rfl⟩ := finish_value done
  obtain ⟨_, _, ledger, settled⟩ := Owner.retired retired
  constructor
  · unfold Owner.retire at retired
    split at retired
    · rename_i usable
      rw [issued] at retired
      cases retired
      exact usable.1
    · contradiction
  · intro i
    simp only [settled, List.mem_cons, ok.settled, seq, Array.size_push]
    omega
  · intro i seen atRow
    rw [Array.getElem?_push] at atRow
    split at atRow
    · rename_i last
      obtain rfl := Option.some.inj atRow
      exact ⟨r, by simpa only [ledger, seq, last] using issued,
        by simpa only [seq, last] using owns.replace same⟩
    · simpa only [ledger] using ok.numbered i seen atRow
  · simpa only [State.pending, Option.bind_some, ledger, Array.size_push] using size

private theorem State.canFinish (ok : s.Valid) (active : s.live = some live)
    (pending : live.pending = some p) (row : TicketReadback) : ∃ next, s.finish live p row = some next := by
  obtain ⟨_, seq, sessionEq, r, issued, _⟩ := pending_of ok active pending
  have fresh : p.ticket.sequence ∉ s.owner.settled := by rw [ok.settled, seq]; exact Nat.lt_irrefl _
  simp [State.finish, Owner.retire, ok.openOwner, sessionEq, fresh, issued]

private def State.lossRow (p : Pending) (cause : TicketLoss) : TicketReadback :=
  { p.row with allocation := .missing cause, aggregate := .missing cause }

private theorem State.retire_ledger {s : State session cap} (c : TicketLoss) :
    s.owner.Continues (s.retire c).owner ∧ (s.retire c).owner.issued = s.owner.issued ∧
      s.rows.toList <+: (s.retire c).rows.toList := by
  unfold State.retire
  cases live : s.live with
  | none => simp [Owner.Continues.same]
  | some l =>
    cases pending : l.pending with
    | none => simp [pending, Owner.Continues.same]
    | some p =>
      cases done : s.finish l p (State.lossRow p c) with
      | none =>
        simp only [State.lossRow] at done
        simp [pending, done, Owner.Continues.same]
      | some next =>
        obtain ⟨steps, issued, rows⟩ := finish_ledger done
        simp only [State.lossRow] at done
        simp only [pending, Option.bind_some, done, Option.getD_some]
        exact ⟨steps,issued,by rw [rows, Array.toList_push]; exact List.prefix_append ..⟩

private theorem State.retire_valid (ok : s.Valid) (c : TicketLoss) : (s.retire c).Valid := by
  cases live : s.live with
  | none =>
    exact ok.same (by simp [State.retire, live]) (by simp [State.retire, live])
      (by simp [State.retire, State.pending, live])
  | some l =>
    cases pending : l.pending with
    | none =>
      exact ok.same (by simp [State.retire, live, pending])
        (by simp [State.retire, live, pending]) (by simp [State.retire, State.pending, live, pending])
    | some p =>
      obtain ⟨next, done⟩ := canFinish ok live pending (State.lossRow p c)
      have valid := finish_valid ok live pending (show SameHeader (State.lossRow p c) p.row from ⟨rfl,rfl,rfl⟩) done
      obtain ⟨_, _, _, shape⟩ := finish_value done
      simp only [State.lossRow] at done
      apply valid.same
      · simp [State.retire, live, pending, done]
      · simp [State.retire, live, pending, done]
      · simp [State.retire, State.pending, live, pending, done, shape]

private theorem Live.atTicket_some {pending : Pending} (ok : live.atTicket ticket = some pending) :
    live.pending = some pending ∧ pending.ticket.sequence = ticket.sequence := by
  cases found : live.pending with
  | none => simp [Live.atTicket, found] at ok
  | some p =>
    by_cases same : p.ticket.sequence = ticket.sequence
    · have eq : p = pending := by simpa [Live.atTicket, found, bind, same] using ok
      subst pending
      exact ⟨rfl, same⟩
    · simp [Live.atTicket, found, bind, same] at ok

private theorem State.reserve_audit_short {s : State session cap} {r : ReservedChunk}
    (empty : live.pending = none) (short : s.auditShort r) :
    s.reserve live r = (.error (lifetimeQuota (r.opportunity.after.length + 1)
      (cap - s.owner.issued.size) s.owner.issued.size), none) := by
  simp only [State.reserve, empty, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, if_pos short]
  rfl

private theorem State.reserve_value {s : State session cap} {r : ReservedChunk}
    (ok : (s.reserve live r).2 = some next) : ∃ ticket owner gate,
      live.pending = none ∧ (s.reserve live r).1 = .ok ticket ∧ gate.Allows session r ∧
      s.owner.reserve (some r) = some (ticket, owner) ∧ next = { s with
        owner := owner
        live := some { live with pending := some ⟨ticket,
          ⟨ticket.sequence, gate, r.opportunity.members, none, none, .missing .notDispatched,
            .missing .notDispatched, .notRun⟩⟩ } } := by
  let gate : EntryGate := ⟨session, r.invocation, r.requestBytes, r.lane, r.range,
    r.mode, r.quota, r.opportunity.width⟩
  have gateEq : (⟨session, r.invocation, r.requestBytes, r.lane, r.range,
    r.mode, r.quota, r.opportunity.width⟩ : EntryGate) = gate := rfl
  cases empty : live.pending with
  | some p => simp [State.reserve, empty] at ok
  | none =>
    by_cases short : s.auditShort r
    · rw [State.reserve_audit_short empty short] at ok
      cases ok
    cases entered : s.owner.reserveEntered (some gate) (some r) with
    | none => simp [State.reserve, empty, short, gateEq, entered] at ok
    | some pair =>
      obtain ⟨ticket,owner⟩ := pair
      obtain ⟨allowed, reserved⟩ := Owner.entered _ _ _ _ entered
      simp [State.reserve, empty, short, gateEq, entered] at ok
      exact ⟨ticket,owner,gate,rfl,by simp [State.reserve, empty, short, gateEq, entered],allowed,reserved,ok.symm⟩

private theorem State.reserve_valid (ok : s.Valid) (active : s.live = some live)
    (done : (s.reserve live r).2 = some next) : next.Valid := by
  obtain ⟨ticket,owner,gate,empty,_,allowed,reserved,rfl⟩ := reserve_value done
  obtain ⟨sessionEq,seq,grew,unchanged,atIssue⟩ := Owner.reserved reserved
  have used : s.owner.issued.size = s.rows.size := by
    simpa only [State.pending, active, Option.bind_some, empty] using ok.pending
  constructor
  · simp only [Owner.reserve, ok.openOwner, ↓reduceIte] at reserved
    split at reserved
    · cases reserved; rfl
    · contradiction
  · simpa only [unchanged] using ok.settled
  · intro i row atRow
    obtain ⟨request,found,owned⟩ := ok.numbered i row atRow
    have bound := (Array.getElem?_eq_some_iff.mp atRow).choose
    have old : i < s.owner.issued.size := by rwa [used]
    exact ⟨request, by rw [grew, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt old)]; exact found, owned⟩
  · simp only [State.pending, Option.bind_some, grew, Array.size_push, used, seq, sessionEq, true_and]
    exact ⟨r, by simpa only [seq, used, grew] using atIssue, ⟨rfl, allowed, rfl⟩⟩

private theorem State.checkpoint_valid (ok : s.Valid) (active : s.live = some live)
    (done : (s.checkpoint live ticket count bytes).2 = some next) : next.Valid := by
  cases atTicket : live.atTicket ticket with
  | none => simp [State.checkpoint, atTicket] at done
  | some p =>
    obtain ⟨pending, _⟩ := Live.atTicket_some atTicket
    simp [State.checkpoint, atTicket] at done
    subst next
    have old := pending_of ok active pending
    exact ⟨ok.openOwner, ok.settled, ok.numbered, old⟩

private theorem State.deliver_value {r : ReservedChunk} {eq : r.opportunity.drawCount = n}
    {result : Except Failure (Completed r.opportunity r.mode)}
    (done : s.deliver live ticket r left n eq history allocation = (result, some next)) :
    ∃ p, live.atTicket ticket = some p ∧ (complete r left n eq history allocation p.row).2 = result ∧
      s.finish live p (complete r left n eq history allocation p.row).1 = some next := by
  cases found : live.atTicket ticket with
  | none => simp [State.deliver, found] at done
  | some p =>
    cases finished : s.finish live p (complete r left n eq history allocation p.row).1 with
    | none => simp [State.deliver, found, finished] at done
    | some after =>
      have same := done
      simp only [State.deliver, Id.run, pure, found, finished, Prod.mk.injEq, Option.some.injEq] at same
      exact ⟨p,rfl,same.1,same.2 ▸ finished⟩

/-- The state-changing cases of the real locked callbacks. Refusals, snapshots
and unmatched handles are identity steps. No transition can replace the owner. -/
private inductive State.Transition : State session cap → State session cap → Prop where
  | same {s : State session cap} : Transition s s
  | begin {s : State session cap} (key : IO.Ref Unit) : Transition s (s.begin key)
  | cancel {s : State session cap} : Transition s (s.retire .cancelled)
  | setMode {s : State session cap} (mode : Option Mode) : Transition s (s.setMode mode)
  | claim {s next : State session cap} (live : s.live = some l) (run : s.claim l = (true, some next)) : Transition s next
  | startGroup {s next : State session cap} (live : s.live = some l)
      (run : (s.startGroup l session').2 = some next) : Transition s next
  | finishGroup {s : State session cap} (live : s.live = some l) : Transition s (s.finishGroup l)
  | reserve {s next : State session cap} (live : s.live = some l)
      (run : (s.reserve l request).2 = some next) : Transition s next
  | checkpoint {s next : State session cap} (live : s.live = some l)
      (run : (s.checkpoint l ticket count history).2 = some next) : Transition s next
  | deliver {s next : State session cap} {r : ReservedChunk} {eq : r.opportunity.drawCount = n}
      {result : Except Failure (Completed r.opportunity r.mode)} (live : s.live = some l)
      (run : s.deliver l ticket r left n eq history allocation = (result, some next)) : Transition s next

public def State.Step (s next : State session cap) : Prop := State.Transition s next

public inductive State.Continues : State session cap → State session cap → Prop where
  | same {s : State session cap} : Continues s s
  | later {before s next : State session cap} (earlier : Continues before s) (step : Step s next) :
      Continues before next

public theorem State.Continues.trans {a b c : State session cap}
    (before : a.Continues b) (after : b.Continues c) : a.Continues c := by
  induction after with
  | same => exact before
  | later _ step ih => exact .later ih step

private theorem State.Step.lifetime {s next : State session cap} (step : s.Step next) :
    s.owner.Continues next.owner ∧ s.rows.toList <+: next.rows.toList := by
  unfold State.Step at step
  cases step with
  | same | finishGroup => exact ⟨.same, List.prefix_rfl⟩
  | begin => exact ⟨(retire_ledger .abandoned).1, (retire_ledger .abandoned).2.2⟩
  | cancel => exact ⟨(retire_ledger .cancelled).1, (retire_ledger .cancelled).2.2⟩
  | setMode mode =>
    unfold State.setMode
    split
    · exact ⟨.same, List.prefix_rfl⟩
    · exact ⟨(retire_ledger .abandoned).1, (retire_ledger .abandoned).2.2⟩
  | claim _ run =>
    unfold State.claim at run
    split at run
    · simp at run
    · obtain rfl := (Option.some.inj (Prod.mk.inj run).2).symm
      exact ⟨.same, List.prefix_rfl⟩
  | startGroup _ run =>
    unfold State.startGroup at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    split at run <;> try contradiction
    obtain rfl := (Option.some.inj run).symm
    exact ⟨.same, List.prefix_rfl⟩
  | reserve _ run =>
    obtain ⟨_,_,_,_,_,_,reserved,rfl⟩ := reserve_value run
    exact ⟨.later .same (.issue reserved), List.prefix_rfl⟩
  | checkpoint _ run =>
    simp only [State.checkpoint, Id.run, pure] at run
    split at run
    · obtain rfl := (Option.some.inj run).symm
      exact ⟨.same, List.prefix_rfl⟩
    · contradiction
  | deliver _ run =>
    obtain ⟨_,_,_,done⟩ := deliver_value run
    obtain ⟨history,_,rows⟩ := finish_ledger done
    refine ⟨history,?_⟩
    rw [rows, Array.toList_push]
    exact List.prefix_append ..

private theorem State.Step.valid (step : s.Step next) (ok : s.Valid) : next.Valid := by
  unfold State.Step at step
  cases step with
  | same => exact ok
  | begin key => exact (retire_valid ok .abandoned).same rfl rfl rfl
  | cancel => exact retire_valid ok .cancelled
  | setMode mode =>
    unfold State.setMode
    split
    · exact ok
    · exact (retire_valid ok .abandoned).same rfl rfl rfl
  | claim live run =>
    unfold State.claim at run
    split at run
    · simp at run
    · rename_i notBusy
      obtain rfl := (Option.some.inj (Prod.mk.inj run).2).symm
      have empty := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr notBusy)).2
      exact ok.same rfl rfl (by simpa only [State.pending, live, Option.bind_none, Option.bind_some] using
        (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp empty)).symm)
  | startGroup live run =>
    unfold State.startGroup at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    split at run <;> try contradiction
    obtain rfl := (Option.some.inj run).symm
    exact ok.same rfl rfl (by simp [State.pending, live])
  | finishGroup live => exact ok.same rfl rfl (by simp [State.finishGroup, State.pending, live])
  | reserve live run => exact reserve_valid ok live run
  | checkpoint live run => exact checkpoint_valid ok live run
  | deliver live run =>
    obtain ⟨_,ticket,_,done⟩ := deliver_value run
    exact finish_valid ok live (Live.atTicket_some ticket).1 (complete_row ..) done

private theorem State.Continues.valid (path : s.Continues next) (ok : s.Valid) : next.Valid := by
  induction path with
  | same => exact ok
  | later _ step ih => exact step.valid ih

public theorem State.Continues.owners {s next : State session cap} (path : s.Continues next) :
    s.owner.Continues next.owner := by
  induction path with
  | same => exact .same
  | later _ step ih => exact ih.trans step.lifetime.1

/-- Both ledgers are append-only, including across mode changes, cancellation,
supersession, retirement, and byte-identical retries. -/
public theorem State.Continues.monotone {s next : State session cap} (path : s.Continues next) :
    s.owner.issued.toList <+: next.owner.issued.toList ∧ s.rows.toList <+: next.rows.toList := by
  refine ⟨path.owners.monotone.1,?_⟩
  induction path with
  | same => exact List.prefix_rfl
  | later _ step ih => exact ih.trans step.lifetime.2

@[expose] public def State.HasEntry (s : State session cap) (e : OwnedEntry) : Prop :=
  s.owner.issued.toList[e.row.sequence]? = some e.request ∧ s.rows.toList[e.row.sequence]? = some e.row

private theorem lookup_prefix {a b : List α} {i : Nat} {x : α} (prefixOf : a <+: b) (found : a[i]? = some x) :
    b[i]? = some x := by
  obtain ⟨tail,rfl⟩ := prefixOf
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
  exact found

/-- A debit is identified by the real ticket and the full frozen request. It
does not require a draw, terminal row, or successful group answer. -/
public structure Charge where
  ticket : Ticket
  request : ReservedChunk

@[expose] public def State.HasCharge (s : State session cap) (charge : Charge) : Prop :=
  charge.ticket.session = session ∧
    s.owner.issued.toList[charge.ticket.sequence]? = some charge.request

public theorem State.Continues.hasCharge {s next : State session cap} (path : s.Continues next)
    (held : s.HasCharge charge) : next.HasCharge charge :=
  ⟨held.1, lookup_prefix path.monotone.1 held.2⟩

/-- Issue order concerns the command's own reservations. Legal concurrent
uses can leave gaps, but cannot reuse an index or overwrite its request. -/
public structure State.Charges (s next : State session cap) (trace : List Charge) : Prop where
  history : s.Continues next
  ordered : trace.Pairwise (fun a b => a.ticket.sequence < b.ticket.sequence)
  lower : ∀ c ∈ trace, s.owner.issued.size ≤ c.ticket.sequence
  issued : ∀ c ∈ trace, next.HasCharge c

public theorem State.Charges.frame {s u v next : State session cap} {trace}
    (own : u.Charges v trace) (before : s.Continues u) (after : v.Continues next) :
    s.Charges next trace :=
  ⟨before.trans (own.history.trans after), own.ordered,
    fun c mem => Nat.le_trans (by simpa using before.monotone.1.length_le) (own.lower c mem),
    fun c mem => after.hasCharge (own.issued c mem)⟩

public theorem State.Charges.empty {s next : State session cap} (history : s.Continues next) :
    s.Charges next [] :=
  ⟨history, .nil, by simp, by simp⟩

public theorem State.Charges.append {s u next : State session cap} {xs ys}
    (first : s.Charges u xs) (rest : u.Charges next ys) : s.Charges next (xs ++ ys) := by
  refine ⟨first.history.trans rest.history, List.pairwise_append.mpr ⟨first.ordered, rest.ordered, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    have lt := (List.getElem?_eq_some_iff.mp (first.issued a ha).2).choose
    exact Nat.lt_of_lt_of_le (by simpa using lt) (rest.lower b hb)
  · intro c mem
    rcases List.mem_append.mp mem with mem | mem
    · exact first.lower c mem
    · exact Nat.le_trans (by simpa using first.history.monotone.1.length_le) (rest.lower c mem)
  · intro c mem
    rcases List.mem_append.mp mem with mem | mem
    · exact rest.history.hasCharge (first.issued c mem)
    · exact rest.issued c mem

public theorem State.Continues.hasEntry {s next : State session cap} (path : s.Continues next)
    (entry : s.HasEntry e) : next.HasEntry e :=
  ⟨lookup_prefix path.monotone.1 entry.1, lookup_prefix path.monotone.2 entry.2⟩

public theorem State.HasEntry.index_lt {s : State session cap} (entry : s.HasEntry e) : e.row.sequence < cap :=
  Nat.lt_of_lt_of_le (by simpa using (List.getElem?_eq_some_iff.mp entry.1).choose) s.owner.bounded

public theorem State.HasEntry.in_trace {s : State session cap} (entry : s.HasEntry e) :
    s.trace[e.row.sequence]? = some (e.request, e.row) := by
  exact List.getElem?_zip_eq_some.mpr entry

public theorem State.Continues.retired_once {s next : State session cap} {before : BatchOwner session cap}
    (path : s.Continues next)
    (done : before.retire ticket = some (request, s.owner)) : next.owner.retire ticket = none :=
  Owner.retire_once done path.owners

private def LiveEffect (s : State session cap) (t : Token p) (stale : α)
    (step : State session cap → Live → Update session cap α) (result : α) (written : State session cap) : Prop :=
  (result = stale ∧ written = s ∧ ∀ l, s.live = some l → l.key ≠ t.key) ∨
    ∃ l, s.live = some l ∧ l.key = t.key ∧ (step s l).1 = result ∧ (step s l).2.getD s = written

/-- Interpretation of the primitives for one actual mutex. At a linearization
point an owner callback from the transition grammar reads the projected state, uses reference identity
(not plan equality), and installs exactly its optional update. Scheduling
before or after the lock can include other legal steps on this owner. An
entropy callback likewise may interleave owner operations; this makes no
distributional assertion about its result. -/
public structure LockModel (h : Handle) where private mk ::
  state : ST.Internal.Void IO.RealWorld → State h.session h.cap
  private rooted : ∀ w, (State.initial h.session h.cap h.config.mode).Continues (state w)
  private atomic : ∀ {α} {step : State h.session h.cap → Update h.session h.cap α} {u v result},
    locked h step u = .ok result v →
      (∀ s : State h.session h.cap, s.Step ((step s).2.getD s)) →
      ∃ read, (state u).Continues read ∧ (step read).1 = result ∧ ((step read).2.getD read).Continues (state v)
  private live : ∀ {α p} {t : Token p} {stale : α}
    {step : State h.session h.cap → Live → Update h.session h.cap α} {u v result},
    withLive h t stale step u = .ok result v →
      (∀ (s : State h.session h.cap) (l : Live), s.live = some l → s.Step ((step s l).2.getD s)) →
      ∃ read written, (state u).Continues read ∧ LiveEffect read t stale step result written ∧
        written.Continues (state v)
  private entropyFrame : ∀ {n u v bytes}, acquire h n u = .ok bytes v → (state u).Continues (state v)
  private freshRefFrame : ∀ {u v key}, (IO.mkRef () : IO (IO.Ref Unit)) u = .ok key v → (state u).Continues (state v)

private theorem LockModel.live_history {h : Handle} (model : LockModel h)
    {t : Token p} {step : State h.session h.cap → Live → Update h.session h.cap α}
    (law : ∀ (s : State h.session h.cap) (l : Live), s.live = some l → s.Step ((step s l).2.getD s))
    (ran : withLive h t refused step u = .ok result v) : (model.state u).Continues (model.state v) := by
  obtain ⟨read, written, before, actual, after⟩ := model.live ran law
  rcases actual with ⟨_,rfl,_⟩ | ⟨l,active,_,_,rfl⟩
  · exact before.trans after
  · exact (before.later (law _ _ active)).trans after

public theorem LockModel.begin_history {h : Handle} (model : LockModel h)
    (ran : begin h p u = .ok token v) : (model.state u).Continues (model.state v) := by
  obtain ⟨key,w,fresh,ran⟩ := returned_bind ran
  obtain ⟨_,before,_,after⟩ := model.atomic ran (fun _ => State.Transition.begin key)
  exact (((model.freshRefFrame fresh).trans before).later (State.Transition.begin key)).trans after

/-- A mode mismatch at live issuance changes neither the outstanding token
nor the lifetime debit ledger. A matching mode uses the ordinary begin step. -/
public theorem LockModel.beginSelected_history {h : Handle} (model : LockModel h)
    (ran : beginSelected h p mode u = .ok result v) : (model.state u).Continues (model.state v) := by
  obtain ⟨key,w,fresh,ran⟩ := returned_bind ran
  have legal (s : State h.session h.cap) : s.Step ((State.beginSelected (p := p) key mode s).2.getD s) := by
    unfold State.beginSelected
    split
    · exact State.Transition.begin key
    · exact State.Transition.same
  obtain ⟨read,before,_,after⟩ := model.atomic ran legal
  exact (((model.freshRefFrame fresh).trans before).later (legal read)).trans after

public theorem LockModel.mode_history {h : Handle} (model : LockModel h) {selected : Option Mode}
    (ran : setMode h selected u = .ok () v) : (model.state u).Continues (model.state v) := by
  obtain ⟨_,before,_,after⟩ := model.atomic ran (fun _ => State.Transition.setMode selected)
  exact (before.later (State.Transition.setMode selected)).trans after

public theorem LockModel.retire_history {h : Handle} (model : LockModel h) {t : Token p}
    (ran : retire h t u = .ok () v) : (model.state u).Continues (model.state v) :=
  model.live_history (step := fun s _ => ((), some (s.retire .cancelled)))
    (fun _ _ _ => State.Transition.cancel) ran

public theorem LockModel.claim_history {h : Handle} (model : LockModel h) {t : Token p}
    (ran : claim h t u = .ok result v) : (model.state u).Continues (model.state v) := by
  apply model.live_history (step := State.claim) _ ran
  intro s l active
  unfold State.claim
  split
  · exact State.Transition.same
  · refine State.Transition.claim active ?_
    simp [State.claim, Option.getD_some, *]

/-- `sessionTrace` reads one prefix under the lock, not two mutable arrays at
different times. The linearization point need not be the IO call's exit. -/
public theorem LockModel.trace_readback {h : Handle} (model : LockModel h)
    (ran : sessionTrace h u = .ok rows v) :
    ∃ read, (model.state u).Continues read ∧ read.trace = rows ∧ read.Continues (model.state v) := by
  obtain ⟨snap,w,captured,returned⟩ := returned_bind ran
  obtain ⟨read,before,eq,after⟩ := model.atomic captured (fun _ => State.Transition.same)
  cases eq
  cases returned
  exact ⟨read,before,rfl,after⟩

private theorem LockModel.start_history {h : Handle} (model : LockModel h) {t : Token p}
    (ran : startGroup h t u = .ok result v) : (model.state u).Continues (model.state v) := by
  apply model.live_history (step := fun s l => s.startGroup l p.owner.session) _ ran
  intro s l active
  cases wrote : (s.startGroup l p.owner.session).2 with
  | none => exact State.Transition.same
  | some next => exact State.Transition.startGroup active wrote

private theorem LockModel.finish_history {h : Handle} (model : LockModel h) {t : Token p}
    (ran : finishGroup h t u = .ok result v) : (model.state u).Continues (model.state v) :=
  model.live_history (step := fun s l => (true, some (s.finishGroup l)))
    (fun _ _ active => State.Transition.finishGroup active) ran

private theorem LockModel.checkpoint_history {h : Handle} (model : LockModel h) {t : Token p}
    (ran : checkpoint h t ticket count history u = .ok result v) : (model.state u).Continues (model.state v) := by
  apply model.live_history (step := fun s l => s.checkpoint l ticket count history) _ ran
  intro s l active
  cases wrote : (s.checkpoint l ticket count history).2 with
  | none => exact State.Transition.same
  | some next => exact State.Transition.checkpoint active wrote

private theorem reserve_step {s : State session cap} {live : Live} (active : s.live = some live) :
    s.Step ((s.reserve live r).2.getD s) := by
  cases wrote : (s.reserve live r).2 with
  | none => exact State.Transition.same
  | some next => exact State.Transition.reserve active wrote

private theorem LockModel.reserve_history {h : Handle} (model : LockModel h) {t : Token p}
    {result : Except Failure Ticket} (ran : reserve h t r u = .ok result v) :
    (model.state u).Continues (model.state v) :=
  model.live_history (fun _ _ active => reserve_step (r := r) active) ran

private theorem LockModel.reserve_charge {h : Handle} (model : LockModel h) {t : Token p}
    (ran : reserve h t r u = .ok (.ok ticket) v) :
    (model.state u).Charges (model.state v) [⟨ticket,r⟩] := by
  obtain ⟨read,written,before,effect,after⟩ := model.live ran (fun _ _ active => reserve_step active)
  rcases effect with ⟨refused,_,_⟩ | ⟨l,active,_,result,rfl⟩
  · cases refused
  cases changed : (read.reserve l r).2 with
  | none =>
    have impossible : read.reserve l r = (.ok ticket, none) := Prod.ext result changed
    simp only [State.reserve, Id.run, pure] at impossible
    repeat' split at impossible <;> try cases impossible
  | some next =>
    obtain ⟨issued,_,_,_,ok,_,reserved,shape⟩ := State.reserve_value changed
    have same := Except.ok.inj (result.symm.trans ok)
    subst issued
    obtain ⟨sessionEq,seq,_,_,slot⟩ := Owner.reserved reserved
    have has : next.HasCharge ⟨ticket,r⟩ :=
      ⟨sessionEq, by simpa [shape, Array.getElem?_toList] using slot⟩
    change ((read.reserve l r).2.getD read).Continues (model.state v) at after
    rw [changed, Option.getD_some] at after
    exact (show read.Charges next [⟨ticket,r⟩] from
      ⟨.later .same (State.Transition.reserve active changed), by simp,
        by intro c mem; obtain rfl := List.mem_singleton.mp mem; exact Nat.le_of_eq seq.symm,
        by intro c mem; obtain rfl := List.mem_singleton.mp mem; exact has⟩).frame before after

private theorem LockModel.no_short_audit_reservation {h : Handle} (model : LockModel h) {t : Token p}
    (short : (model.state u).auditShort r)
    (ran : reserve h t r u = .ok (.ok ticket) v) : False := by
  obtain ⟨read,_,before,effect,_⟩ := model.live ran (fun _ _ active => reserve_step active)
  rcases effect with ⟨refused,_,_⟩ | ⟨l,_,_,result,_⟩
  · cases refused
  obtain ⟨strict,first,underfunded⟩ := short
  have spent : (model.state u).owner.issued.size ≤ read.owner.issued.size := by
    simpa using before.monotone.1.length_le
  have short : read.auditShort r :=
    ⟨strict, first, underfunded.trans_le (Nat.add_le_add_right spent _)⟩
  change (read.reserve l r).1 = .ok ticket at result
  cases pending : l.pending with
  | none => rw [State.reserve_audit_short pending short] at result; cases result
  | some _ => simp [State.reserve, pending] at result

private theorem deliver_step {s : State session cap} {live : Live} {r : ReservedChunk}
    {eq : r.opportunity.drawCount = n} (active : s.live = some live) :
    s.Step ((s.deliver live ticket r left n eq history allocation).2.getD s) := by
  cases run : s.deliver live ticket r left n eq history allocation with
  | mk result next =>
    cases next with
    | none => exact State.Transition.same
    | some next => exact State.Transition.deliver active run

private theorem LockModel.deliver_history {h : Handle} (model : LockModel h) {t : Token p}
    {r : ReservedChunk} {eq : r.opportunity.drawCount = n} {result : Except Failure (Completed r.opportunity r.mode)}
    (ran : withLive h t (.error stale) (fun s live => s.deliver live ticket r left n eq history allocation) u =
      .ok result v) : (model.state u).Continues (model.state v) :=
  model.live_history (fun _ _ active => deliver_step active) ran

private theorem LockModel.deliver_entries {h : Handle} (model : LockModel h) {t : Token p} {r : ReservedChunk}
    {eq : r.opportunity.drawCount = n} {done : Completed r.opportunity r.mode}
    (issued : (model.state u).owner.issued.toList[ticket.sequence]? = some r)
    (ran : withLive h t (.error stale) (fun s live => s.deliver live ticket r left n eq history allocation) u =
      .ok (.ok done) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e, done.answer.entry? = some e → (model.state v).HasEntry e := by
  obtain ⟨read,written,before,effect,after⟩ := model.live ran (fun _ _ active => deliver_step active)
  rcases effect with ⟨refused,_,_⟩ | ⟨l,active,_,result,rfl⟩
  · cases refused
  cases changed : (read.deliver l ticket r left n eq history allocation).2 with
  | none =>
    have impossible : read.deliver l ticket r left n eq history allocation = (.ok done, none) :=
      Prod.ext result changed
    simp only [State.deliver, Id.run, pure] at impossible
    split at impossible
    · split at impossible
      · cases (congrArg Prod.snd impossible)
      · cases (congrArg Prod.fst impossible)
    · cases (congrArg Prod.fst impossible)
  | some next =>
    have exactRun : read.deliver l ticket r left n eq history allocation = (.ok done,some next) :=
      Prod.ext result changed
    obtain ⟨p,atTicket,computed,finished⟩ := State.deliver_value exactRun
    obtain ⟨pending, ticketEq⟩ := Live.atTicket_some atTicket
    have valid := ((model.rooted u).trans before).valid State.valid_initial
    obtain ⟨_,seq,_,_,_,owns⟩ := State.pending_of valid active pending
    obtain ⟨_,sameIssued,rows⟩ := State.finish_ledger finished
    change ((read.deliver l ticket r left n eq history allocation).2.getD read).Continues (model.state v) at after
    rw [changed, Option.getD_some] at after
    refine ⟨(before.later (State.Transition.deliver active exactRun)).trans after,?_⟩
    intro entry present
    obtain ⟨request,row⟩ := complete_positive r left n eq history allocation p.row computed present
    have number : entry.row.sequence = ticket.sequence :=
      (congrArg TicketReadback.sequence row).trans
        ((complete_row r left n eq history allocation p.row).1.trans
          (owns.1.trans ticketEq))
    apply after.hasEntry
    refine ⟨?_,?_⟩
    · rw [number, request, sameIssued]
      exact lookup_prefix before.monotone.1 issued
    · rw [rows, Array.getElem?_toList, number, ← ticketEq, seq, Array.getElem?_push_size, row]

private inductive ChunkTrace (h : Handle) (t : Token p) (r : ReservedChunk)
    (u : ST.Internal.Void IO.RealWorld) : List Charge → Prop where
  | refused (ran : reserve h t r u = .ok (.error e) a) : ChunkTrace h t r u []
  | issued (ran : reserve h t r u = .ok (.ok ticket) a) : ChunkTrace h t r u [⟨ticket,r⟩]

private theorem ChunkTrace.unique (first : ChunkTrace h t r u xs) (second : ChunkTrace h t r u ys) :
    xs = ys := by
  cases first with
  | refused ran =>
    cases second with
    | refused => rfl
    | issued issued => cases (EST.Out.ok.inj (ran.symm.trans issued)).1
  | issued ran =>
    cases second with
    | refused refused => cases (EST.Out.ok.inj (ran.symm.trans refused)).1
    | issued issued =>
      cases Except.ok.inj (EST.Out.ok.inj (ran.symm.trans issued)).1
      rfl

private theorem LockModel.chunk_charges {h : Handle} (model : LockModel h) {t : Token p} {r : ReservedChunk}
    {result : Except Failure (Completed r.opportunity r.mode)}
    (ran : runChunk h t r left history u = .ok result v) :
    ∃ cs, ChunkTrace h t r u cs ∧ (model.state u).Charges (model.state v) cs ∧
      ∀ done, result = .ok done → ∀ e, done.answer.entry? = some e → (model.state v).HasEntry e := by
  unfold runChunk at ran
  obtain ⟨reserved,a,issue,ran⟩ := returned_bind ran
  cases reserved with
  | error =>
    cases ran
    exact ⟨[], .refused issue, .empty (model.reserve_history issue), by simp⟩
  | ok ticket =>
    have debit := model.reserve_charge issue
    obtain ⟨checked,b,check,ran⟩ := returned_bind ran
    have checkpoint := model.checkpoint_history check
    cases checked with
    | false =>
      cases ran
      exact ⟨_, .issued issue, debit.frame .same checkpoint, by simp⟩
    | true =>
      obtain ⟨bytes,c,fill,ran⟩ := returned_bind ran
      have held := checkpoint.trans (model.entropyFrame fill)
      refine ⟨_, .issued issue, debit.frame .same (held.trans (model.deliver_history ran)), ?_⟩
      rintro done rfl
      have found := held.hasCharge (debit.issued ⟨ticket,r⟩ (by simp))
      exact (model.deliver_entries found.2 ran).2

private theorem Collected.entries_cons {g : Parallel.SpendBatch.Group p} {s : Opportunity} {mode : Mode}
    (same : s.plan = p ∧ s.group.position = g.position) (head : ChunkAnswer s mode)
    (tail : Collected g mode chunks) (member : e ∈ (Collected.cons same head tail).entries) :
    head.entry? = some e ∨ e ∈ tail.entries := by
  cases head with
  | audit => simp [Collected.entries] at member
  | fallback => simp [Collected.cons, Collected.entries] at member
  | positive entry sample sameEntry yes agree =>
    cases tail with
    | error => simp [Collected.cons, Collected.entries, Except.map] at member
    | ok rem =>
      simpa [Collected.cons, Collected.entries, ChunkAnswer.entry?, Except.map, Eq.comm] using member

/-- The witness grammar follows the reached chunk IO equations, including
the final refusing chunk. An unentered suffix contributes no reservations. -/
private def walkTrace (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p)
    (admitted : g.WorkerAdmitted) (mode : Mode) (invocation : Nat)
    (funded : mode = .strict → g.members.length ≤ h.config.quota.val)
    (before chunks : List (List Member)) (exact : g.chunks h.config.width = before ++ chunks)
    (prior : DrawHistory) (fits : prior.size ≤ before.flatten.length) (history : ByteArray) (left : Nat)
    (u : ST.Internal.Void IO.RealWorld) (cs : List Charge) : Prop :=
  match chunks with
  | [] => cs = []
  | head :: rest =>
    let s : Opportunity := ⟨p, g, h.config.width, before, head, rest, exact, admitted.withinWorker,
      admitted.admittedKeys, prior, fits⟩
    let r : ReservedChunk := ⟨s, mode, h.config.quota, .local, invocation, ByteArray.empty, admitted, funded⟩
    ∃ answer a first, runChunk h t r left history u = .ok answer a ∧ ChunkTrace h t r u first ∧
      match answer with
      | .error _ => cs = first
      | .ok done =>
        have nextFits : done.next.size ≤ (before ++ [head]).flatten.length := by
          have draws : s.drawCount ≤ head.length := encodingPrefixLength_le head
          simp only [done.grows, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.length_append]
          exact Nat.add_le_add fits draws
        ∃ tail, cs = first ++ tail ∧ walkTrace h t g admitted mode invocation funded
          (before ++ [head]) rest
          (by simpa only [List.append_assoc, List.singleton_append] using exact) done.next nextFits done.bytes
          (left - done.answer.individualCost) a tail

private theorem walkTrace_unique {h : Handle} {tok : Token p} {g : Parallel.SpendBatch.Group p}
    {mode : Mode} {admitted : g.WorkerAdmitted} {chunks : List (List Member)}
    {funded : mode = .strict → g.members.length ≤ h.config.quota.val}
    {prior : DrawHistory} {fits : prior.size ≤ before.flatten.length}
    {exact : g.chunks h.config.width = before ++ chunks}
    (first : walkTrace h tok g admitted mode invocation funded before chunks exact prior fits history left u xs)
    (second : walkTrace h tok g admitted mode invocation funded before chunks exact prior fits history left u ys) :
    xs = ys := by
  induction chunks generalizing before prior history left u xs ys with
  | nil => exact first.trans second.symm
  | cons head rest ih =>
    obtain ⟨a,u₁,as,ran₁,cs₁,tail₁⟩ := first
    obtain ⟨b,u₂,bs,ran₂,cs₂,tail₂⟩ := second
    obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (ran₁.symm.trans ran₂)
    have same := cs₁.unique cs₂
    subst bs
    cases a with
    | error => exact tail₁.trans tail₂.symm
    | ok done =>
      obtain ⟨zs,rfl,tail₁⟩ := tail₁
      obtain ⟨ws,rfl,tail₂⟩ := tail₂
      exact congrArg (as ++ ·) (ih tail₁ tail₂)

private theorem LockModel.walk_charges {h : Handle} (model : LockModel h) {tok : Token p}
    {g : Parallel.SpendBatch.Group p} {mode : Mode} {admitted : g.WorkerAdmitted} {chunks : List (List Member)}
    {funded : mode = .strict → g.members.length ≤ h.config.quota.val}
    {prior : DrawHistory} {fits : prior.size ≤ before.flatten.length}
    {exact : g.chunks h.config.width = before ++ chunks} {result : Except Failure (Collected g mode chunks)}
    (ran : walk h tok g admitted mode invocation funded before chunks exact prior fits history left u =
        .ok result v) :
    ∃ cs, walkTrace h tok g admitted mode invocation funded before chunks exact prior fits history left u cs ∧
      (model.state u).Charges (model.state v) cs ∧
      ∀ out, result = .ok out → ∀ e ∈ out.entries, (model.state v).HasEntry e := by
  induction chunks generalizing before prior history left u v with
  | nil =>
    simp only [walk] at ran
    cases ran
    refine ⟨[], rfl, .empty .same, ?_⟩
    intro out eq
    obtain rfl := Except.ok.inj eq
    cases mode <;> simp [Collected.nil, Collected.entries]
  | cons head rest ih =>
    simp only [walk] at ran
    obtain ⟨done,a,chunk,ran⟩ := returned_bind ran
    obtain ⟨first, seen, firstCharges, headEntries⟩ := model.chunk_charges chunk
    cases done with
    | error =>
      cases ran
      exact ⟨first, ⟨_,_,first,chunk,seen,rfl⟩, firstCharges, by simp⟩
    | ok done =>
      obtain ⟨more,_,restRan,ran⟩ := returned_bind ran
      obtain ⟨tail, tailTrace, tailCharges, tailEntries⟩ := ih restRan
      cases ran
      refine ⟨first ++ tail, ⟨_,a,first,chunk,seen,tail,rfl,tailTrace⟩, firstCharges.append tailCharges, ?_⟩
      cases more with
      | error => simp [Except.map]
      | ok rem =>
        rintro out eq e member
        cases eq
        rcases Collected.entries_cons _ _ _ member with first | rest
        · exact tailCharges.history.hasEntry (headEntries _ rfl _ first)
        · exact tailEntries _ rfl _ rest

private def collectTrace (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p)
    (mode : Mode) (invocation : Nat) (u : ST.Internal.Void IO.RealWorld) (cs : List Charge) : Prop :=
  let enter := g.WorkerAdmitted ∧ (mode = .strict → g.members.length ≤ h.config.quota.val)
  (¬ enter ∧ cs = []) ∨
    (∃ (admitted : g.WorkerAdmitted) (funded : mode = .strict → g.members.length ≤ h.config.quota.val),
      walkTrace h t g admitted mode invocation funded [] (g.chunks h.config.width) rfl
        DrawHistory.empty (Nat.le_refl 0) ByteArray.empty h.config.quota.val u cs)

private theorem collectTrace_unique {h : Handle} {t : Token p} {g : Parallel.SpendBatch.Group p}
    (first : collectTrace h t g mode invocation u xs) (second : collectTrace h t g mode invocation u ys) :
    xs = ys := by
  rcases first with ⟨refused,rfl⟩ | ⟨admitted,funded,first⟩
  · rcases second with ⟨_,rfl⟩ | ⟨admitted,funded,_⟩
    · rfl
    · exact (refused ⟨admitted,funded⟩).elim
  · rcases second with ⟨refused,_⟩ | ⟨_,_,second⟩
    · exact (refused ⟨admitted,funded⟩).elim
    · exact walkTrace_unique first second

private theorem LockModel.collect_charges {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {audit : AuditSpends g → α} {result : Except Failure (α ⊕ Positive g)}
    (ran : collectWithResult h t g audit mode invocation u = .ok result v) :
    ∃ cs, collectTrace h t g mode invocation u cs ∧ (model.state u).Charges (model.state v) cs ∧
      ∀ pos, result = .ok (.inr pos) → ∀ e ∈ pos.entries, (model.state v).HasEntry e := by
  unfold collectWithResult at ran
  split at ran
  case isFalse no =>
    cases ran
    exact ⟨[], .inl ⟨fun ⟨admitted,_⟩ => no admitted.nonempty, rfl⟩, .empty .same, by simp⟩
  split at ran
  case isFalse no =>
    cases ran
    exact ⟨[], .inl ⟨fun ⟨admitted,_⟩ => no admitted.withinWorker, rfl⟩, .empty .same, by simp⟩
  split at ran
  case isFalse no =>
    cases ran
    exact ⟨[], .inl ⟨fun ⟨admitted,_⟩ => no (List.all_eq_true.mpr fun m mem =>
      (NU8SpendBatch.keyAdmitted_iff m).mpr (admitted.admittedKeys m mem)), rfl⟩, .empty .same, by simp⟩
  split at ran
  case isFalse no =>
    cases ran
    exact ⟨[], .inl ⟨fun ⟨admitted,_⟩ => no (List.all_eq_true.mpr fun m mem =>
      decide_eq_true (admitted.signatureSize m mem)), rfl⟩, .empty .same, by simp⟩
  split at ran
  case isFalse no =>
    cases ran
    exact ⟨[], .inl ⟨fun ⟨_,funded⟩ => no funded, rfl⟩, .empty .same, by simp⟩
  obtain ⟨out,_,walked,returned⟩ := returned_bind ran
  obtain ⟨cs, walkedTrace, debits, entries⟩ := model.walk_charges walked
  cases returned
  refine ⟨cs, .inr ⟨_,_,walkedTrace⟩, debits, ?_⟩
  intro pos eq
  cases out with
  | error => cases eq
  | ok out =>
    cases mode with
    | strict => cases eq
    | conditional =>
      cases out with
      | error => cases eq
      | ok slice =>
        cases eq
        exact entries _ rfl

private theorem entered_try {body : IO α} {handle : IO.Error → IO α}
    (ran : (try body catch e => handle e) u = .ok out v)
    (noSuccess : ∀ e w, handle e w ≠ .ok out v) : body u = .ok out v := by
  change EST.tryCatch body handle u = .ok out v at ran
  cases first : body u with
  | ok x w => simpa [EST.tryCatch, first] using ran
  | error e w => exact (noSuccess e w (by simpa [EST.tryCatch, first] using ran)).elim

/-- The exact command-local debit trace: extract only successful reservations
from the actual recursive chunk commands, even on a refusing group return. -/
public def ReachedCharges (h : Handle) (t : Token p) (g : Parallel.SpendBatch.Group p)
    (u : ST.Internal.Void IO.RealWorld) (cs : List Charge) : Prop :=
  (∃ e a, startGroup h t u = .ok (.error e) a ∧ cs = []) ∨
  (∃ mode invocation a, startGroup h t u = .ok (.ok (mode,invocation)) a ∧ collectTrace h t g mode invocation a cs)

public theorem ReachedCharges.unique {h : Handle} {t : Token p} {g : Parallel.SpendBatch.Group p}
    (first : ReachedCharges h t g u xs) (second : ReachedCharges h t g u ys) : xs = ys := by
  rcases first with ⟨e,a,ran,rfl⟩ | ⟨mode,inv,a,ran,rest⟩
  · rcases second with ⟨_,_,_,rfl⟩ | ⟨_,_,_,other,_⟩
    · rfl
    · cases (EST.Out.ok.inj (ran.symm.trans other)).1
  · rcases second with ⟨_,_,other,_⟩ | ⟨mode',inv',a',other,rest'⟩
    · cases (EST.Out.ok.inj (ran.symm.trans other)).1
    · obtain ⟨same,rfl⟩ := EST.Out.ok.inj (ran.symm.trans other)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj same)
      exact collectTrace_unique rest rest'

private theorem LockModel.run_chargesWith {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {audit : AuditSpends g → α} {result : Except Failure (α ⊕ Positive g)}
    (ran : runWith h t (collectWithResult h t g audit) u = .ok result v) :
    ∃ cs, ReachedCharges h t g u cs ∧ (model.state u).Charges (model.state v) cs ∧
      ∀ pos, result = .ok (.inr pos) → ∀ e ∈ pos.entries, (model.state v).HasEntry e := by
  unfold runWith at ran
  obtain ⟨start,a,started,ran⟩ := returned_bind ran
  have before := model.start_history started
  cases start with
  | error e =>
    cases ran
    exact ⟨[], .inl ⟨e,_,started,rfl⟩, .empty before, by simp⟩
  | ok info =>
    obtain ⟨mode,invocation⟩ := info
    obtain ⟨_,_,observed,returned⟩ := returned_bind ran
    have body := entered_try (handle := fun e => do
      retire h t
      let no ← throw e
      ExceptT.run (pure no)) observed (by
        intro e w handler
        obtain ⟨⟨⟩,_,_,thrown⟩ := returned_bind handler
        cases thrown)
    obtain ⟨checked,_,collected,tail⟩ := returned_bind body
    obtain ⟨cs,trace,paid,all⟩ := model.collect_charges collected
    have reached : ReachedCharges h t g u cs := .inr ⟨mode,invocation,a,started,trace⟩
    cases checked with
    | error =>
      obtain ⟨⟨⟩,_,retired,rejected⟩ := returned_bind tail
      cases rejected
      cases returned
      exact ⟨cs,reached,paid.frame before (model.retire_history retired),by simp⟩
    | ok answer =>
      obtain ⟨settled,_,finished,gave⟩ := returned_bind tail
      have final := model.finish_history finished
      cases settled with
      | false =>
        cases gave
        cases returned
        exact ⟨cs,reached,paid.frame before final,by simp⟩
      | true =>
        cases gave
        cases returned
        exact ⟨cs,reached,paid.frame before final,fun pos eq e mem => final.hasEntry (all pos eq e mem)⟩

public theorem LockModel.run_charges {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (List Authorization.Shielded.Receipt ⊕ Positive g)}
    (ran : run h t g u = .ok result v) :
    ∃ cs, ReachedCharges h t g u cs ∧ (model.state u).Charges (model.state v) cs ∧
      ∀ pos, result = .ok (.inr pos) → ∀ e ∈ pos.entries, (model.state v).HasEntry e :=
  model.run_chargesWith (audit := Subtype.val) ran

/-- An audited result retains its exact receipt list; any later proof,
Binding or installation refusal still consumes these actual charges. -/
public theorem LockModel.runChecked_charges {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (CheckedSpends g)}
    (ran : runChecked h t g u = .ok result v) :
    ∃ cs, ReachedCharges h t g u cs ∧ (model.state u).Charges (model.state v) cs ∧
      ∀ pos, result = .ok (.inr pos) → ∀ e ∈ pos.entries, (model.state v).HasEntry e :=
  model.run_chargesWith (audit := id) ran

public theorem LockModel.runChecked_entries {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {pos : Positive g}
    (ran : runChecked h t g u = .ok (.ok (.inr pos)) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e ∈ pos.entries, (model.state v).HasEntry e := by
  obtain ⟨_,_,charges,all⟩ := model.runChecked_charges ran
  exact ⟨charges.history, all pos rfl⟩

private theorem LockModel.walk_underfunded_audit {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {admitted : g.WorkerAdmitted} {chunks : List (List Member)}
    {exact : g.chunks h.config.width = [] ++ chunks}
    {funded : Mode.strict = .strict → g.members.length ≤ h.config.quota.val}
    (short : h.cap < (model.state a).owner.issued.size + chunks.length)
    (walked : walkTrace h t g admitted .strict invocation funded [] chunks exact
      DrawHistory.empty (Nat.le_refl 0) ByteArray.empty h.config.quota.val a cs) :
    cs = [] := by
  cases chunks with
  | nil => exact walked
  | cons head rest =>
    obtain ⟨out,_,_,chunkRan,first,tail⟩ := walked
    cases first with
    | refused failed =>
      -- A refusing first reservation has no continuation to the second chunk.
      unfold runChunk at chunkRan
      obtain ⟨_,_,reserveRan,resultRan⟩ := returned_bind chunkRan
      obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (reserveRan.symm.trans failed)
      cases resultRan
      exact tail
    | issued reserved =>
      exact (model.no_short_audit_reservation ⟨rfl,rfl,short⟩ reserved).elim

/-- Aggregate attempts needed by a complete strict group at this owner's width. -/
public def Handle.auditAttempts (h : Handle) (g : Parallel.SpendBatch.Group p) : Nat :=
  (g.chunks h.config.width).length

private theorem LockModel.underfunded_audit_trace {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} (strict : StrictStart h t u)
    (short : h.cap < (model.state u).owner.issued.size + h.auditAttempts g)
    (trace : ReachedCharges h t g u cs) : cs = [] := by
  rcases trace with ⟨_,_,_,rfl⟩ | ⟨mode,invocation,a,started,collected⟩
  · rfl
  have := strict mode invocation a started
  subst mode
  rcases collected with ⟨_,rfl⟩ | ⟨_,_,walked⟩
  · rfl
  have spent : (model.state u).owner.issued.size ≤ (model.state a).owner.issued.size := by
    simpa using (model.start_history started).monotone.1.length_le
  exact model.walk_underfunded_audit (short.trans_le (Nat.add_le_add_right spent _)) walked

/-- If the live strict owner's remaining budget cannot fund the whole group,
the actual call reaches no debit of its own. The ledger may still advance
through other legal interleavings. -/
public theorem LockModel.run_underfunded_audit {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (List Authorization.Shielded.Receipt ⊕ Positive g)}
    (strict : StrictStart h t u)
    (short : h.cap < (model.state u).owner.issued.size + h.auditAttempts g)
    (ran : run h t g u = .ok result v) :
    ReachedCharges h t g u [] ∧ (model.state u).Charges (model.state v) [] := by
  obtain ⟨cs,trace,paid,_⟩ := model.run_charges ran
  exact (model.underfunded_audit_trace strict short trace) ▸ ⟨trace,paid⟩

/-- The selected local-Action checked entrypoint has the same whole-group
preflight, without any individual or aggregate attempt on a short cap. -/
public theorem LockModel.runChecked_underfunded_audit {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (CheckedSpends g)}
    (strict : StrictStart h t u)
    (short : h.cap < (model.state u).owner.issued.size + h.auditAttempts g)
    (ran : runChecked h t g u = .ok result v) :
    ReachedCharges h t g u [] ∧ (model.state u).Charges (model.state v) [] := by
  obtain ⟨cs,trace,paid,_⟩ := model.runChecked_charges ran
  exact (model.underfunded_audit_trace strict short trace) ▸ ⟨trace,paid⟩

/-- Rejected preflight admission or a short strict signature budget cannot
issue a chunk for this actual checked call. Concurrent owner operations may
still advance the ledger at their own indices. -/
private theorem LockModel.runChecked_preflight {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Except Failure (CheckedSpends g)}
    (preflight : ∀ mode ix w, StartedIn h t u mode ix w →
      ¬ (g.WorkerAdmitted ∧ (mode = .strict → g.members.length ≤ h.config.quota.val)))
    (ran : runChecked h t g u = .ok result v) :
    ReachedCharges h t g u [] ∧ (model.state u).Charges (model.state v) [] := by
  obtain ⟨cs,trace,paid,_⟩ := model.runChecked_charges ran
  have empty : cs = [] := by
    rcases trace with ⟨_,_,_,rfl⟩ | ⟨mode,invocation,_,started,collected⟩
    · rfl
    rcases collected with ⟨_,rfl⟩ | ⟨admitted,funded,_⟩
    · rfl
    · exact (preflight mode invocation _ started ⟨admitted,funded⟩).elim
  exact empty ▸ ⟨trace,paid⟩

/-- Entries actually returned by the real group collector name the exact
charged requests and finalized rows. No provider/entropy correctness is required. -/
public theorem LockModel.run_entries {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {pos : Positive g}
    (ran : run h t g u = .ok (.ok (.inr pos)) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e ∈ pos.entries, (model.state v).HasEntry e := by
  obtain ⟨_,_,charges,all⟩ := model.run_charges ran
  exact ⟨charges.history, all pos rfl⟩

/-- Joining a returned entry to a later actual snapshot takes only a chain
of intervening owner steps, not a row/payload correspondence assumption. -/
public theorem LockModel.entry_at_trace {h : Handle} (model : LockModel h)
    (earlier : (model.state u).HasEntry e) (path : (model.state u).Continues (model.state w))
    (trace : sessionTrace h w = .ok rows v) : rows[e.row.sequence]? = some (e.request,e.row) := by
  obtain ⟨read, reached, eq, _⟩ := model.trace_readback trace
  rw [← eq]
  exact ((path.trans reached).hasEntry earlier).in_trace

end Zcash.Runtime.NU8BatchOwner
