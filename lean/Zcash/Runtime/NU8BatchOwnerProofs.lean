module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
public import Zcash.Runtime.NU8BatchOwner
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
    cases entered : s.owner.reserveEntered (some gate) (some r) with
    | none => simp [State.reserve, empty, gateEq, entered] at ok
    | some pair =>
      obtain ⟨ticket,owner⟩ := pair
      obtain ⟨allowed, reserved⟩ := Owner.entered _ _ _ _ entered
      simp [State.reserve, empty, gateEq, entered] at ok
      exact ⟨ticket,owner,gate,rfl,by simp [State.reserve, empty, gateEq, entered],allowed,reserved,ok.symm⟩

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

private theorem LockModel.reserve_issued {h : Handle} (model : LockModel h) {t : Token p}
    (ran : reserve h t r u = .ok (.ok ticket) v) :
    (model.state u).Continues (model.state v) ∧ (model.state v).owner.issued.toList[ticket.sequence]? = some r := by
  obtain ⟨read,written,before,effect,after⟩ := model.live ran (by
    intro state active current
    change state.Step ((state.reserve active r).2.getD state)
    cases change : (state.reserve active r).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.reserve current change)
  rcases effect with ⟨refused,_,_⟩ | ⟨l,active,_,result,rfl⟩
  · cases refused
  cases changed : (read.reserve l r).2 with
  | none =>
    have impossible : read.reserve l r = (.ok ticket, none) := Prod.ext result changed
    simp only [State.reserve, Id.run, pure] at impossible
    split at impossible
    · cases impossible
    · split at impossible <;> cases impossible
  | some next =>
    obtain ⟨issued,_,_,_,ok,_,reserved,shape⟩ := State.reserve_value changed
    have same := Except.ok.inj (result.symm.trans ok)
    subst issued
    obtain ⟨_,_,_,_,slot⟩ := Owner.reserved reserved
    have has : next.owner.issued.toList[ticket.sequence]? = some r := by
      simpa [shape, Array.getElem?_toList] using slot
    change ((read.reserve l r).2.getD read).Continues (model.state v) at after
    rw [changed, Option.getD_some] at after
    exact ⟨(before.later (State.Transition.reserve active changed)).trans after,
      lookup_prefix after.monotone.1 has⟩

private theorem LockModel.deliver_entries {h : Handle} (model : LockModel h) {t : Token p} {r : ReservedChunk}
    {eq : r.opportunity.drawCount = n} {done : Completed r.opportunity r.mode}
    (issued : (model.state u).owner.issued.toList[ticket.sequence]? = some r)
    (ran : withLive h t (.error stale) (fun s live => s.deliver live ticket r left n eq history allocation) u =
      .ok (.ok done) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e, done.answer.entry? = some e → (model.state v).HasEntry e := by
  obtain ⟨read,written,before,effect,after⟩ := model.live ran (by
    intro state active current
    change state.Step ((state.deliver active ticket r left n eq history allocation).2.getD state)
    cases change : state.deliver active ticket r left n eq history allocation with
    | mk result next =>
      cases next with
      | none => exact State.Transition.same
      | some next => exact State.Transition.deliver current change)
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

private theorem LockModel.chunk_entries {h : Handle} (model : LockModel h) {t : Token p} {r : ReservedChunk}
    {done : Completed r.opportunity r.mode}
    (ran : runChunk h t r left history u = .ok (.ok done) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e, done.answer.entry? = some e → (model.state v).HasEntry e := by
  unfold runChunk at ran
  obtain ⟨reserved,a,issue,ran⟩ := returned_bind ran
  cases reserved with
  | error => cases ran
  | ok ticket =>
    obtain ⟨checked,b,check,ran⟩ := returned_bind ran
    cases checked with
    | false => cases ran
    | true =>
      obtain ⟨bytes,c,fill,ran⟩ := returned_bind ran
      obtain ⟨debit,found⟩ := model.reserve_issued issue
      have held := (model.checkpoint_history check).trans (model.entropyFrame fill)
      obtain ⟨settled, entries⟩ := model.deliver_entries (lookup_prefix held.monotone.1 found) ran
      exact ⟨debit.trans (held.trans settled),entries⟩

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

private theorem LockModel.walk_entries {h : Handle} (model : LockModel h) {tok : Token p}
    {g : Parallel.SpendBatch.Group p} {mode : Mode} {admitted : g.WorkerAdmitted} {chunks : List (List Member)}
    {funded : mode = .strict → g.members.length ≤ h.config.quota.val}
    {prior : DrawHistory} {fits : prior.size ≤ before.flatten.length}
    {exact : g.chunks h.config.width = before ++ chunks} {out : Collected g mode chunks}
    (ran : walk h tok g admitted mode invocation funded before chunks exact prior fits history left u =
        .ok (.ok out) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e ∈ out.entries, (model.state v).HasEntry e := by
  induction chunks generalizing before prior history left u with
  | nil =>
    simp only [walk] at ran
    cases ran
    exact ⟨.same, by cases mode <;> simp [Collected.nil, Collected.entries]⟩
  | cons head rest ih =>
    simp only [walk] at ran
    obtain ⟨done,a,chunk,ran⟩ := returned_bind ran
    cases done with
    | error => cases ran
    | ok done =>
      obtain ⟨more,b,restRan,ran⟩ := returned_bind ran
      cases more with
      | error => cases ran
      | ok tail =>
        cases ran
        obtain ⟨first, headEntries⟩ := model.chunk_entries chunk
        obtain ⟨later, tailEntries⟩ := ih restRan
        refine ⟨first.trans later,fun e member => ?_⟩
        rcases Collected.entries_cons _ _ _ member with first | rest
        · exact later.hasEntry (headEntries _ first)
        · exact tailEntries _ rest

private theorem LockModel.collect_entries {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {result : Sum (List Authorization.Shielded.Receipt) (Positive g)}
    (ran : collect h t g mode invocation u = .ok (.ok result) v) :
    (model.state u).Continues (model.state v) ∧
      ∀ positive, result = .inr positive → ∀ e ∈ positive.entries, (model.state v).HasEntry e := by
  unfold collect at ran
  split at ran <;> try cases ran
  split at ran <;> try cases ran
  split at ran <;> try cases ran
  split at ran <;> try cases ran
  split at ran <;> try cases ran
  obtain ⟨out,w,walked,returned⟩ := returned_bind ran
  cases out with
  | error => cases returned
  | ok out =>
    obtain ⟨history,entries⟩ := model.walk_entries walked
    have resultEq := (EST.Out.ok.inj returned).1
    have worldEq := (EST.Out.ok.inj returned).2
    subst v
    refine ⟨history,?_⟩
    rintro positive rfl
    cases mode with
    | strict => cases resultEq
    | conditional =>
      cases out with
      | error => cases resultEq
      | ok slice =>
        have same := Sum.inr.inj (Except.ok.inj resultEq)
        subst positive
        exact entries

private theorem entered_try {body : IO α} {handle : IO.Error → IO α}
    (ran : (try body catch e => handle e) u = .ok out v)
    (noSuccess : ∀ e w, handle e w ≠ .ok out v) : body u = .ok out v := by
  change EST.tryCatch body handle u = .ok out v at ran
  cases first : body u with
  | ok x w => simpa [EST.tryCatch, first] using ran
  | error e w => exact (noSuccess e w (by simpa [EST.tryCatch, first] using ran)).elim

/-- Entries actually returned by the real group collector name the exact
charged requests and finalized rows, including when later work is interleaved
between locks. This conclusion requires no provider/entropy correctness. -/
public theorem LockModel.run_entries {h : Handle} (model : LockModel h) {t : Token p}
    {g : Parallel.SpendBatch.Group p} {pos : Positive g}
    (ran : run h t g u = .ok (.ok (.inr pos)) v) :
    (model.state u).Continues (model.state v) ∧ ∀ e ∈ pos.entries, (model.state v).HasEntry e := by
  unfold run at ran
  obtain ⟨start,a,started,ran⟩ := returned_bind ran
  cases start with
  | error => cases ran
  | ok info =>
    obtain ⟨mode,invocation⟩ := info
    obtain ⟨signal,endTry,observed,returned⟩ := returned_bind ran
    have body := entered_try (handle := fun e => do
      retire h t
      let no ← throw e
      ExceptT.run (pure no)) observed (by
        intro e w handler
        obtain ⟨⟨⟩,_,_,thrown⟩ := returned_bind handler
        cases thrown)
    obtain ⟨checked,b,collected,tail⟩ := returned_bind body
    cases checked with
    | error =>
      obtain ⟨⟨⟩,_,_,rejected⟩ := returned_bind tail
      cases rejected
      cases returned
    | ok result =>
      obtain ⟨settled,c,finished,gave⟩ := returned_bind tail
      cases settled with
      | false =>
        cases gave
        cases returned
      | true =>
        cases gave
        have same : result = .inr pos := Except.ok.inj (EST.Out.ok.inj returned).1
        have world := (EST.Out.ok.inj returned).2
        subst v
        obtain ⟨middle,all⟩ := model.collect_entries collected
        have final := model.finish_history finished
        exact ⟨(model.start_history started).trans (middle.trans final),
          fun e member => final.hasEntry (all _ same e member)⟩

/-- Joining a returned entry to a later actual snapshot takes only a chain
of intervening owner steps, not a row/payload correspondence assumption. -/
public theorem LockModel.entry_at_trace {h : Handle} (model : LockModel h)
    (earlier : (model.state u).HasEntry e) (path : (model.state u).Continues (model.state w))
    (trace : sessionTrace h w = .ok rows v) : rows[e.row.sequence]? = some (e.request,e.row) := by
  obtain ⟨read, reached, eq, _⟩ := model.trace_readback trace
  rw [← eq]
  exact ((path.trans reached).hasEntry earlier).in_trace

end Zcash.Runtime.NU8BatchOwner
