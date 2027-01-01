module

public import Zcash.Runtime.NU8SelectionSession
import all Zcash.Runtime.NU8SelectionSessionWire
import all Zcash.Runtime.NU8CapacityCharged
import all Zcash.Runtime.NU8LocalBatchOwnerSupply
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8FailedCharges
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Selection.LiveBook (CompleteCall PublishCall)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication

/-- The accounting index is the one read by the allocated owner. At an
exterior effect the owner may continue, but no new reservation is hidden
in reference reads, report delivery or spool disposal. -/
structure SelectorOwnerGap (d : Deployment) (s t : World) : Prop where
  continuation : OwnerContinues d s t
  noReservation : (d.lock.state t).owner.issued.size = (d.lock.state s).owner.issued.size

theorem SelectorOwnerGap.extend {d m root action old memo book xs origin s t trace}
    (gap : SelectorOwnerGap d s t) (prior : RecordedPrefix d m root action old memo book xs origin s trace) :
    RecordedPrefix d m root action old memo book xs origin t trace :=
  .interleave prior gap.continuation gap.noReservation

/-- Narrow owner obligations, restricted to the exact reached delta:
ordinary effects are passive, an entered validator supplies its wire
frame, and its actual successful return is inspected for retirement. -/
structure SelectorDeltaOwner (d : Deployment) (m : Meaning) (e : Endpoint) (book next : Book) (s t : World) where
  providers : e.providers = d.providers
  log : IO.Ref (Array Json)
  mode : ∀ {handle mode}, NU8BatchOwner.setMode handle mode s = .ok () t →
    next = attempted book → handle = d.handle
  complete : ∀ key x budget (result : Book × Chain.Historical.Selection.Status), next = result.1 →
    completeM (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book) book key x s = .ok result t →
    RecordedCompleteFrame d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book key x s ∧
      ∀ call a w (hit : CompleteCall (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book)
        book key x s t call a w),
        RecordedCallEvidence d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book m call a w hit.returns
  publish : ∀ key budget (result : Result), next = result.book →
    publishM (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book) book key s = .ok result t →
    RecordedTraceFrame d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book key s ∧
      (result.status = .published → RecordedPublishExchanges d ⟨e.historical,log,e.memo,budget⟩ e.action m) ∧
      (result.status = .published → ∀ call a w
        (hit : PublishCall (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book)
          book key s t call a w),
        RecordedCallEvidence d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book m call a w hit.returns)

private theorem SelectorDeltaOwner.validators {d m e budget book next s t}
    (services : SelectorDeltaOwner d m e book next s t) :
    e.validators (book.current.generation + budget) =
      recordedSelector d ⟨e.historical,services.log,e.memo,budget⟩ e.action e.attempts book := by
  unfold Endpoint.validators recordedSelector recordedSelectionChecks recordedValidators
  rw [services.providers]

theorem SelectorDelta.recorded {d m e root book next xs origin s t trace}
    (delta : SelectorDelta e book next s t)
    (services : SelectorDeltaOwner d m e book next s t)
    (prior : RecordedPrefix d m root e.action e.historical e.memo book xs origin s trace) :
    ∃ ys history, RecordedPrefix d m root e.action e.historical e.memo next ys origin t history ∧
      OwnerContinues d s t := by
  cases delta with
  | unchanged => exact ⟨_,_,prior,.same⟩
  | configure limits => exact ⟨_,_,.configure prior limits,.same⟩
  | cancel => exact ⟨_,_,.cancel prior,.same⟩
  | mode handle mode ran =>
    have used := services.mode ran rfl ▸ ran
    exact ⟨_,_,.mode prior used,d.lock.mode_history used⟩
  | receive notice rank ran => exact ⟨_,_,.receive prior ran,.same⟩
  | detach rank ran => exact ⟨_,_,.detach prior ran,.same⟩
  | check key x budget status ran =>
    rw [services.validators] at ran
    obtain ⟨frame,evidence⟩ := services.complete key x budget (_,status) rfl ran
    obtain ⟨_,_,paid⟩ := recorded_completion_charges frame ran
    exact ⟨_,_,.complete prior services.log budget e.attempts frame ran evidence,paid.history⟩
  | publish key budget result ran =>
    rw [services.validators] at ran
    obtain ⟨frame,laws,evidence⟩ := services.publish key budget result rfl ran
    obtain ⟨_,_,paid⟩ := recorded_publication_charges frame ran
    exact ⟨_,_,.publish prior services.log budget e.attempts frame ran laws evidence,paid.history⟩

/-- Framing of the actual finite prefix. It only classifies the owner
operations observed inside each command; no prebuilt recorded book or
successful worker return is a field. -/
structure SelectorOwnerServices (d : Deployment) (m : Meaning) (old : BranchProbe.Providers)
    (modern : NU8Acceptance.Providers) (action : Option NU8Acceptance.ActionCheck)
    (replay : NU8Prefix.Replay) (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader) where
  eof : ∀ {state s t u z}, (installed.get : IO _) s = .ok state t →
    reader.readMeasured t = .ok .eof u → (installed.get : IO _) u = .ok state z → SelectorOwnerGap d s z
  line : ∀ {input invocation state s next z observations}
    (turn : SelectorTurn old modern action replay installed reader input invocation state s next z observations),
    SelectorOwnerGap d s turn.line.entry ∧
      Nonempty (SelectorDeltaOwner d m ⟨old,modern,action,turn.attempts,none⟩ state.book next.book
        turn.line.entry turn.line.terminal) ∧
      SelectorOwnerGap d turn.line.terminal z

/-- Preflight-stale commands may deliver their reports, but cannot obtain
fresh owner credit. A validator's *returned* stale status is not a
preflight refusal and is deliberately not covered by this argument. -/
theorem SelectorTurn.staleOwner_noDebit {d m old modern action replay installed reader input invocation state s next z observations}
    (run : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (stale : input.key ≠ owner state.book) :
    next = state ∧ run.line.notice.status = .stale ∧ SelectorOwnerGap d s z := by
  obtain ⟨same,reported,idle⟩ := run.line.staleOwner stale
  obtain ⟨before,_,after⟩ := host.line run
  exact ⟨same,reported,(idle ▸ before.continuation).trans after.continuation,
    after.noReservation.trans (idle ▸ before.noReservation)⟩

theorem SelectorTurn.staleTicket_noDebit {d m old modern action replay installed reader input invocation state s next z observations}
    (run : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    {claim budget} (command : input.command = .publish claim budget)
    (stale : state.saved = none ∨ ∃ saved, state.saved = some saved ∧ claim ≠ saved.owner) :
    next = state ∧ run.line.notice.status = .stale ∧ SelectorOwnerGap d s z := by
  rcases input with ⟨line,width,key,full,operation⟩
  change operation = .publish claim budget at command
  subst operation
  obtain ⟨same,reported,idle⟩ := run.line.staleTicket stale
  obtain ⟨before,_,after⟩ := host.line run
  exact ⟨same,reported,(idle ▸ before.continuation).trans after.continuation,
    after.noReservation.trans (idle ▸ before.noReservation)⟩

theorem SelectorTurn.stalePlan_noDebit {d m old modern action replay installed reader input invocation state s next z observations}
    (run : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    {claim budget} (command : input.command = .publish claim budget) (owned : input.key = owner state.book)
    {saved : Ticket} (found : state.saved = some saved) (matching : claim = saved.owner)
    (room : ¬ state.capacityRefused saved) (stale : plan state.book ≠ .ok saved) :
    next = {state with saved := none} ∧ run.line.notice.status = .stale ∧ SelectorOwnerGap d s z := by
  rcases input with ⟨line,width,key,full,operation⟩
  change operation = .publish claim budget at command
  subst operation
  obtain ⟨same,reported,idle⟩ := run.line.stalePlan owned found matching room stale
  obtain ⟨before,_,after⟩ := host.line run
  exact ⟨same,reported,(idle ▸ before.continuation).trans after.continuation,
    after.noReservation.trans (idle ▸ before.noReservation)⟩

theorem SelectorTurn.staleCheck_noDebit {d m old modern action replay installed reader input invocation state s next z observations}
    (run : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    {rank original budget} (command : input.command = .check rank original budget)
    (owned : input.key = owner state.book)
    (stale : checkedAt state.book input.key ⟨rank,⟨original,[]⟩⟩ = .error .stale) :
    next.book = state.book ∧ next.saved = state.saved ∧ run.line.notice.status = .stale ∧ SelectorOwnerGap d s z := by
  rcases input with ⟨line,width,key,full,operation⟩
  change operation = .check rank original budget at command
  subst operation
  obtain ⟨same,saved,reported,idle⟩ := run.line.staleCheck owned stale
  obtain ⟨before,_,after⟩ := host.line run
  exact ⟨same,saved,reported,(idle ▸ before.continuation).trans after.continuation,
    after.noReservation.trans (idle ▸ before.noReservation)⟩

open NU8BatchOwner in
/-- Mutex service without any entropy obligation. Only a reached live
token can obtain the exclusive update against the projected owner state. -/
@[no_expose] def SelectorGroupMutex (live : World → Prop) {h : Handle} (lock : LockModel h) (token : Token p) : Prop :=
  ∀ {α : Type} (refused : α) (step : State h.session h.cap → Live → Update h.session h.cap α),
    (∀ (st : State h.session h.cap) (current : Live),
      st.live = some current → st.Step ((step st current).2.getD st)) →
    ∀ s l, live s → (lock.state s).live = some l → l.key = token.key →
    At (withLive h token refused step) s (fun a z => live z ∧ a = (step (lock.state s) l).1 ∧
      lock.state z = (step (lock.state s) l).2.getD (lock.state s))

open NU8BatchOwner in
theorem SelectorGroupMutex.ofLocalOperations {live : World → Prop} {h : Handle} {lock : LockModel h} {token : Token p}
    (io : LocalOperations live lock token) : SelectorGroupMutex live lock token := by
  obtain ⟨mutex,_⟩ := io
  exact mutex

open NU8BatchOwner in
open Zcash.Experimental.NU8.Parallel.SpendBatch in
/-- Only physical conditions for the *first* reservation of a reached
conditional group. In particular neither entropy success nor a positive
group verdict (nor the later proof/Binding result) is a premise. -/
structure SelectorGroupReady (d : Deployment) {p : Parallel.Plan} (token : Token p)
    (call : NU8BatchWire.CheckedOwnerCall d.handle token) where
  live : World → Prop
  mutex : SelectorGroupMutex live d.lock token
  alive : live call.atWorld
  idle : Idle d.lock token .conditional call.atWorld
  session : p.owner.session = d.handle.session
  admitted : call.group.WorkerAdmitted
  room : (d.lock.state call.atWorld).owner.issued.size < d.handle.cap

open NU8BatchOwner in
open Zcash.Experimental.NU8.Parallel.SpendBatch in
set_option maxHeartbeats 600000 in
private theorem conditional_first_chunk {h : Handle} {lock : LockModel h} {p : Parallel.Plan}
    {token : Token p} {g : Group p} {live : World → Prop} (mutex : SelectorGroupMutex live lock token)
    {s : World} (alive : live s) {l : Live} (active : (lock.state s).live = some l) (key : l.key = token.key)
    (empty : l.pending = none) (room : (lock.state s).owner.issued.size < h.cap)
    {admitted : g.WorkerAdmitted} {invocation : Nat} {chunks : List (List Member)}
    {exact : g.chunks h.config.width = [] ++ chunks}
    {funded : Mode.conditional = .strict → g.members.length ≤ h.config.quota.val}
    (nonempty : chunks ≠ [])
    {cs : List Charge}
    (walked : walkTrace h token g admitted .conditional invocation funded [] chunks exact
      DrawHistory.empty (Nat.le_refl 0) ByteArray.empty h.config.quota.val s cs) :
    ∃ c ∈ cs, c.request.mode = .conditional := by
  cases chunks with
  | nil => exact (nonempty rfl).elim
  | cons head rest =>
    obtain ⟨answer,v,xs,_,charged,tail⟩ := walked
    let o : Opportunity := ⟨p,g,h.config.width,[],head,rest,exact,admitted.withinWorker,
      admitted.admittedKeys,DrawHistory.empty,Nat.le_refl 0⟩
    let r : ReservedChunk := ⟨o,.conditional,h.config.quota,.local,invocation,ByteArray.empty,admitted,funded⟩
    change ChunkTrace h token r s xs at charged
    have audit : ¬ (lock.state s).auditShort r := by
      intro short
      cases short.1
    have valid : (lock.state s).Valid := (lock.rooted s).valid State.valid_initial
    obtain ⟨ticket,next,reserved⟩ := reserve_room (r := r) valid empty room audit
    let reserveUpdate : State h.session h.cap → Live →
        Update h.session h.cap (Except Failure Parallel.SpendBatch.Ticket) :=
      fun st current => st.reserve current r
    have transition (st : State h.session h.cap) (l : Live) (active : st.live = some l) :
        st.Step ((reserveUpdate st l).2.getD st) := reserve_step (r := r) active
    unfold SelectorGroupMutex at mutex
    obtain ⟨a,u,called,_,value,_⟩ :=
      mutex (.error NU8BatchOwner.stale) reserveUpdate transition s l alive active key
    change reserve h token r s = .ok a u at called
    change a = ((lock.state s).reserve l r).1 at value
    rw [reserved] at value
    subst a
    cases charged with
    | refused failed => cases (EST.Out.ok.inj (called.symm.trans failed)).1
    | issued actual =>
      cases answer with
      | error => exact ⟨_,tail.symm ▸ List.mem_singleton_self _,rfl⟩
      | ok done =>
        obtain ⟨rest,rfl,_⟩ := tail
        exact ⟨_,List.mem_append_left _ (List.mem_singleton_self _),rfl⟩

set_option maxHeartbeats 600000 in
open NU8BatchOwner in
open Zcash.Experimental.NU8.Parallel.SpendBatch in
/-- A reached group meeting the lock/admission preconditions contributes an
actual conditional reservation, even if execution fails after reserving. -/
theorem SelectorGroupReady.debit {d : Deployment} {p : Parallel.Plan} {token : Token p}
    {call : NU8BatchWire.CheckedOwnerCall d.handle token} (ready : SelectorGroupReady d token call)
    {cs : List Charge} (accounted : ReachedCharges d.handle token call.group call.atWorld cs) :
    ∃ c ∈ cs, c.request.mode = .conditional := by
  obtain ⟨mode,l,active,key,idle,empty⟩ := ready.idle
  let st := d.lock.state call.atWorld
  let current := {l with busy := true}
  let busy := {st with invocation := st.invocation + 1, live := some current}
  have startEq : st.startGroup l p.owner.session = (.ok (.conditional,st.invocation),some busy) := by
    simp [State.startGroup,st,ready.session,mode,idle,busy,current]
  have step (st : State d.handle.session d.handle.cap) (l : Live) (active : st.live = some l) :
      st.Step ((st.startGroup l p.owner.session).2.getD st) := by
    cases wrote : (st.startGroup l p.owner.session).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.startGroup active wrote
  have mutex : SelectorGroupMutex ready.live d.lock token := ready.mutex
  unfold SelectorGroupMutex at mutex
  obtain ⟨a,u,ran,alive,value,stateEq⟩ :=
    mutex (.error NU8BatchOwner.stale) (fun st l => st.startGroup l p.owner.session)
      step call.atWorld l ready.alive active key
  change startGroup d.handle token call.atWorld = .ok a u at ran
  change a = (st.startGroup l p.owner.session).1 at value
  change d.lock.state u = (st.startGroup l p.owner.session).2.getD st at stateEq
  rw [startEq] at value stateEq
  subst a
  change d.lock.state u = busy at stateEq
  rcases accounted with ⟨_,_,failed,_⟩ | ⟨selected,invocation,v,actual,collect⟩
  · cases (EST.Out.ok.inj (ran.symm.trans failed)).1
  obtain ⟨same,rfl⟩ := EST.Out.ok.inj (actual.symm.trans ran)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj same)
  rcases collect with ⟨refused,_⟩ | ⟨admitted,funded,walked⟩
  · exact (refused ⟨ready.admitted,by intro h; cases h⟩).elim
  have nonempty : call.group.chunks d.handle.config.width ≠ [] := by
    intro no
    have members : (call.group.chunks d.handle.config.width).flatten = call.group.members :=
      partition_exact d.handle.config.width call.group.members
    rw [no,List.flatten_nil] at members
    have nonzero := ready.admitted.nonempty
    rw [← members] at nonzero
    exact (Nat.not_lt_zero 0) nonzero
  exact conditional_first_chunk ready.mutex alive (l := current) (by rw [stateEq]) key empty
    (by rw [stateEq]; exact ready.room) nonempty walked

open NU8BatchOwner in
/-- Read the conditional debit of the exact checked call in wire order;
the same list includes calls with no surviving output row. -/
theorem OwnerCharges.selector_debit {d : Deployment} {token : Token p}
    {calls : List (NU8BatchWire.ReachedOwnerCall d.handle token)} {cs : List Charge}
    (trace : OwnerCharges d.handle token calls cs) {call : NU8BatchWire.CheckedOwnerCall d.handle token}
    (reached : Sum.inr call ∈ calls) (ready : SelectorGroupReady d token call) :
    ∃ c ∈ cs, c.request.mode = .conditional := by
  induction trace with
  | nil => simp at reached
  | cons head _ ih =>
    rcases List.mem_cons.mp reached with eq | later
    · subst eq
      cases head with
      | checked debits =>
        obtain ⟨c,mem,mode⟩ := ready.debit debits
        exact ⟨c,List.mem_append_left _ mem,mode⟩
    · obtain ⟨c,mem,mode⟩ := ih later
      exact ⟨c,List.mem_append_right _ mem,mode⟩

open NU8BatchOwner in
/-- The selected group is found in the accounting of the actual wire call,
including a wire call that returned no successful row. -/
inductive CommandCharges.ReachedConditional (d : Deployment) :
    {calls : List (FailedWireCall d)} → {cs : List Charge} → CommandCharges d calls cs → Prop where
  | here {prior : List (FailedWireCall d)} {w : FailedWireCall d} {xs ys}
      (before : CommandCharges d prior xs)
      {check mode calls} (selected : w.route = some (check,mode))
      (wire : NU8BatchWire.LocalRunTrace d.handle w.token w.limits d.providers.shielded w.log
        (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
        check (workerActionObserver w.config) w.start w.finish w.result calls)
      (charged : OwnerCharges d.handle w.token calls ys) {call : NU8BatchWire.CheckedOwnerCall d.handle w.token}
      (reached : Sum.inr call ∈ calls) (ready : SelectorGroupReady d w.token call) :
      ReachedConditional d (.wire before (.localAction selected wire charged))
  | earlier {calls : List (FailedWireCall d)} {w : FailedWireCall d} {xs ys}
      {before : CommandCharges d calls xs} (reached : ReachedConditional d before) (tail : w.Charges ys) :
      ReachedConditional d (.wire before tail)

open NU8BatchOwner in
theorem CommandCharges.ReachedConditional.debit {d calls cs} {trace : CommandCharges d calls cs}
    (seen : CommandCharges.ReachedConditional d trace) : ∃ c ∈ cs, c.request.mode = .conditional := by
  induction seen with
  | here _ _ _ charged reached ready =>
    obtain ⟨c,mem,mode⟩ := OwnerCharges.selector_debit charged reached ready
    exact ⟨c,List.mem_append_right _ mem,mode⟩
  | earlier _ _ ih =>
    obtain ⟨c,mem,mode⟩ := ih
    exact ⟨c,List.mem_append_left _ mem,mode⟩

open NU8BatchOwner in
/-- Position of the reached group in the actual replay timeline. The
group may be on the stopping visit or any earlier private visit of the
same suffix. Preflight-only visits cannot supply a group. -/
inductive RecordedVisitCharges.ReachedConditional (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts) (book : Book) :
    {vs : List (Visit d (RecordedSelectorWorker d i action attempts book))} → {cs : List Charge} →
    RecordedVisitCharges d i action attempts book vs cs → Prop where
  | preflight {v : Visit d (RecordedSelectorWorker d i action attempts book)} {vs cs}
      {rest : RecordedVisitCharges d i action attempts book vs cs}
      (budget : book.current.generation + i.budget ≤ v.q.input.job)
      (seen : ReachedConditional d i action attempts book rest) :
      ReachedConditional d i action attempts book (.preflight budget rest)
  | here {v : Visit d (RecordedSelectorWorker d i action attempts book)} {vs cs rest}
      (within : v.q.input.job < book.current.generation + i.budget)
      (frame : ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within v.returned)))
      {actual : CommandCharges d (reachedRecordedWorkerWire frame) cs}
      (seen : CommandCharges.ReachedConditional d actual) (tail : RecordedVisitCharges d i action attempts book vs rest) :
      ReachedConditional d i action attempts book (.reached within frame actual tail)
  | later {v : Visit d (RecordedSelectorWorker d i action attempts book)} {vs cs rest}
      (within : v.q.input.job < book.current.generation + i.budget)
      (frame : ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within v.returned)))
      (actual : CommandCharges d (reachedRecordedWorkerWire frame) cs)
      {tail : RecordedVisitCharges d i action attempts book vs rest}
      (seen : ReachedConditional d i action attempts book tail) :
      ReachedConditional d i action attempts book (.reached within frame actual tail)

open NU8BatchOwner in
theorem RecordedVisitCharges.ReachedConditional.debit {d i action attempts book vs cs}
    {trace : RecordedVisitCharges d i action attempts book vs cs}
    (seen : RecordedVisitCharges.ReachedConditional d i action attempts book trace) :
    ∃ c ∈ cs, c.request.mode = .conditional := by
  induction seen with
  | preflight _ _ ih => exact ih
  | here _ _ seen _ =>
    obtain ⟨c,mem,mode⟩ := seen.debit
    exact ⟨c,List.mem_append_left _ mem,mode⟩
  | later _ _ _ _ ih =>
    obtain ⟨c,mem,mode⟩ := ih
    exact ⟨c,List.mem_append_right _ mem,mode⟩

open NU8BatchOwner (Charge) in
/-- The actual failed private publication consumed its saved ticket and
generation without changing the installed path; its private group debits
still belong to this same turn. -/
theorem SelectorTurn.stopped_debits {d m old modern action replay installed reader input invocation state s next z observations}
    (run : SelectorTurn old modern action replay installed reader input invocation state s next z observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    {claim budget} (command : input.command = .publish claim budget) (owned : input.key = owner state.book)
    {saved : Ticket} (found : state.saved = some saved) (matching : claim = saved.owner)
    (room : ¬ state.capacityRefused saved) (planned : plan state.book = .ok saved)
    (stopped : run.line.notice.status ≠ .published) :
    next.saved = none ∧ next.book.current.active = state.book.current.active ∧
      state.book.current.generation < next.book.current.generation ∧
      ∃ (log : IO.Ref (Array Json)) (cs : List Charge)
        (trace : RecordedVisitCharges d ⟨old,log,none,budget⟩ action run.attempts state.book
          (recordedPublishVisits d ⟨old,log,none,budget⟩ action run.attempts state.book saved run.line.entry) cs),
        (d.lock.state s).Charges (d.lock.state z) cs ∧
          (RecordedVisitCharges.ReachedConditional d ⟨old,log,none,budget⟩ action run.attempts state.book trace →
            ∃ c ∈ cs, c.request.mode = .conditional ∧ (d.lock.state s).owner.issued.size ≤ c.ticket.sequence ∧
              (d.lock.state z).HasCharge c ∧
              (d.lock.state s).owner.issued.size < (d.lock.state z).owner.issued.size) := by
  rcases input with ⟨line,width,key,full,operation⟩
  change operation = .publish claim budget at command
  subst operation
  obtain ⟨result,ran,installed,status,_,_,_,_⟩ := run.line.enteredPublish owned found matching room
  have failed : result.status ≠ .published := status ▸ stopped
  have active := congrArg (·.current.active) (refusal_book ran failed)
  have spent := recorded_live_retires planned ran
  obtain ⟨before,⟨owner⟩,after⟩ := host.line run
  rw [owner.validators] at ran
  have bookEq : next.book = result.book := congrArg (·.book) installed
  obtain ⟨frame,_,_⟩ := owner.publish saved budget result bookEq ran
  obtain ⟨cs,observed,debit⟩ := recorded_publication_charges frame ran
  have paid := debit.frame before.continuation after.continuation
  refine ⟨congrArg (·.saved) installed,bookEq.symm ▸ active,bookEq.symm ▸ spent,owner.log,cs,observed,paid,?_⟩
  intro eligible
  obtain ⟨c,mem,mode⟩ := eligible.debit
  have issued := paid.issued c mem
  have bound := (List.getElem?_eq_some_iff.mp issued.2).choose
  exact ⟨c,mem,mode,paid.lower c mem,issued,Nat.lt_of_le_of_lt (paid.lower c mem) (by simpa using bound)⟩

/-- Derive the recorded trace and its lifetime segment beginning at this
prefix. The latter preserves a previously issued charge through any later
stale command, retry, rewind, or audit in the same finite continuation. -/
theorem SelectorSessionRun.recorded_continues {d m root old modern action replay installed reader commands invocation
    state s final exit observations xs origin trace}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (prior : RecordedPrefix d m root action old none state.book xs origin s trace) :
    ∃ publications commands, RecordedPrefix d m root action old none final.book publications origin exit commands ∧
      OwnerContinues d s exit := by
  induction ran generalizing xs trace with
  | eof readState readEOF final =>
    have gap := host.eof readState readEOF final
    exact ⟨xs,trace,gap.extend prior,gap.continuation⟩
  | next turn _ ih =>
    obtain ⟨before,⟨owner⟩,after⟩ := host.line turn
    obtain ⟨ys,history,recorded,during⟩ := turn.line.delta.recorded owner (before.extend prior)
    obtain ⟨pubs,commands,out,later⟩ := ih (after.extend recorded)
    exact ⟨pubs,commands,out,before.continuation.trans (during.trans (after.continuation.trans later))⟩

theorem SelectorSessionRun.recorded {d m root old modern action replay installed reader commands invocation
    state s final exit observations xs origin trace}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (prior : RecordedPrefix d m root action old none state.book xs origin s trace) :
    ∃ publications commands, RecordedPrefix d m root action old none final.book publications origin exit commands := by
  obtain ⟨pubs,commands,out,_⟩ := ran.recorded_continues host prior
  exact ⟨pubs,commands,out⟩

/-- The returned book retains the real cumulative charge ledger. A failed
private replay has the same owner lifetime on later retry, even if a stale
submission or an audit command intervenes. -/
theorem SelectorSessionRun.recorded_charges {d m root old modern action replay installed reader commands invocation
    state s final exit observations xs origin trace}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit observations)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (prior : RecordedPrefix d m root action old none state.book xs origin s trace) :
    ∃ publications commands charges,
      RecordedPrefix d m root action old none final.book publications origin exit commands ∧
      RecordedPrefixCharges d action commands charges ∧ (d.lock.state origin).Charges (d.lock.state exit) charges := by
  obtain ⟨publications,commands,recorded⟩ := ran.recorded host prior
  obtain ⟨charges,indexed,paid⟩ := recorded.accounted
  exact ⟨publications,commands,charges,recorded,indexed,paid⟩

/-- Cook the start of the actual recorded prefix from the worker's checked
cut and allocated owner, not a purported history of later commands. -/
theorem selector_worker_recorded_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop)
    (commands : List SelectorInput)
    (reports : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ (d : Deployment) (host : SelectorSessionHost setup.providers modern options.authorization.action
          replay installed stream m recipes deterministic replay.controller.active d.Paid startup.config),
          host.ready commands 1 initial z ∧ d.handle.session = session ∧ batch = some d.handle ∧
          RecordedRoot d options.authorization.action m replay.controller.active ∧
          Nonempty (SelectorOwnerServices d m setup.providers modern options.authorization.action replay installed stream))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (d : Deployment)
        (beginAt exit : World) (publications : List Publication) (trace : List RecordedCommand)
        (charges : List NU8BatchOwner.Charge),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay d.handle.session (some d.handle)) beginAt returned exit ∧
        RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
          returned.book publications beginAt exit trace ∧
        RecordedPrefixCharges d options.authorization.action trace charges ∧
        (d.lock.state beginAt).Charges (d.lock.state exit) charges) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := reports setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed beginAt handoff
  obtain ⟨d,host,initial,eq,owner,cut,⟨ownerServices⟩⟩ := handoff
  subst session batch
  obtain ⟨final,exit,ran⟩ := host.run checked.1.1 initial
  have prior : RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
      (selectorInitial replay d.handle.session (some d.handle)).book [] beginAt beginAt [] :=
    .start ⟨.missing,0,none⟩ rfl cut
  obtain ⟨pubs,trace,charges,recorded,charged,debited⟩ := ran.recorded_charges ownerServices prior
  exact ran.frames ⟨setup,replay,modern,installed,stream,d,beginAt,exit,pubs,trace,charges,checked,ran,recorded,charged,debited⟩
end Zcash.Runtime.NU8Capacity.Selection
