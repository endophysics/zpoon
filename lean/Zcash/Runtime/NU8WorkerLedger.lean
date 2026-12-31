module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Parallel.SpendBatch.PublicationProbability
public import Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Experimental.NU8.Selection.LiveBook

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime.Historical

/-- One owner for all modes. The last world is the cut at which the whole
session (not just successful answers) is observed. -/
structure Deployment where
  providers : NU8Acceptance.Providers
  handle : NU8BatchOwner.Handle
  selected : providers.batch = some handle
  lock : NU8BatchOwner.LockModel handle
  last : World

@[expose] def Deployment.Paid (d : Deployment) (e : OwnedEntry) : Prop :=
  (d.lock.state d.last).HasEntry e ∧ e.trial.sample.Matches ∧ e.trial.sample.reply.verdict = .ok true

/-- Couple the complete ordered ledger, including lost and competing work,
not a list of winners. A pending final reservation must first be retired. -/
structure Closed (d : Deployment) {session : OwnedSession cap} (path : session.Coordinates) : Prop where
  budget : cap = d.handle.cap
  observed : ∃ t, NU8BatchOwner.sessionTrace d.handle d.last =
    .ok (path.entries.map fun e => (e.request,e.row)) t
  extent : (d.lock.state d.last).owner.issued.size = path.entries.length

/-- Every reservation from any earlier state occurs in the sampled path at
its original sequence, even if it produced no accepted certificate. -/
theorem Closed.charged {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    (closed : Closed d path) {u : World} {i : Nat} {request : ReservedChunk}
    (earlier : (d.lock.state u).Continues (d.lock.state d.last))
    (charged : (d.lock.state u).owner.issued.toList[i]? = some request) :
    ∃ e : OwnedEntry, path.entries[i]? = some e ∧ e.request = request := by
  obtain ⟨_,observed⟩ := closed.observed
  obtain ⟨snap,before,eq,_⟩ := d.lock.trace_readback observed
  have lt : i < path.entries.length := by
    rw [← closed.extent,← Array.length_toList]
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp charged).choose earlier.monotone.1.length_le
  have entry := List.getElem?_eq_getElem lt
  have used : snap.trace[i]? = some (path.entries[i].request,path.entries[i].row) := by
    rw [eq,List.getElem?_map,entry]; rfl
  have seen := (List.getElem?_zip_eq_some.mp used).1
  have kept := (earlier.trans before).monotone.1
  obtain ⟨tail,kept⟩ := kept
  rw [← kept,List.getElem?_append_left (List.getElem?_eq_some_iff.mp charged).choose,charged] at seen
  exact ⟨_,entry,(Option.some.inj seen).symm⟩

private theorem paid_eq {x y : OwnedEntry} (req : x.request = y.request) (row : x.row = y.row)
    (matched : x.trial.sample.Matches) (positive : x.trial.sample.reply.verdict = .ok true) :
    x.observation = y.observation := by
  obtain ⟨⟨bytes,extent,used⟩,_⟩ :=
    x.trial.positive_equation (x.trial.sample_matches_iff.mp matched) positive
  obtain ⟨allocated,returned⟩ := TicketReadback.allocation_readback used
  cases x with
  | mk a r u =>
    cases y with
    | mk b s v =>
      change a = b at req
      change r = s at row
      subst b s
      exact congrArg (Observation.mk a.opportunity) (delivered_sample_eq allocated returned extent u v)

theorem Closed.embedded {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    (closed : Closed d path) {e} (paid : d.Paid e) :
    e.row.sequence < d.handle.cap ∧ e.observation ∈ path.observations := by
  obtain ⟨_,observed⟩ := closed.observed
  obtain ⟨issued,matched,positive⟩ := paid
  have found := d.lock.entry_at_trace issued .same observed
  rw [List.getElem?_map] at found
  cases atIndex : path.entries[e.row.sequence]? with
  | none => simp [atIndex] at found
  | some seen =>
    have same : (seen.request,seen.row) = (e.request,e.row) := by simpa [atIndex] using found
    refine ⟨issued.index_lt, ?_⟩
    rw [paid_eq (congrArg Prod.fst same.symm) (congrArg Prod.snd same.symm) matched positive]
    exact List.mem_map_of_mem (List.mem_of_getElem? atIndex)

/-- Interpret the actual nested return once. The only interleaving premise
between the last owner call and claim is a sequence of legal transitions.
In particular it need not assert any ticket, payload or publication fact. -/
structure Framed (d : Deployment) {session q out}
    {a : BatchReadback d.providers session d.handle q out} (r : Reached a)
    (wire : WireReached d.providers d.handle a.configuration _ r.answers.shielded) : Prop where
  hooks : a.configuration.HooksRead d.handle wire.live a.validated a.claiming
  remaining : (d.lock.state a.claimed).Continues (d.lock.state d.last)
  /-- `wire.owner_returned seen` already supplies the call. The extra
  runtime premise is that it can be timed on this very owner timeline. -/
  interleaving : ∀ group residual cert, .aggregate group residual cert ∈ r.answers.shielded →
    ∃ u v, NU8BatchOwner.run d.handle wire.live group u = .ok (.ok (.inr cert)) v ∧
      (d.lock.state v).Continues (d.lock.state a.claiming)

theorem Framed.paid {d : Deployment} {session q out}
    {a : BatchReadback d.providers session d.handle q out} {r : Reached a}
    {wire : WireReached d.providers d.handle a.configuration _ r.answers.shielded}
    (frame : Framed d r wire) : ∀ e ∈ out.assurance.entries, d.Paid e := by
  have claim := a.owner_claim wire.live frame.hooks
  have after := (d.lock.claim_history claim).trans frame.remaining
  intro e member
  have bound : e ∈ r.answers.shielded.flatMap Batch.Reply.entries := by
    simpa only [r.assurance,Batch.Answers.entries] using member
  obtain ⟨answer,seen,used⟩ := List.mem_flatMap.mp bound
  cases answer with
  | individual => simp [Batch.Reply.entries] at used
  | aggregate group residual cert =>
    obtain ⟨_,_,called,before⟩ := frame.interleaving _ _ _ seen
    have held := (d.lock.run_entries called).2 e used
    have installed := (before.trans after).hasEntry held
    have event : e.observation ∈ cert.observations := by
      rw [← cert.entriesExact]; exact List.mem_map_of_mem used
    exact ⟨installed,cert.matching _ event,cert.positive _ event⟩
  | localAggregate =>
    obtain ⟨_,reached⟩ := NU8BatchWire.wire_returned wire.answered
    exact (reached.no_localAggregate seen).elim

/-- Only the branch selected in this worker world supplies primitive laws. -/
inductive Entered (d : Deployment) (session : Nat) (traces : IO.Ref (Array Json))
    (q : Scope) (out : Ready q) (s t : World) where
  | ordinary {start} (mode : NU8BatchOwner.mode d.handle s = .ok none start)
      (ran : ordinaryAttempt d.providers session traces q start = .ok (.ok out) t)
      (receipt : Individual q out)
  | opted {mode} (a : BatchReadback d.providers session d.handle q out)
      (selected : NU8BatchOwner.mode d.handle s = .ok (some mode) a.workerAt)
      (log : a.traceLog = traces) (finish : a.workerDone = t)
      (r : Reached a) (wire : WireReached d.providers d.handle a.configuration _ r.answers.shielded)

theorem entered_exists {d : Deployment} {session traces q out s t}
    (ran : selectedAttempt d.providers session traces q s = .ok (.ok out) t) :
    Nonempty (Entered d session traces q out s t) := by
  unfold selectedAttempt NU8Acceptance.attemptSelected at ran
  simp only [d.selected] at ran
  obtain ⟨mode,u,selected,ran⟩ := returned_bind ran
  cases mode with
  | none =>
    obtain ⟨receipt⟩ := ordinary_read ran
    exact ⟨.ordinary selected ran receipt⟩
  | some mode =>
    obtain ⟨a,logs,start,finish⟩ := batch_returned_at (p := d.providers) (h := d.handle)
      (session := session) (traces := traces) (q := q) ran
    obtain ⟨r⟩ := a.reached
    obtain ⟨wire⟩ := r.wire
    exact ⟨.opted a (by rw [start]; exact selected) logs finish r wire⟩

@[expose] def Entered.Laws (m : Meaning) {d session traces q out s t} :
    Entered d session traces q out s t → Prop
  | .ordinary _ _ receipt => Individual.Laws m receipt
  | .opted _ _ _ _ r w => Semantics m r ∧ Framed d r w

theorem Entered.fact {m d session traces q out s t} (run : Entered d session traces q out s t)
    (law : run.Laws m) : LivePath.ReadyFact m d.Paid out := by
  cases run with
  | ordinary _ _ receipt => exact Individual.fact (r := receipt) law _
  | opted a mode log finish r w =>
    change Semantics m r ∧ Framed d r w at law
    exact ⟨law.2.paid, r.step law.1⟩

/-- Interpretation concerns one reached execution at these exact endpoints,
not all backends or all possible internal worlds producing the same output.
`entered_exists` discharges the structural projection independently. -/
@[expose] def Interpreted (m : Meaning) {d : Deployment} {session traces q out s t}
    (_ : selectedAttempt d.providers session traces q s = .ok (.ok out) t) : Prop :=
  ∃ run : Entered d session traces q out s t, run.Laws m

theorem interpreted_fact {m} {d : Deployment} {session traces q out s t}
    {ran : selectedAttempt d.providers session traces q s = .ok (.ok out) t}
    (laws : Interpreted m (d := d) ran) : LivePath.ReadyFact m d.Paid out := by
  obtain ⟨run,law⟩ := laws
  exact run.fact law

/-- The selected local wire uses the checked owner call, not the native
receipt-based aggregate route. Frame the actual answers before the claim. -/
structure ActionFramed (d : Deployment) {session q out check mode}
    {a : BatchReadback d.providers session d.handle q out (some (check,mode))} (r : Reached a)
    (wire : ActionWireReached d.providers d.handle a.configuration check mode _ r.answers.shielded) : Prop where
  hooks : a.configuration.HooksRead d.handle wire.live a.validated a.claiming
  remaining : (d.lock.state a.claimed).Continues (d.lock.state d.last)
  interleaving : ∀ group residual cert, .localAggregate group residual cert ∈ r.answers.shielded →
    ∃ u v, NU8BatchOwner.runChecked d.handle wire.live group u = .ok (.ok (.inr cert)) v ∧
      (d.lock.state v).Continues (d.lock.state a.claiming)

theorem ActionFramed.paid {d : Deployment} {session q out check mode}
    {a : BatchReadback d.providers session d.handle q out (some (check,mode))} {r : Reached a}
    {wire : ActionWireReached d.providers d.handle a.configuration check mode _ r.answers.shielded}
    (frame : ActionFramed d r wire) : ∀ e ∈ out.assurance.entries, d.Paid e := by
  have after := (d.lock.claim_history (a.owner_claim wire.live frame.hooks)).trans frame.remaining
  intro e member
  have bound : e ∈ r.answers.shielded.flatMap Batch.Reply.entries := by
    simpa only [r.assurance,Batch.Answers.entries] using member
  obtain ⟨answer,seen,used⟩ := List.mem_flatMap.mp bound
  rcases ActionLocalSelection.checkBatch_reply wire.selected seen with ⟨_,_,rfl,_⟩ | ⟨g,a,cert,_,rfl⟩
  · simp [Batch.Reply.entries] at used
  · obtain ⟨_,_,called,before⟩ := frame.interleaving g a cert seen
    have held := (d.lock.runChecked_entries called).2 e used
    have event : e.observation ∈ cert.observations := by
      rw [← cert.entriesExact]; exact List.mem_map_of_mem used
    exact ⟨(before.trans after).hasEntry held,cert.matching _ event,cert.positive _ event⟩

/-- Normal return of the worker's entered ordinary arm. -/
def ActionOrdinaryRan (d : Deployment) (check : NU8Acceptance.ActionCheck) (session : Nat)
    (traces : IO.Ref (Array Json)) {q : Scope} (out : Ready q) (u t : World)
    (record : Option (NU8Report.AttemptRecord → IO Unit) := none) : Prop :=
  NU8Acceptance.attemptWithAction d.providers session traces id none (some (check,none))
    q record u = .ok (.ok out) t

/-- Only the mode actually read from the owner may supply the local success
frame. Both constructors retain the original worker world endpoints. -/
inductive ActionEntered (d : Deployment) (check : NU8Acceptance.ActionCheck) (session : Nat)
    (traces : IO.Ref (Array Json)) (q : Scope) (out : Ready q) (s t : World)
    (record : Option (NU8Report.AttemptRecord → IO Unit) := none) where
  | ordinary {u} (mode : NU8BatchOwner.mode d.handle s = .ok none u)
      (ran : ActionOrdinaryRan d check session traces out u t record) (receipt : Individual q out)
  | opted {mode} (a : BatchReadback d.providers session d.handle q out (some (check,mode)))
      (selected : NU8BatchOwner.mode d.handle s = .ok (some mode) a.workerAt)
      (log : a.traceLog = traces) (finish : a.workerDone = t) (sink : a.record = record)
      (r : Reached a) (wire : ActionWireReached d.providers d.handle a.configuration check mode _ r.answers.shielded)

private theorem action_entered_with {d : Deployment} {check session traces q out s t record}
    (ran : (do
      let mode ← NU8BatchOwner.mode d.handle
      NU8Acceptance.attemptWithAction d.providers session traces id (if mode.isSome then some d.handle else none)
        (some (check,mode)) q record : IO _) s = .ok (.ok out) t) :
    Nonempty (ActionEntered d check session traces q out s t record) := by
  obtain ⟨mode,u,selected,ran⟩ := returned_bind ran
  cases mode with
  | none =>
    obtain ⟨receipt,_⟩ := action_individual_read ran
    exact ⟨.ordinary selected ran receipt⟩
  | some mode =>
    obtain ⟨a,logs,start,finish,sink⟩ := action_batch_record_returned_at (p := d.providers) (h := d.handle) ran
    obtain ⟨r⟩ := a.reached
    obtain ⟨wire⟩ := r.action_wire
    exact ⟨.opted a (by rw [start]; exact selected) logs finish sink r wire⟩

theorem action_entered_exists {d : Deployment} {check session traces q out s t}
    (ran : NU8LocalAction.selectedActionAttempt d.providers check session traces q s = .ok (.ok out) t) :
    Nonempty (ActionEntered d check session traces q out s t) := by
  unfold NU8LocalAction.selectedActionAttempt NU8Acceptance.attemptAuthorized at ran
  dsimp only at ran
  by_cases conflict : d.providers.redpallas.isSome = true
  · simp only [conflict,↓reduceIte] at ran
    cases ran
  · simp only [conflict,d.selected] at ran
    exact action_entered_with (d := d) (record := none) ran

theorem action_record_entered_exists {d : Deployment} {check session traces emit q out s t}
    (ran : NU8LocalAction.selectedActionRecordAttempt d.providers check session traces emit q s = .ok (.ok out) t) :
    Nonempty (ActionEntered d check session traces q out s t (some emit)) := by
  unfold NU8LocalAction.selectedActionRecordAttempt recordedAttempt NU8Acceptance.attemptRecordAuthorized at ran
  dsimp only at ran
  by_cases conflict : d.providers.redpallas.isSome = true <;>
    simp only [Option.isSome_some,Bool.true_and,Option.map_some,conflict,d.selected,↓reduceIte] at ran
  · cases ran
  · exact action_entered_with (d := d) (record := some emit) ran

@[expose] def ActionEntered.Frame {d check session traces q out s t record} :
    ActionEntered d check session traces q out s t record → Prop
  | .ordinary .. => True
  | .opted _ _ _ _ _ r w => ActionFramed d r w

theorem ActionEntered.paid {d check session traces q out s t record}
    (run : ActionEntered d check session traces q out s t record) (frame : run.Frame) :
    ∀ e ∈ out.assurance.entries, d.Paid e := by
  cases run with
  | ordinary _ _ receipt =>
    rw [receipt.deterministic]
    exact fun _ found => (List.not_mem_nil found).elim
  | opted _ _ _ _ _ r wire => exact ActionFramed.paid (r := r) (wire := wire) frame

/-- No ticket map or asserted paid result is an input. An interpretation
frames only the actual selected run and its reached owner calls. -/
@[expose] def ActionInterpreted {d : Deployment} {check session traces q out s t}
    (_ : NU8LocalAction.selectedActionAttempt d.providers check session traces q s = .ok (.ok out) t) : Prop :=
  ∃ run : ActionEntered d check session traces q out s t, run.Frame

theorem action_interpreted_paid {d : Deployment} {check session traces q out s t}
    {ran : NU8LocalAction.selectedActionAttempt d.providers check session traces q s = .ok (.ok out) t}
    (frame : ActionInterpreted (d := d) ran) : ∀ e ∈ out.assurance.entries, d.Paid e := by
  obtain ⟨run,law⟩ := frame
  exact run.paid law

theorem Closed.action_success_observations {d : Deployment} {check session traces q out s t}
    {owner : OwnedSession cap} {path : owner.Coordinates} (closed : Closed d path)
    {ran : NU8LocalAction.selectedActionAttempt d.providers check session traces q s = .ok (.ok out) t}
    (frame : ActionInterpreted (d := d) ran) :
    ∀ e ∈ out.assurance.entries, e.row.sequence < d.handle.cap ∧ e.observation ∈ path.observations :=
  fun e mem => closed.embedded (action_interpreted_paid frame e mem)

/-- The selected recorded return uses the same charged owner and ledger,
with the framing premise on that precise invocation. -/
theorem Closed.action_record_success_observations {d : Deployment} {check session traces emit q out s t}
    {owner : OwnedSession cap} {path : owner.Coordinates} (closed : Closed d path)
    (_ : NU8LocalAction.selectedActionRecordAttempt d.providers check session traces emit q s = .ok (.ok out) t)
    (framed : ∃ run : ActionEntered d check session traces q out s t (some emit), run.Frame) :
    ∀ e ∈ out.assurance.entries, e.row.sequence < d.handle.cap ∧ e.observation ∈ path.observations := by
  obtain ⟨run,frame⟩ := framed
  exact fun e mem => closed.embedded (run.paid frame e mem)

/-- Per-command inputs to the production selection adapter. -/
structure Invocation where
  old : BranchProbe.Providers
  log : IO.Ref (Array Json)
  memo : Option (IO.Ref ProtocolSinsemilla.Memo)
  budget : Nat

abbrev Invocation.validators (i : Invocation) (d : Deployment) (book : Selection.Book) :=
  selectedValidators i.old d.providers i.log i.memo book i.budget

open Selection.LiveBook (Call)

@[expose] def Invocation.Laws (i : Invocation) (d : Deployment) (m : Meaning) (book : Selection.Book)
    (call : Call) (s t : World) (ran : call.Returns (i.validators d book) s t) : Prop :=
  match call, ran with
  | .historical _ _ _ ok, _ => Zcash.Chain.Historical.Branch.Observed (Selection.primitives m).sha
      (Selection.primitives m).blake (Selection.primitives m).sinsemilla (Selection.primitives m).pedersen
      (Zcash.Chain.Historical.Branch.recorded ok)
  | .modern session q out, ran => Interpreted m (d := d) (session := session) (traces := i.log) (q := q)
      (out := out) (selected_modern (old := i.old) (memo := i.memo) (book := book) (budget := i.budget)
        (p := d.providers) (session := session) (traces := i.log) (q := q) (out := out) (s := s) (t := t) ran).choose_spec

/-- A modern validator can perform supervision between a successful worker
return and its own return. A client can use the actual worker endpoint;
it need not guess the witness chosen by `selected_modern`. -/
theorem Invocation.modern {i : Invocation} {d : Deployment} {m book session q out s t w}
    (ran : (Call.modern session q out).Returns (i.validators d book) s t)
    (worker : selectedAttempt d.providers session i.log q s = .ok (.ok out) w)
    (laws : Interpreted m (d := d) worker) :
    i.Laws d m book (.modern session q out) s t ran := by
  have actual := selected_modern (old := i.old) (memo := i.memo) (book := book) (budget := i.budget)
    (p := d.providers) (session := session) (traces := i.log) (q := q) (out := out) (s := s) (t := t) ran
  have same := (EST.Out.ok.inj (worker.symm.trans actual.choose_spec)).2
  subst w
  exact laws

theorem Invocation.fact {i : Invocation} {d m book call s t} {ran : call.Returns (i.validators d book) s t}
    (law : i.Laws d m book call s t ran) : call.Facts m d.Paid := by
  cases call with
  | historical => exact law
  | modern session q out =>
    have hit := selected_modern (old := i.old) (memo := i.memo) (book := book) (budget := i.budget)
      (p := d.providers) (session := session) (traces := i.log) (q := q) (out := out) (s := s) (t := t) ran
    exact interpreted_fact (d := d) (ran := hit.choose_spec) law

end Zcash.Runtime.NU8BatchPublication
