module

public import Zcash.Runtime.NU8MonetaryPublication
public import Zcash.Runtime.NU8LocalActionExperiment
public import Zcash.Runtime.NU8MonetaryHistoricalTransport
import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8CommandTrace
import all Zcash.Runtime.NU8MonetaryPublication
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8FailedCharges
import all Zcash.Runtime.NU8LocalActionExperiment
import all Zcash.Runtime.NU8LocalActionSelected
import all Zcash.Experimental.NU8.Selection.LiveBook
import all Zcash.Experimental.NU8.Selection.Atomic
import all Zcash.Experimental.NU8.Selection.Exec

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Experimental.NU8 Acceptance Monetary
open Parallel.SpendBatch hiding Ticket
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Selection.LiveBook (Call CompleteCall PublishCall ReplayCalls)
open NU8BatchPublication NU8MonetaryPublication
open NU8BatchOwner (Charge)

abbrev recordedSelector (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts) (book : Book) :=
  recordedSelectionChecks i.old d.providers action attempts i.memo (book.current.generation + i.budget)

abbrev recordedSite (visit : RecordedModernVisit p action session q s) :
    WorkerSite action (some visit.emit) :=
  ⟨session,visit.traces,q,visit.start⟩

noncomputable def recordedVisit {d i action attempts book session q s t result}
    (entered : q.input.job < book.current.generation + i.budget)
    (ran : (recordedSelector d i action attempts book).modern session q s = .ok result t) :
    RecordedModernVisit d.providers action session q s :=
  (recordedSelectorVisit entered ran).choose

/-- The outer visit is the recorded validator, not a resubmission to the
   injected selector. Its private inner trace is allocated by the validator. -/
abbrev RecordedSelectorWorker (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) : Worker :=
  fun session _ => (recordedSelector d i action attempts book).modern session

private noncomputable def recordedModernVisits (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts) (book : Book)
    (session : Nat) (q : Scope) (s : World) : List (Visit d (RecordedSelectorWorker d i action attempts book)) :=
  workerVisits d (RecordedSelectorWorker d i action attempts book) session i.log q s

@[no_expose] noncomputable def recordedCompleteVisits (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts)
    (book : Book) (key : Owner) (request : Request) (s : World) :
    List (Visit d (RecordedSelectorWorker d i action attempts book)) :=
  projectedComplete (recordedModernVisits d i action attempts book) book key request s

@[no_expose] noncomputable def recordedPublishVisits (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts)
    (book : Book) (key : Ticket) (s : World) : List (Visit d (RecordedSelectorWorker d i action attempts book)) :=
  projectedPublish (recordedSelector d i action attempts book) (recordedModernVisits d i action attempts book)
    book key s

@[no_expose] def recordedClose := NU8Acceptance.close

/-- Only selector effects outside the entered worker are framed here.
   The worker has its own scoped frame, which enumerates the real owner calls. -/
structure RecordedTraceFrame (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) (key : Ticket) (entry : World) : Prop where
  historical : ∀ {session c x s t result},
    (recordedSelector d i action attempts book).historical session c x s = .ok result t → OwnerContinues d s t
  traceAlloc : ∀ s, PassiveAt d (IO.mkRef #[] : IO (IO.Ref (Array Json))) s
  documentsAlloc : ∀ s, PassiveAt d (IO.mkRef [] : IO (IO.Ref (List (String × Report.Document)))) s
  confirmation : ∀ {monitor : NoteTree.Supervision} {s},
    d.providers.scripts.pq.mode.localHash = false →
    d.providers.sapling.supervision = some monitor → PassiveAt d monitor.confirm s
  fields : ∀ (log : IO.Ref (Array Json)) s, PassiveAt d (log.get : IO _) s
  documents : ∀ (log : IO.Ref (List (String × Report.Document))) s, PassiveAt d (log.get : IO _) s
  spool : ∀ row s, PassiveAt d (attempts.record row) s
  close : ∀ s, PassiveAt d (recordedClose d.providers) s
  entered : ∀ visit ∈ recordedPublishVisits d i action attempts book key entry,
    ∀ (within : visit.q.input.job < book.current.generation + i.budget),
      ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within visit.returned))

/-- Selector effects exterior to the recorded modern worker. These same
    effects surround the worker in both completion and publication. -/
structure RecordedSelectorFrame (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) : Prop where
  historical : ∀ {session c x s t result},
    (recordedSelector d i action attempts book).historical session c x s = .ok result t → OwnerContinues d s t
  traceAlloc : ∀ s, PassiveAt d (IO.mkRef #[] : IO (IO.Ref (Array Json))) s
  documentsAlloc : ∀ s, PassiveAt d (IO.mkRef [] : IO (IO.Ref (List (String × Report.Document)))) s
  confirmation : ∀ {monitor : NoteTree.Supervision} {s},
    d.providers.scripts.pq.mode.localHash = false →
    d.providers.sapling.supervision = some monitor → PassiveAt d monitor.confirm s
  fields : ∀ (log : IO.Ref (Array Json)) s, PassiveAt d (log.get : IO _) s
  documents : ∀ (log : IO.Ref (List (String × Report.Document))) s, PassiveAt d (log.get : IO _) s
  spool : ∀ row s, PassiveAt d (attempts.record row) s
  close : ∀ s, PassiveAt d (recordedClose d.providers) s

private theorem RecordedTraceFrame.selector {d i action attempts book key entry}
    (frame : RecordedTraceFrame d i action attempts book key entry) :
    RecordedSelectorFrame d i action attempts book :=
  ⟨frame.historical,frame.traceAlloc,frame.documentsAlloc,frame.confirmation,frame.fields,frame.documents,
    frame.spool,frame.close⟩

structure RecordedCompleteFrame (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) (key : Owner) (request : Request) (entry : World) : Prop
    extends RecordedSelectorFrame d i action attempts book where
  entered : ∀ visit ∈ recordedCompleteVisits d i action attempts book key request entry,
    ∀ (within : visit.q.input.job < book.current.generation + i.budget),
      ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within visit.returned))

private theorem recorded_timeline {d i action attempts book key s t result}
    (frame : RecordedTraceFrame d i action attempts book key s)
    (ran : publishM (recordedSelector d i action attempts book) book key s = .ok result t) :
    Timeline d s t (recordedPublishVisits d i action attempts book key s) :=
  projected_publish_timeline frame.historical (fun hit => worker_timeline hit .same) ran

private theorem recorded_complete_timeline {d i action attempts book key x s t result}
    (frame : RecordedCompleteFrame d i action attempts book key x s)
    (ran : completeM (recordedSelector d i action attempts book) book key x s = .ok result t) :
    Timeline d s t (recordedCompleteVisits d i action attempts book key x s) :=
  projected_complete_timeline frame.historical (fun hit => worker_timeline hit .same) ran

/-- The owner-neutral selector prefix and suffix surround the unique inner
   worker used by the wire timeline, even on spool failure. -/
private theorem recorded_wrapper {d i action attempts book session q s t result}
    (frame : RecordedSelectorFrame d i action attempts book)
    (within : q.input.job < book.current.generation + i.budget)
    (ran : (recordedSelector d i action attempts book).modern session q s = .ok result t) :
    let visit := recordedVisit within ran
    OwnerContinues d s visit.start ∧ OwnerContinues d visit.finish t := by
  let visit := recordedVisit within ran
  have run := ran
  unfold recordedSelector recordedSelectionChecks NU8Selection.observedValidators at run
  dsimp only at run
  simp only [Nat.not_le.mpr within,↓reduceIte] at run
  obtain ⟨pair,_,prepared,after⟩ := returned_bind run
  unfold NU8Selection.observedModernPrepare at prepared
  obtain ⟨logs,u,allocated,prepared⟩ := returned_bind prepared
  obtain ⟨extra,v,documents,prepared⟩ := returned_bind prepared
  obtain ⟨_,w,entered,prepared⟩ := returned_bind prepared
  obtain ⟨_,y,fields,prepared⟩ := returned_bind prepared
  obtain ⟨_,z,documentsRead,prepared⟩ := returned_bind prepared
  have readDone := (EST.Out.ok.inj prepared).2
  subst z
  have allocEq := EST.Out.ok.inj (allocated.symm.trans visit.traceAllocated)
  obtain ⟨rfl,rfl⟩ := allocEq
  have extraEq := EST.Out.ok.inj (documents.symm.trans visit.documentsAllocated)
  obtain ⟨rfl,rfl⟩ := extraEq
  refine ⟨((frame.traceAlloc _).at_return allocated).trans ((frame.documentsAlloc _).at_return documents),?_⟩
  unfold NU8Selection.validators at entered
  dsimp only at entered
  simp only [Nat.not_le.mpr within,↓reduceIte] at entered
  have confirmed : OwnerContinues d visit.finish w := by
    cases localHash : d.providers.scripts.pq.mode.localHash with
    | true =>
      simp only [localHash, ↓reduceIte] at entered
      cases (EST.Out.ok.inj (visit.returned.symm.trans entered)).2
      exact .same
    | false =>
      simp only [localHash, Bool.false_eq_true, ↓reduceIte] at entered
      unfold NU8Selection.withTree at entered
      cases configured : d.providers.sapling.supervision with
      | none => simp only [configured] at entered; cases entered
      | some monitor =>
        simp only [configured] at entered
        obtain ⟨_,workerExit,worker,afterWorker⟩ := returned_bind entered
        obtain ⟨⟨⟩,_,confirmed,ret⟩ := returned_bind afterWorker
        have workerEq := (EST.Out.ok.inj (visit.returned.symm.trans worker)).2
        subst workerExit
        cases ret
        exact (frame.confirmation localHash configured).at_return confirmed
  obtain ⟨saved,_,recorded,after⟩ := returned_bind after
  have tail := confirmed.trans (((frame.fields _ _).at_return fields).trans
    (((frame.documents _ _).at_return documentsRead).trans ((frame.spool _ _).at_return recorded)))
  cases saved
  · obtain ⟨⟨⟩,_,closed,ret⟩ := returned_bind after
    cases ret
    exact tail.trans ((frame.close _).at_return (show recordedClose d.providers _ = .ok () _ from closed))
  · cases after
    exact tail

private theorem recorded_preflight {d i action attempts book session q s t result log}
    (budget : book.current.generation + i.budget ≤ q.input.job)
    (ran : (RecordedSelectorWorker d i action attempts book) session log q s = .ok result t) : t = s := by
  change (recordedSelector d i action attempts book).modern session q s = _ at ran
  unfold recordedSelector recordedSelectionChecks NU8Selection.observedValidators at ran
  dsimp only at ran
  simp only [budget,↓reduceIte] at ran
  exact (EST.Out.ok.inj ran).2.symm

inductive RecordedVisitCharges (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) :
    List (Visit d (RecordedSelectorWorker d i action attempts book)) → List Charge → Prop where
  | nil : RecordedVisitCharges d i action attempts book [] []
  | preflight {v vs cs} (budget : book.current.generation + i.budget ≤ v.q.input.job)
      (rest : RecordedVisitCharges d i action attempts book vs cs) : RecordedVisitCharges d i action attempts book (v :: vs) cs
  | reached {v vs cs rest} (within : v.q.input.job < book.current.generation + i.budget)
      (frame : ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within v.returned)))
      (actual : CommandCharges d (reachedRecordedWorkerWire frame) cs)
      (tail : RecordedVisitCharges d i action attempts book vs rest) : RecordedVisitCharges d i action attempts book (v :: vs) (cs ++ rest)

private theorem recorded_accounted {d i action attempts book s t vs}
    (frame : RecordedSelectorFrame d i action attempts book)
    (flow : Timeline d s t (worker := RecordedSelectorWorker d i action attempts book) vs)
    (entered : ∀ visit ∈ vs, ∀ (within : visit.q.input.job < book.current.generation + i.budget),
      ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within visit.returned))) :
    ∃ cs, RecordedVisitCharges d i action attempts book vs cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  induction flow with
  | nil gap => exact ⟨[],.nil,.empty gap⟩
  | @cons _ _ _ hit gap _ ih =>
    obtain ⟨ys,observed,later⟩ := ih (fun _ mem => entered _ (List.mem_cons_of_mem _ mem))
    by_cases within : hit.q.input.job < book.current.generation + i.budget
    · let actual := recordedVisit (d := d) (i := i) (book := book) within hit.returned
      have framed := entered hit List.mem_cons_self within
      obtain ⟨first,last⟩ := recorded_wrapper frame within hit.returned
      have debits := (recorded_worker_wire_timeline framed).charges framed
      change ∃ cs, CommandCharges d (reachedRecordedWorkerWire framed) cs ∧
        (d.lock.state actual.start).Charges (d.lock.state (workerExit
          (recordedAttempt d.providers hit.session actual.traces actual.emit action hit.q actual.start))) cs at debits
      rw [actual.returned] at debits
      obtain ⟨xs,reached,charged⟩ := debits
      exact ⟨xs ++ ys,.reached within framed reached observed,
        (charged.frame (gap.trans first) last).append later⟩
    · have noCall := recorded_preflight (Nat.le_of_not_gt within) hit.returned
      exact ⟨ys,.preflight (Nat.le_of_not_gt within) observed,
        later.frame (by simpa only [noCall] using gap) .same⟩

/-- Debit accounting for this exact recorded publication, whether it commits,
   refuses after speculative work, or is stale. -/
theorem recorded_publication_charges {d i action attempts book key s t result}
    (frame : RecordedTraceFrame d i action attempts book key s)
    (ran : publishM (recordedSelector d i action attempts book) book key s = .ok result t) :
    ∃ cs, RecordedVisitCharges d i action attempts book (recordedPublishVisits d i action attempts book key s) cs ∧
      (d.lock.state s).Charges (d.lock.state t) cs :=
  recorded_accounted frame.selector (recorded_timeline frame ran) frame.entered

/-- Count the actual recorded completion, including an accepted inner
    worker whose append failed, and a stale completion with no visits. -/
theorem recorded_completion_charges {d i action attempts book key x s t result}
    (frame : RecordedCompleteFrame d i action attempts book key x s)
    (ran : completeM (recordedSelector d i action attempts book) book key x s = .ok result t) :
    ∃ cs, RecordedVisitCharges d i action attempts book (recordedCompleteVisits d i action attempts book key x s) cs ∧
      (d.lock.state s).Charges (d.lock.state t) cs :=
  recorded_accounted frame.toRecordedSelectorFrame (recorded_complete_timeline frame ran) frame.entered

/-- Each paid row comes from the claim and retirement of the exact native
   worker, not from equality with a separately accepted result. -/
abbrev NativeRetirement (d : Deployment) {session q out s t logs emit}
    (_ : recordedAttempt d.providers session logs emit none q s = .ok (.ok out) t) :=
  ∀ mode (a : BatchReadback d.providers session d.handle q out),
    NU8BatchOwner.mode d.handle s = .ok (some mode) a.workerAt →
    a.traceLog = logs → a.workerDone = t → a.record = some emit →
    ∀ (r : Reached a) (wire : WireReached d.providers d.handle a.configuration _ r.answers.shielded),
      Framed d r wire

private theorem native_modern_fact {d m session logs emit q out s t}
    (ran : recordedAttempt d.providers session logs emit none q s = .ok (.ok out) t)
    (truth : WorkerExchanges d.providers m) (retirement : NativeRetirement d ran) :
    (Call.modern session q out).Facts m d.Paid := by
  rcases recorded_worker_readback_at ran with ⟨_,ordinary⟩ | ⟨h,mode,a,owned,entered,log,finish,sink⟩
  · obtain ⟨receipt⟩ := ordinary_configured_read_with_record ordinary
    exact Individual.fact (truth.ordinary receipt) _
  · have same := Option.some.inj (owned.symm.trans d.selected)
    subst h
    obtain ⟨r⟩ := a.reached
    obtain ⟨wire⟩ := r.wire
    exact ⟨(retirement mode a entered log finish sink r wire).paid, r.step (truth.charged d.handle d.selected a r)⟩

theorem recorded_historical_entered {d i attempts book session c x ok}
    (ran : Returned ((recordedSelector d i none attempts book).historical session c x) (.ok ok)) :
    NU8PedersenHistorical.HistoricalReturn i.old d.providers i.memo (book.current.generation + i.budget) none ok :=
  NU8PedersenHistorical.recorded_historical_returned (action := none) ran

theorem native_recorded_historical_entered {d i attempts book session c x ok}
    (compatibility : i.old.execution = none)
    (ran : Returned ((recordedSelector d i none attempts book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := d.providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo d.providers.localPedersen action sapling) false none c x) (.ok ok) := by
  cases recorded_historical_entered ran with
  | compatibility _ a b entered => exact ⟨a,b,entered⟩
  | selected mode _ => cases compatibility.symm.trans mode

/-- For a successful outer return the winning row must originate in the
   actual private worker. A refused splice cannot supply an accepted row. -/
abbrev NativeCallRetirement (d : Deployment) (i : Invocation) (attempts : Report.Attempts) (book : Book)
    (call : Call) (s t : World) (ran : call.Returns (recordedSelector d i none attempts book) s t) : Prop :=
  match call, ran with
  | .historical .., _ => True
  | .modern session q out, ran =>
    let observed := recordedSelectorEntered (show Returned
      ((recordedSelector d i none attempts book).modern session q) (.ok out) from ⟨s,t,ran⟩)
    ∀ u v (worker : recordedAttempt d.providers session observed.choose observed.choose_spec.choose none q u =
      .ok (.ok out) v), NativeRetirement d worker

/-- Interpret the actual historical attempt, after recovering its configured
    tree transports and the return that preceded its successful append. -/
abbrev NativeRecordedCallEvidence (d : Deployment) (i : Invocation) (attempts : Report.Attempts)
    (book : Book) (m : Meaning) (call : Call) (a w : World)
    (ran : call.Returns (recordedSelector d i none attempts book) a w) : Prop :=
  match call, ran with
  | .historical session c x ok, _ =>
    NU8PedersenHistorical.HistoricalReturn i.old d.providers i.memo (book.current.generation + i.budget) none ok →
      (Call.historical session c x ok).Facts m d.Paid
  | .modern session q out, ran =>
    WorkerExchanges d.providers m ∧ NativeCallRetirement d i attempts book (.modern session q out) a w ran

private theorem native_recorded_modern_fact {d i attempts book m session q out a w}
    (ran : (Call.modern session q out).Returns (recordedSelector d i none attempts book) a w)
    (modern : WorkerExchanges d.providers m)
    (retirement : NativeCallRetirement d i attempts book (.modern session q out) a w ran) :
    (Call.modern session q out).Facts m d.Paid := by
  let observed := recordedSelectorEntered (old := i.old) (providers := d.providers) (attempts := attempts)
    (memo := i.memo) (budget := book.current.generation + i.budget) (session := session) (q := q) (out := out)
    ⟨a,w,ran⟩
  obtain ⟨u,v,reached⟩ := observed.choose_spec.choose_spec
  exact native_modern_fact reached modern (retirement u v reached)

private theorem native_recorded_fact {d i attempts book m call a w}
    (ran : call.Returns (recordedSelector d i none attempts book) a w)
    (evidence : NativeRecordedCallEvidence d i attempts book m call a w ran) : call.Facts m d.Paid := by
  cases call with
  | historical session c x ok =>
    exact evidence (recorded_historical_entered (d := d) (i := i) (attempts := attempts) (book := book)
      (session := session) ⟨a,w,ran⟩)
  | modern => exact native_recorded_modern_fact ran evidence.1 evidence.2

theorem native_recorded_completion {d i attempts m root book key x s t result}
    (prior : LiveBook.Sound m root d.Paid book)
    (ran : completeM (recordedSelector d i none attempts book) book key x s = .ok result t)
    (evidence : ∀ call a w (hit : CompleteCall (recordedSelector d i none attempts book) book key x s t call a w),
      NativeRecordedCallEvidence d i attempts book m call a w hit.returns) :
    LiveBook.Sound m root d.Paid result.1 :=
  LiveBook.completeIO prior ran fun call a w hit => native_recorded_fact hit.returns (evidence call a w hit)

/-- Preserve the prior live book through the actual streamed native replay.
   Only successful reached calls need a source interpretation; charges of
   refused checks are obtained separately from `RecordedTraceFrame`. -/
theorem native_recorded_retention {d i attempts m root book key s t result}
    (prior : LiveBook.Sound m root d.Paid book)
    (ran : publishM (recordedSelector d i none attempts book) book key s = .ok result t)
    (modern : WorkerExchanges d.providers m)
    (historical : ∀ {session c x} {ok : Chain.Historical.Branch.Checked c x},
      Returned ((recordedSelector d i none attempts book).historical session c x) (.ok ok) →
      (Call.historical session c x ok).Facts m d.Paid)
    (retirement : ∀ call a w (hit : PublishCall (recordedSelector d i none attempts book) book key s t call a w),
      NativeCallRetirement d i attempts book call a w hit.returns) :
    LiveBook.Sound m root d.Paid result.book ∧
      (result.status = .published → Publication.Supported d m root (.selection book key result)) := by
  apply LiveBook.publishIO prior ran
  intro call a w hit
  cases call with
  | historical session c x ok =>
    exact historical (session := session) ⟨a,w,hit.returns⟩
  | modern session q out =>
    exact native_recorded_modern_fact hit.returns modern (retirement (.modern session q out) a w hit)

abbrev ActionCallRetirement (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) (call : Call) (s t : World)
    (ran : call.Returns (recordedSelector d i (some check) attempts book) s t) : Prop :=
  match call, ran with
  | .historical .., _ => True
  | .modern session q out, ran =>
    let observed := recordedSelectorEntered (show Returned
      ((recordedSelector d i (some check) attempts book).modern session q) (.ok out) from ⟨s,t,ran⟩)
    ∀ u v, recordedAttempt d.providers session observed.choose observed.choose_spec.choose (some check) q u =
      .ok (.ok out) v →
      ∀ (entered : ActionEntered d check session observed.choose q out u v (some observed.choose_spec.choose)),
        entered.Frame

private def PaidCall (d : Deployment) (call : Call) : Prop :=
  match call with
  | .historical .. => True
  | .modern _ _ out => ∀ e ∈ out.assurance.entries, d.Paid e

private theorem action_paid_call {d i check attempts book call a w}
    {ran : call.Returns (recordedSelector d i (some check) attempts book) a w}
    (frame : ActionCallRetirement d i check attempts book call a w ran) : PaidCall d call := by
  cases call with
  | historical => exact trivial
  | modern session q out =>
    let observed := recordedSelectorEntered (old := i.old) (providers := d.providers) (action := some check)
      (attempts := attempts) (memo := i.memo) (budget := book.current.generation + i.budget)
      (session := session) (q := q) (out := out) ⟨a,w,ran⟩
    obtain ⟨u,v,reached⟩ := observed.choose_spec.choose_spec
    obtain ⟨entered⟩ := action_record_entered_exists (d := d) reached
    exact entered.paid (frame u v reached entered)

/-- Payment for the current image and every real rewound prefix. Local
   historical receipts need not satisfy the native-only `LiveBook.Sound`. -/
inductive RewindPaid (d : Deployment) : Path → Prop where
  | origin {image} (rows : ∀ e ∈ image.batchEntries, d.Paid e) : RewindPaid d ⟨image,[]⟩
  | next {c x} (ok : Checked c x) (before : RewindPaid d c.active)
      (rows : ∀ e ∈ ok.image.batchEntries, d.Paid e) : RewindPaid d (install ok).active

private theorem RewindPaid.current {d p} (paid : RewindPaid d p) :
    ∀ e ∈ p.image.batchEntries, d.Paid e := by
  cases paid with
  | origin rows | next _ _ rows => exact rows

private theorem RewindPaid.rewind {d p session g keys base}
    (paid : RewindPaid d p) (cut : rewind session g p keys = .ok base) : RewindPaid d base := by
  induction keys generalizing p with
  | nil => cases cut; exact paid
  | cons key more ih =>
    cases paid with
    | origin => simp [Zcash.Experimental.NU8.Selection.rewind,Zcash.Chain.Retained.rewind,pop] at cut
    | @next c x ok prior rows =>
      by_cases good : c.session = session ∧ c.generation < g ∧ x.rank = key
      · exact ih prior (by
          simpa [Zcash.Experimental.NU8.Selection.rewind,Zcash.Chain.Retained.rewind,pop,install,Selection.before,good]
            using cut)
      · simp [Zcash.Experimental.NU8.Selection.rewind,Zcash.Chain.Retained.rewind,pop,install,Selection.before,good] at cut

private theorem paid_prior {d check old memo root session p}
    (prior : NU8LocalAction.SelectedPath d check old memo root session p) : RewindPaid d p := by
  induction prior with
  | start => exact .origin (by simp [Image.batchEntries])
  | next _ ok _ entries ih => exact .next ok ih entries

private theorem pay_replayed {d v c xs next s t calls} (h : ReplayCalls v c xs next s t calls)
    (prior : RewindPaid d c.active) (paid : ∀ hit ∈ calls, PaidCall d hit.call) : RewindPaid d next.active := by
  induction h with
  | nil => exact prior
  | @cons c x xs child s u t call calls ok reached rest ih =>
    apply ih (.next ok prior ?_) (fun hit mem => paid hit (List.mem_cons_of_mem _ mem))
    have payment := paid _ List.mem_cons_self
    generalize ok.image = after at reached ⊢
    cases reached with
    | historical => simp [Image.batchEntries]
    | modern _ _ _ _ =>
      intro e mem
      rcases List.mem_append.mp mem with fresh | before
      · exact payment e fresh
      · exact prior.current e before

/-- Local retention records the original mode-aware worker observations.
   This has payment for every rewound prefix, and for all eligible or
   currently ineligible retained tips. -/
structure ActionRetained (d : Deployment) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Chain.Historical.Branch.Path) (i : Invocation) (book : Book) : Prop where
  rootHistory : NU8LocalAction.HistoryRoot d.providers check m root
  current : NU8LocalAction.Issued i.old d.providers check i.memo root book.current.session book.current.active
  tips : ∀ tip ∈ book.tips, NU8LocalAction.Issued i.old d.providers check i.memo root book.current.session tip.path
  paidCurrent : RewindPaid d book.current.active
  paidTips : ∀ tip ∈ book.tips, RewindPaid d tip.path

/-- Changing only the invocation's private log or budget does not relabel
   the originally retained validations. -/
theorem ActionRetained.reinvoke {d check m root i j book}
    (prior : ActionRetained d check m root i book) (historical : j.old = i.old) (memo : j.memo = i.memo) :
    ActionRetained d check m root j book :=
  ⟨prior.rootHistory,by simpa only [historical,memo] using prior.current,
    by simpa only [historical,memo] using prior.tips,prior.paidCurrent,prior.paidTips⟩

theorem action_retained_from_execution {d check m root i book prior origin s vs}
    (run : NU8LocalAction.LocalExecution d check m root i.old i.memo (.selection book) prior origin s vs) :
    ActionRetained d check m root i book := by
  have sound := run.sound.1
  exact ⟨sound.1,sound.2.current.issued,fun t mem => (sound.2.tips t mem).issued,
    paid_prior sound.2.current,fun t mem => paid_prior (sound.2.tips t mem)⟩

private theorem ActionRetained.reframe {d check m root i book next} (h : ActionRetained d check m root i book)
    (active : next.current.active = book.current.active) (session : next.current.session = book.current.session)
    (tips : next.tips = book.tips) : ActionRetained d check m root i next :=
  ⟨h.rootHistory,by simpa only [active,session] using h.current,
    by simpa only [session,tips] using h.tips,by simpa only [active] using h.paidCurrent,
    by simpa only [tips] using h.paidTips⟩

private theorem ActionRetained.receive {d check m root i b n next rank}
    (h : ActionRetained d check m root i b) (ran : Selection.receive b n = .ok (next,rank)) :
    ActionRetained d check m root i next := by
  unfold Selection.receive at ran
  split at ran
  · contradiction
  · split at ran
    · contradiction
    · have eq := congrArg Prod.fst (Except.ok.inj ran)
      cases result : Zcash.Chain.Historical.Selection.register b.journal n with
      | mk journal k =>
        simp only [register,result] at eq
        subst next
        exact h.reframe rfl rfl rfl

private theorem ActionRetained.detach {d check m root i b next rank}
    (h : ActionRetained d check m root i b) (ran : Selection.detach b rank = .ok next) :
    ActionRetained d check m root i next := by
  cases found : findTip b rank with
  | none => simp [Selection.detach,found,throw] at ran
  | some tip =>
    by_cases active : assess b.journal.limits b.current.active b.current.active = .checked
    · by_cases policy : assess b.journal.limits b.current.active tip.path = .checked
      · by_cases ancestor : cut b.current.active tip.path = tip.path.frames.length
        · cases cutAt : rewind b.current.session b.current.generation b.current.active
              (handles b.current.active tip.path) with
          | error e => simp [Selection.detach,found,active,policy,ancestor,cutAt,throw] at ran
          | ok base =>
            by_cases same : Matches base tip.path
            · simp [Selection.detach,found,active,policy,ancestor,cutAt,same,pure,Except.pure] at ran
              subst next
              exact ⟨h.rootHistory,h.current.rewind cutAt,h.tips,h.paidCurrent.rewind cutAt,h.paidTips⟩
            · simp [Selection.detach,found,active,policy,ancestor,cutAt,same,bind,Except.bind,throw] at ran
        · simp [Selection.detach,found,active,policy,ancestor,bind,Except.bind,throw] at ran
      · simp [Selection.detach,found,active,policy,bind,Except.bind,throw] at ran
    · simp [Selection.detach,found,active,bind,Except.bind,throw] at ran

theorem action_recorded_completion {d i check attempts m root book key x s t result}
    (prior : ActionRetained d check m root i book)
    (ran : completeM (recordedSelector d i (some check) attempts book) book key x s = .ok result t)
    (retirement : ∀ call a w (hit : CompleteCall (recordedSelector d i (some check) attempts book) book key x s t call a w),
      ActionCallRetirement d i check attempts book call a w hit.returns) :
    ActionRetained d check m root i result.1 := by
  unfold completeM at ran
  cases ready : checkedAt book key x with
  | error e => simp only [ready] at ran; cases ran; exact prior
  | ok parent =>
    simp only [ready] at ran
    obtain ⟨out,u,checked,returned⟩ := returned_bind ran
    cases out with
    | error e => cases returned; exact prior.reframe rfl rfl rfl
    | ok ok =>
      cases returned
      obtain ⟨_,_,_,mem,_,_⟩ := Registry.checkedAt_info ready
      obtain ⟨call,hit⟩ := LiveBook.checkCall checked
      have payment := action_paid_call (retirement call s _ ⟨parent,ok,ready,checked,rfl,rfl,hit⟩)
      have observed : ObservedEdge (recordedSelector d i (some check) attempts book)
          (parentAt book parent) x ok.image := by
        generalize ok.image = after at hit ⊢
        cases hit with
        | historical old lane ran => exact .historical old lane ⟨s,_,ran⟩
        | modern out lane empty ran => exact .modern out lane empty ⟨s,_,ran⟩
      have rows : ∀ e ∈ ok.image.batchEntries, d.Paid e := by
        generalize ok.image = after at hit ⊢
        cases hit with
        | historical => simp [Image.batchEntries]
        | modern out lane empty ran =>
          intro e seen
          rcases List.mem_append.mp seen with fresh | before
          · exact payment e fresh
          · exact (prior.paidTips parent mem).current e before
      refine ⟨prior.rootHistory,prior.current,?_,prior.paidCurrent,?_⟩
      · intro tip found
        rcases List.mem_cons.mp found with rfl | earlier
        · exact .recorded (prior.tips parent mem) ok observed
        · exact prior.tips tip earlier
      · intro tip found
        rcases List.mem_cons.mp found with rfl | earlier
        · exact .next ok (prior.paidTips parent mem) rows
        · exact prior.paidTips tip earlier

/-- Payment is independent of historical primitive authority. A historical
visit spends no modern ticket; each modern visit supplies its own actual
retirement and the rewind restores only the validated prior prefix. -/
theorem action_recorded_paid {d i check attempts book key s t result}
    (prior : RewindPaid d book.current.active)
    (eligiblePaid : ∀ tip ∈ eligible book, RewindPaid d tip.path)
    (ran : publishM (recordedSelector d i (some check) attempts book) book key s = .ok result t)
    (retirement : ∀ call a w (hit : PublishCall (recordedSelector d i (some check) attempts book) book key s t call a w),
      ActionCallRetirement d i check attempts book call a w hit.returns)
    (success : result.status = .published) :
    RewindPaid d result.book.current.active ∧ ∀ e ∈ LiveBook.entries book result, d.Paid e := by
  unfold publishM at ran
  cases picked : nominate book with
  | error err => simp only [picked] at ran; cases ran; cases success
  | ok selected =>
    by_cases own : key = ticket book selected
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      obtain ⟨failure,_,bookEq⟩ := Atomic.finish_success success
      obtain ⟨base,next,calls,cut,replayed,installed⟩ := LiveBook.switchCalls switched failure
      have retainedPaid := pay_replayed replayed (prior.rewind cut)
        (fun hit mem => action_paid_call
          (retirement hit.call hit.start hit.finish ⟨selected,base,next,calls,picked,own,cut,replayed,mem⟩))
      have activeEq : (finish book selected out).book.current.active = next.active := by
        rw [congrArg Book.current bookEq,installed]; split <;> rfl
      have paid := activeEq ▸ retainedPaid
      refine ⟨paid,?_⟩
      intro e mem
      rcases List.mem_append.mp mem with winner | contender
      · exact paid.current e winner
      · obtain ⟨tip,member,seen⟩ := List.mem_flatMap.mp contender
        exact (eligiblePaid tip member).current e seen
    · simp only [picked,own,↓reduceIte] at ran
      cases ran
      cases success

/-- Restore the paid and qualified local Action conclusions on the actual
   recorded worker, using its mode-aware retained observations rather than
   requiring native historical receipts. -/
theorem action_recorded_retention {d i check attempts m root book key s t result}
    (prior : ActionRetained d check m root i book)
    (ran : publishM (recordedSelector d i (some check) attempts book) book key s = .ok result t)
    (laws : NU8LocalAction.PublicationLaws i.old d.providers check m i.memo)
    (retirement : ∀ call a w (hit : PublishCall (recordedSelector d i (some check) attempts book) book key s t call a w),
      ActionCallRetirement d i check attempts book call a w hit.returns)
    (success : result.status = .published) :
    ActionRetained d check m root i result.book ∧
      NU8LocalAction.LocalSupported d check m root (.selection book key result) := by
  have qualified : ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation) →
      NU8LocalAction.SelectionValid d check m book key result :=
    NU8LocalAction.recorded_publication laws prior.rootHistory prior.current
      (fun tip mem => prior.tips tip (Registry.eligible_iff.mp mem).1) ⟨s,t,ran⟩ success
  obtain ⟨tip,base,next,_,_,cut,observed,installed,_,_⟩ := Zcash.Experimental.NU8.Selection.publishIO ran success
  obtain ⟨currentPaid,retainedPaid⟩ := action_recorded_paid prior.paidCurrent
    (fun tip member => prior.paidTips tip (Registry.eligible_iff.mp member).1) ran retirement success
  have actual := NU8LocalAction.Issued.replayed_recorded observed (prior.current.rewind cut)
  have current : NU8LocalAction.Issued i.old d.providers check i.memo root book.current.session
      result.book.current.active := by rw [installed]; split <;> exact actual
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; cases success
  | ok selected =>
    by_cases own : key = ticket book selected
    · simp only [picked,own,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      obtain ⟨failure,_,bookEq⟩ := Atomic.finish_success success
      obtain ⟨_,_,_,_,replayed,installed⟩ := LiveBook.switchCalls switched failure
      have sessionEq : (finish book selected out).book.current.session = book.current.session := by
        rw [congrArg Book.current bookEq,installed]; split <;> exact replayed.session
      have tipsEq := congrArg Book.tips bookEq
      refine ⟨⟨prior.rootHistory,sessionEq.symm ▸ current,?_,currentPaid,?_⟩,retainedPaid,qualified⟩
      · simpa only [tipsEq,sessionEq] using prior.tips
      · simpa only [tipsEq] using prior.paidTips
    · simp only [picked,own,↓reduceIte] at ran
      cases ran
      cases success

private theorem rebuild_generation {v : Validators IO} {c n xs s t out}
    (ran : rebuildM v c n xs s = .ok out t) : c.generation ≤ Atomic.nextUnused out := by
  induction xs generalizing c n s t out with
  | nil =>
    simp only [rebuildM,Zcash.Chain.Retained.rebuildM] at ran
    cases ran
    exact Nat.le_refl _
  | cons x xs ih =>
    rw [rebuildM,Zcash.Chain.Retained.rebuildM] at ran
    obtain ⟨step,u,checked,rest⟩ := returned_bind ran
    cases step with
    | error e => cases rest; exact Nat.le_succ _
    | ok row => exact (Nat.le_succ _).trans (ih rest)

private theorem switch_generation {v : Validators IO} {c keys xs s t out}
    (ran : switchM v c keys xs s = .ok out t) : c.generation < out.published.generation := by
  unfold switchM Zcash.Chain.Retained.switchM at ran
  cases cut : Zcash.Experimental.NU8.Selection.rewind c.session c.generation c.active keys with
  | error e => simp only [cut] at ran; cases ran; exact Nat.lt_succ_self _
  | ok base =>
    simp only [cut] at ran
    obtain ⟨built,u,replayed,settled⟩ := returned_bind ran
    cases settled
    cases xs with
    | nil =>
      simp only [rebuildM,Zcash.Chain.Retained.rebuildM] at replayed
      cases replayed
      exact Nat.lt_succ_self _
    | cons x xs =>
      rw [rebuildM,Zcash.Chain.Retained.rebuildM] at replayed
      obtain ⟨step,w,checked,rest⟩ := returned_bind replayed
      cases step with
      | error e => cases rest; exact Nat.lt_succ_self _
      | ok row =>
        have bound := rebuild_generation rest
        cases built <;> exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) bound

private theorem plan_epoch {book : Book} {key : Ticket} (planned : plan book = .ok key) :
    key.owner.generation = book.current.generation := by
  unfold plan at planned
  cases chosen : nominate book with
  | error e => simp [chosen,Except.map] at planned
  | ok tip =>
    have same : ticket book tip = key := by simpa [chosen,Except.map] using planned
    exact same ▸ rfl

/-- A real live attempt consumes its selection epoch even if settlement
   refuses it. This is separate from the owner's per-opportunity debits. -/
theorem recorded_live_retires {v : Validators IO} {book key s t result}
    (planned : plan book = .ok key) (ran : publishM v book key s = .ok result t) :
    book.current.generation < result.book.current.generation := by
  unfold plan at planned
  cases picked : nominate book with
  | error e => simp [picked,Except.map] at planned
  | ok tip =>
    have same : ticket book tip = key := by simpa [picked,Except.map] using planned
    unfold publishM at ran
    simp only [picked,← same,↓reduceIte] at ran
    obtain ⟨out,u,switched,after⟩ := returned_bind ran
    cases after
    rw [Atomic.finish_generation]
    exact switch_generation switched

private theorem refusal_book {v : Validators IO} {book key s t result}
    (ran : publishM v book key s = .ok result t) (failed : result.status ≠ .published) :
    result.book = {book with current := {book.current with generation := result.book.current.generation}} := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; rfl
  | ok tip =>
    by_cases issued : key = ticket book tip
    · simp only [picked,issued,↓reduceIte] at ran
      obtain ⟨out,u,switched,after⟩ := returned_bind ran
      cases after
      cases rejected : out.failure with
      | some e => simp [finish,rejected]
      | none =>
        by_cases same : Matches out.published.active tip.path
        · exact (failed (by simp [finish,rejected,same])).elim
        · simp [finish,rejected,same]
    · simp only [picked,issued,↓reduceIte] at ran
      cases ran
      rfl

theorem ActionRetained.refused {d i check attempts m root book key s t result}
    (prior : ActionRetained d check m root i book)
    (ran : publishM (recordedSelector d i (some check) attempts book) book key s = .ok result t)
    (failed : result.status ≠ .published) :
    ActionRetained d check m root i result.book := by
  have kept := refusal_book ran failed
  rw [kept]
  exact ⟨prior.rootHistory,prior.current,prior.tips,prior.paidCurrent,prior.paidTips⟩

/-- A reused live key becomes stale on the exact returned book. Reusing it
   reaches no validator, produces no visits, and leaves the IO world intact. -/
theorem stale_after_recorded_attempt {v : Validators IO} {book key s t result} {d i check attempts}
    (planned : plan book = .ok key) (ran : publishM v book key s = .ok result t) :
    publishM (recordedSelector d i check attempts result.book) result.book key t = .ok ⟨result.book,.stale,0⟩ t ∧
      recordedPublishVisits d i check attempts result.book key t = [] := by
  have later := recorded_live_retires planned ran
  unfold publishM recordedPublishVisits projectedPublish
  cases found : nominate result.book with
  | error e => exact ⟨rfl,rfl⟩
  | ok tip =>
    have stale : key ≠ ticket result.book tip := by
      intro eq
      have old := plan_epoch planned
      rw [eq] at old
      exact (Nat.ne_of_lt later) old.symm
    simp only [stale,↓reduceIte]
    exact ⟨rfl,True.intro⟩

/-- Audit all real debits of a failed and fresh recorded attempt. The
   obsolete ticket between them changes neither the book nor the owner.
   Legal intervening owner actions need not be retried or erased. -/
theorem recorded_retry_charges {d failInvocation retryInvocation check failedAttempts freshAttempts book old fresh s u w t
    failed accepted} {owner : OwnedSession cap} {path : owner.Coordinates}
    (closed : Closed d path)
    (original : plan book = .ok old)
    (first : publishM (recordedSelector d failInvocation check failedAttempts book) book old s = .ok failed u)
    (failure : failed.status ≠ .published)
    (failFrame : RecordedTraceFrame d failInvocation check failedAttempts book old s)
    (between : OwnerContinues d u w)
    (retry : publishM (recordedSelector d retryInvocation check freshAttempts failed.book) failed.book fresh w = .ok accepted t)
    (retryFrame : RecordedTraceFrame d retryInvocation check freshAttempts failed.book fresh w)
    (remaining : OwnerContinues d t d.last) :
    failed.book.current.active = book.current.active ∧
    publishM (recordedSelector d retryInvocation check freshAttempts failed.book) failed.book old u =
      .ok ⟨failed.book,.stale,0⟩ u ∧
    recordedPublishVisits d retryInvocation check freshAttempts failed.book old u = [] ∧
    ∃ lost won,
      RecordedVisitCharges d failInvocation check failedAttempts book
        (recordedPublishVisits d failInvocation check failedAttempts book old s) lost ∧
      RecordedVisitCharges d retryInvocation check freshAttempts failed.book
        (recordedPublishVisits d retryInvocation check freshAttempts failed.book fresh w) won ∧
      (d.lock.state s).Charges (d.lock.state t) (lost ++ won) ∧
      (∀ a ∈ lost, ∀ b ∈ won, a.ticket.sequence < b.ticket.sequence) ∧
      ∀ c ∈ lost ++ won, ∃ entry : OwnedEntry, path.entries[c.ticket.sequence]? = some entry ∧
        entry.request = c.request := by
  obtain ⟨stale,empty⟩ := stale_after_recorded_attempt original first
    (d := d) (i := retryInvocation) (check := check) (attempts := freshAttempts)
  obtain ⟨lost,observedLost,debitedLost⟩ := recorded_publication_charges failFrame first
  obtain ⟨won,observedWon,debitedWon⟩ := recorded_publication_charges retryFrame retry
  have all := (debitedLost.frame .same between).append debitedWon
  exact ⟨congrArg (·.current.active) (refusal_book first failure),stale,empty,lost,won,observedLost,observedWon,all,
    (List.pairwise_append.mp all.ordered).2.2,fun c mem => closed.charged remaining (all.issued c mem).2⟩

/-- Each selection attempt retains its inputs and its actual entry world,
    including commands that reach no worker and commands whose spool fails. -/
inductive RecordedCommand where
  | complete (invocation : Invocation) (attempts : Report.Attempts) (book : Book)
      (key : Owner) (request : Request) (entry : World)
  | publish (invocation : Invocation) (attempts : Report.Attempts) (book : Book)
      (key : Ticket) (entry : World)

abbrev RecordedCommandCharges (d : Deployment) (action : Option NU8Acceptance.ActionCheck)
    (command : RecordedCommand) (cs : List Charge) : Prop :=
  match command with
  | .complete i attempts book key request s =>
    RecordedVisitCharges d i action attempts book (recordedCompleteVisits d i action attempts book key request s) cs
  | .publish i attempts book key s =>
    RecordedVisitCharges d i action attempts book (recordedPublishVisits d i action attempts book key s) cs

/-- Chronological charge projection, preserving the command boundaries even
    when a command has no visits or no reservations. -/
inductive RecordedPrefixCharges (d : Deployment) (action : Option NU8Acceptance.ActionCheck) :
    List RecordedCommand → List Charge → Prop where
  | nil : RecordedPrefixCharges d action [] []
  | snoc {trace : List RecordedCommand} : RecordedPrefixCharges d action trace xs → RecordedCommandCharges d action command ys →
      RecordedPrefixCharges d action (trace ++ [command]) (xs ++ ys)

abbrev RecordedRoot (d : Deployment) (action : Option NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Chain.Historical.Branch.Path) : Prop :=
  match action with
  | none => Chain.Historical.Branch.Certified (Zcash.Experimental.NU8.Selection.primitives m) root
  | some check => NU8LocalAction.HistoryRoot d.providers check m root

abbrev RecordedCallEvidence (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) (m : Meaning) (call : Call) (s t : World)
    (ran : call.Returns (recordedSelector d i action attempts book) s t) : Prop :=
  match action, ran with
  | none, ran => NativeRecordedCallEvidence d i attempts book m call s t ran
  | some check, ran => ActionCallRetirement d i check attempts book call s t ran

abbrev RecordedPublishExchanges (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (m : Meaning) : Prop :=
  match action with
  | none => True
  | some check => NU8LocalAction.PublicationLaws i.old d.providers check m i.memo

abbrev RecordedRetained (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (m : Meaning) (root : Chain.Historical.Branch.Path) (book : Book) : Prop :=
  match action with
  | none => LiveBook.Sound m root d.Paid book
  | some check => ActionRetained d check m root i book

abbrev RecordedSupported (d : Deployment) (action : Option NU8Acceptance.ActionCheck) (m : Meaning)
    (root : Chain.Historical.Branch.Path) (result : Publication) : Prop :=
  match action with
  | none => Publication.Supported d m root result
  | some check => NU8LocalAction.LocalSupported d check m root result

/-- An installed book and its actual recorded pre-history. The two selectors
    differ only by their immutable Action choice; logs, budgets and spools can
    change from one command to the next. Successes are newest first, recorded
    attempts oldest first. An intervening continuation cannot install a book
    or hide an issuance; mode changes retire the selection owner explicitly. -/
inductive RecordedPrefix (d : Deployment) (m : Meaning) (root : Chain.Historical.Branch.Path)
    (action : Option NU8Acceptance.ActionCheck) (old : BranchProbe.Providers)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) :
    Book → List Publication → World → World → List RecordedCommand → Prop where
  | start {s} {past : Chain.Historical.Branch.Controller}
      (limits : Chain.Historical.Selection.Limits) (same : past.active = root)
      (history : RecordedRoot d action m root) :
      RecordedPrefix d m root action old memo (Selection.start past d.handle.session limits) [] s s []
  | interleave {book xs origin s t trace}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (later : OwnerContinues d s t)
      (noReservations : (d.lock.state t).owner.issued.size = (d.lock.state s).owner.issued.size) :
      RecordedPrefix d m root action old memo book xs origin t trace
  | receive {book xs origin s trace notice next rank}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (ran : Selection.receive book notice = .ok (next,rank)) :
      RecordedPrefix d m root action old memo next xs origin s trace
  | detach {book xs origin s trace next rank}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (ran : Selection.detach book rank = .ok next) :
      RecordedPrefix d m root action old memo next xs origin s trace
  | configure {book xs origin s trace}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (limits : Chain.Historical.Selection.Limits) :
      RecordedPrefix d m root action old memo (Selection.configure book limits) xs origin s trace
  | cancel {book xs origin s trace}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace) :
      RecordedPrefix d m root action old memo (attempted book) xs origin s trace
  | mode {book xs origin s t trace mode}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (ran : NU8BatchOwner.setMode d.handle mode s = .ok () t) :
      RecordedPrefix d m root action old memo (attempted book) xs origin t trace
  | complete {book xs origin s t trace key request result}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (log : IO.Ref (Array Json)) (budget : Nat) (attempts : Report.Attempts)
      (frame : RecordedCompleteFrame d ⟨old,log,memo,budget⟩ action attempts book key request s)
      (ran : completeM (recordedSelector d ⟨old,log,memo,budget⟩ action attempts book) book key request s =
        .ok result t)
      (evidence : ∀ call a w
        (hit : CompleteCall (recordedSelector d ⟨old,log,memo,budget⟩ action attempts book) book key request s t call a w),
        RecordedCallEvidence d ⟨old,log,memo,budget⟩ action attempts book m call a w hit.returns) :
      RecordedPrefix d m root action old memo result.1 xs origin t
        (trace ++ [.complete ⟨old,log,memo,budget⟩ attempts book key request s])
  | publish {book xs origin s t trace key result}
      (prior : RecordedPrefix d m root action old memo book xs origin s trace)
      (log : IO.Ref (Array Json)) (budget : Nat) (attempts : Report.Attempts)
      (frame : RecordedTraceFrame d ⟨old,log,memo,budget⟩ action attempts book key s)
      (ran : publishM (recordedSelector d ⟨old,log,memo,budget⟩ action attempts book) book key s = .ok result t)
      (laws : result.status = .published → RecordedPublishExchanges d ⟨old,log,memo,budget⟩ action m)
      (evidence : result.status = .published → ∀ call a w
        (hit : PublishCall (recordedSelector d ⟨old,log,memo,budget⟩ action attempts book) book key s t call a w),
        RecordedCallEvidence d ⟨old,log,memo,budget⟩ action attempts book m call a w hit.returns) :
      RecordedPrefix d m root action old memo result.book (published book key result xs) origin t
        (trace ++ [.publish ⟨old,log,memo,budget⟩ attempts book key s])

theorem RecordedPrefix.accounted {d m root action old memo book xs origin s trace}
    (prior : RecordedPrefix d m root action old memo book xs origin s trace) :
    ∃ cs, RecordedPrefixCharges d action trace cs ∧ (d.lock.state origin).Charges (d.lock.state s) cs := by
  induction prior with
  | start => exact ⟨[],.nil,.empty .same⟩
  | interleave _ later _ ih =>
    obtain ⟨cs,observed,debited⟩ := ih
    exact ⟨cs,observed,debited.frame .same later⟩
  | receive _ _ ih | detach _ _ ih | configure _ _ ih | cancel _ ih => exact ih
  | mode _ ran ih =>
    obtain ⟨cs,observed,debited⟩ := ih
    exact ⟨cs,observed,debited.frame .same (d.lock.mode_history ran)⟩
  | complete _ _ _ _ frame ran _ ih =>
    obtain ⟨cs,observed,debited⟩ := ih
    obtain ⟨fresh,seen,charged⟩ := recorded_completion_charges frame ran
    exact ⟨cs ++ fresh,.snoc observed seen,debited.append charged⟩
  | publish _ _ _ _ frame ran _ _ ih =>
    obtain ⟨cs,observed,debited⟩ := ih
    obtain ⟨fresh,seen,charged⟩ := recorded_publication_charges frame ran
    exact ⟨cs ++ fresh,.snoc observed seen,debited.append charged⟩

private theorem RecordedRetained.start {d i action m past} (limits : Chain.Historical.Selection.Limits)
    (initial : RecordedRoot d action m past.active) :
    RecordedRetained d i action m past.active (Selection.start past d.handle.session limits) := by
  cases action with
  | none => exact LiveBook.sound_start _ _ initial
  | some check =>
    have paid : RewindPaid d ⟨⟨past.active,[]⟩,[]⟩ := .origin (by simp [Image.batchEntries])
    refine ⟨initial,.start,?_,paid,?_⟩
    · intro tip mem
      simp only [Selection.start,List.mem_singleton] at mem
      subst tip
      exact .start
    · intro tip mem
      simp only [Selection.start,List.mem_singleton] at mem
      subst tip
      exact paid

private theorem RecordedRetained.receive {d i action m root book notice next rank}
    (prior : RecordedRetained d i action m root book) (ran : Selection.receive book notice = .ok (next,rank)) :
    RecordedRetained d i action m root next := by
  cases action with
  | none => exact LiveBook.Sound.receive prior ran
  | some => exact ActionRetained.receive prior ran

private theorem RecordedRetained.detach {d i action m root book next rank}
    (prior : RecordedRetained d i action m root book) (ran : Selection.detach book rank = .ok next) :
    RecordedRetained d i action m root next := by
  cases action with
  | none => exact LiveBook.Sound.detach prior ran
  | some => exact ActionRetained.detach prior ran

private theorem RecordedRetained.reframe {d i action m root book next}
    (prior : RecordedRetained d i action m root book)
    (journalTips : next.journal.tips = book.journal.tips) (notices : next.journal.notices = book.journal.notices)
    (tips : next.tips = book.tips) (session : next.current.session = book.current.session)
    (active : next.current.active = book.current.active) : RecordedRetained d i action m root next := by
  cases action with
  | none => exact LiveBook.Sound.reframe prior journalTips notices tips session active
  | some => exact ActionRetained.reframe prior active session tips

private theorem RecordedRetained.reinvoke {d i j action m root book} (prior : RecordedRetained d i action m root book)
    (historical : j.old = i.old) (memo : j.memo = i.memo) : RecordedRetained d j action m root book := by
  cases action with
  | none => exact prior
  | some => exact ActionRetained.reinvoke prior historical memo

private theorem RecordedRetained.complete {d i action attempts m root book key x s t result}
    (prior : RecordedRetained d i action m root book)
    (ran : completeM (recordedSelector d i action attempts book) book key x s = .ok result t)
    (evidence : ∀ call a w (hit : CompleteCall (recordedSelector d i action attempts book) book key x s t call a w),
      RecordedCallEvidence d i action attempts book m call a w hit.returns) :
    RecordedRetained d i action m root result.1 := by
  cases action with
  | none => exact native_recorded_completion prior ran evidence
  | some => exact action_recorded_completion prior ran evidence

private theorem RecordedRetained.publish {d i action attempts m root book key s t result}
    (prior : RecordedRetained d i action m root book)
    (ran : publishM (recordedSelector d i action attempts book) book key s = .ok result t)
    (laws : result.status = .published → RecordedPublishExchanges d i action m)
    (evidence : result.status = .published → ∀ call a w
      (hit : PublishCall (recordedSelector d i action attempts book) book key s t call a w),
      RecordedCallEvidence d i action attempts book m call a w hit.returns) :
    RecordedRetained d i action m root result.book ∧
      (result.status = .published → RecordedSupported d action m root (.selection book key result)) := by
  by_cases ok : result.status = .published
  · cases action with
    | none =>
      exact LiveBook.publishIO prior ran fun call a w hit => native_recorded_fact hit.returns (evidence ok call a w hit)
    | some check =>
      obtain ⟨after,supported⟩ := action_recorded_retention prior ran (laws ok) (evidence ok) ok
      exact ⟨after,fun _ => supported⟩
  · refine ⟨?_,fun success => (ok success).elim⟩
    rw [refusal_book ran ok]
    exact RecordedRetained.reframe prior rfl rfl rfl rfl rfl

/-- The current and competing tips, and every prior successful publication,
    inherit payment and authorization evidence from the exact recorded calls
    that installed them. Failed and stale commands contribute no result
    evidence, but remain in the independently accounted trace. -/
theorem RecordedPrefix.sound {d m root action old memo book xs origin s trace}
    (prior : RecordedPrefix d m root action old memo book xs origin s trace)
    (log : IO.Ref (Array Json)) (budget : Nat) :
    RecordedRetained d ⟨old,log,memo,budget⟩ action m root book ∧
      (∀ previous ∈ xs, RecordedSupported d action m root previous) := by
  induction prior with
  | start limits same initial =>
    subst root
    exact ⟨RecordedRetained.start limits initial,by simp⟩
  | interleave _ _ _ ih => exact ih
  | receive _ ran ih => exact ⟨RecordedRetained.receive ih.1 ran,ih.2⟩
  | detach _ ran ih => exact ⟨RecordedRetained.detach ih.1 ran,ih.2⟩
  | configure _ _ ih | cancel _ ih | mode _ _ ih =>
    exact ⟨RecordedRetained.reframe ih.1 rfl rfl rfl rfl rfl,ih.2⟩
  | @complete book _ _ _ _ _ _ _ _ _ actualLog actualBudget _ _ ran evidence ih =>
    have before : RecordedRetained d ⟨old,actualLog,memo,actualBudget⟩ action m root book :=
      RecordedRetained.reinvoke ih.1 rfl rfl
    have after := RecordedRetained.complete before ran evidence
    exact ⟨RecordedRetained.reinvoke after rfl rfl,ih.2⟩
  | @publish book _ _ _ _ _ _ _ _ actualLog actualBudget _ _ ran laws evidence ih =>
    have before : RecordedRetained d ⟨old,actualLog,memo,actualBudget⟩ action m root book :=
      RecordedRetained.reinvoke ih.1 rfl rfl
    obtain ⟨after,supported⟩ := RecordedRetained.publish before ran laws evidence
    refine ⟨RecordedRetained.reinvoke after rfl rfl,?_⟩
    unfold published
    split
    · rename_i ok
      intro previous seen
      rcases List.mem_cons.mp seen with rfl | earlier
      · exact supported ok
      · exact ih.2 previous earlier
    · exact ih.2

theorem RecordedPrefix.charges {d m root action old memo book xs origin s trace} {owner : OwnedSession cap}
    {path : owner.Coordinates} (prior : RecordedPrefix d m root action old memo book xs origin s trace)
    (closed : Closed d path) (remaining : OwnerContinues d s d.last) :
    ∃ cs, RecordedPrefixCharges d action trace cs ∧ (d.lock.state origin).Charges (d.lock.state s) cs ∧
      ∀ c ∈ cs, ∃ entry : OwnedEntry, path.entries[c.ticket.sequence]? = some entry ∧ entry.request = c.request := by
  obtain ⟨cs,observed,debited⟩ := prior.accounted
  exact ⟨cs,observed,debited,fun c mem => closed.charged remaining (debited.issued c mem).2⟩

private theorem checkedAt_stale {book key x} (stale : key ≠ owner book) :
    checkedAt book key x = .error .stale := by
  unfold checkedAt
  simp only [stale,↓reduceIte]
  rfl

theorem recorded_stale_completion {d i action attempts book key x s}
    (stale : key ≠ owner book) :
    completeM (recordedSelector d i action attempts book) book key x s = .ok (book,.stale) s ∧
      recordedCompleteVisits d i action attempts book key x s = [] := by
  have check := checkedAt_stale (x := x) stale
  exact ⟨by simp only [completeM,check]; rfl,by simp only [recordedCompleteVisits,projectedComplete,check]⟩

private abbrev spoolRefusal : Failure := .operation .spool "attempt spool"

/-- Exact endpoints of an accepted private modern worker that the outer
    selector must refuse because its own spool rejected the diagnostic row. -/
structure RecordedSpoolRefusal (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : Report.Attempts) (book : Book) (session : Nat) (q : Scope) (s t : World) : Prop where
  within : q.input.job < book.current.generation + i.budget
  stopped : ∃ (out : Ready q) (row : Report.AttemptRecord) (u v : World),
    NU8Selection.observedModernPrepare i.old d.providers action id (fun _ => none) i.memo
      (book.current.generation + i.budget) session q s = .ok (.ok out,row) u ∧
    attempts.record row u = .ok false v ∧ recordedClose d.providers v = .ok () t

theorem RecordedSpoolRefusal.returned {d i action attempts book session q s t}
    (spool : RecordedSpoolRefusal d i action attempts book session q s t) :
    (recordedSelector d i action attempts book).modern session q s =
      .ok (.error (.operation .spool "attempt spool")) t := by
  obtain ⟨_,_,_,_,prepared,rejected,closed⟩ := spool.stopped
  unfold recordedSelector recordedSelectionChecks NU8Selection.observedValidators
  dsimp only
  simp only [Nat.not_le.mpr spool.within,↓reduceIte]
  change NU8Acceptance.close d.providers _ = _ at closed
  change EST.bind _ _ _ = _
  simp only [EST.bind,prepared]
  change EST.bind _ _ _ = _
  simp only [EST.bind,rejected,Bool.false_eq_true,↓reduceIte]
  change EST.bind _ _ _ = _
  simp only [EST.bind,closed]
  rfl

private theorem completion_spool_refusal {d i action attempts book parent x s t}
    (parentAtKey : checkedAt book (owner book) x = .ok parent)
    (lane : route parent.path.image = .ok .activation ∨ route parent.path.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (spool : RecordedSpoolRefusal d i action attempts book book.current.session
      (modernScope (parentAt book parent) x) s t) :
    checkM (recordedSelector d i action attempts book) (parentAt book parent) x s =
      .ok (.error (.modern spoolRefusal)) t ∧
    completeM (recordedSelector d i action attempts book) book (owner book) x s = .ok (attempted book,.blocked) t ∧
    recordedCompleteVisits d i action attempts book (owner book) x s =
      [⟨book.current.session,i.log,_,s,t,.error spoolRefusal,spool.returned⟩] := by
  have seen := spool.returned
  have parentSession : (parentAt book parent).session = book.current.session := rfl
  have checked : checkM (recordedSelector d i action attempts book) (parentAt book parent) x s =
      .ok (.error (.modern spoolRefusal)) t := by
    rcases lane with lane | lane <;>
      have routeAt : route (parentAt book parent).active.image = _ := lane
    all_goals
      simp only [checkM,routeAt,empty,↓reduceIte]
      change EST.bind _ _ _ = _
      simp only [EST.bind,parentSession,seen]
      rfl
  refine ⟨checked,?_,?_⟩
  · simp only [completeM,parentAtKey]
    change EST.bind _ _ _ = _
    simp only [EST.bind,checked]
    rfl
  · rcases lane with lane | lane <;>
      have routeAt : route (parentAt book parent).active.image = _ := lane
    all_goals
      simp only [recordedCompleteVisits,projectedComplete,parentAtKey,selectionVisit,routeAt,empty,↓reduceIte,
        recordedModernVisits]
      exact worker_visits (worker := RecordedSelectorWorker d i action attempts book) (log := i.log) seen

private theorem completeCall_absent {v : Validators IO} {book key x s t}
    {refusal : Selection.Refusal} {parent : Tip} (atKey : checkedAt book key x = .ok parent)
    (checked : checkM v (parentAt book parent) x s = .ok (.error refusal) t)
    {call a w} (hit : CompleteCall v book key x s t call a w) : False := by
  obtain ⟨_,_,chosen,ran,_,_,_⟩ := hit
  rw [atKey] at chosen
  cases chosen
  cases (EST.Out.ok.inj (checked.symm.trans ran)).1

private theorem recorded_singleton_nonempty {d i action attempts book}
    {visit : Visit d (RecordedSelectorWorker d i action attempts book)} {cs}
    (within : visit.q.input.job < book.current.generation + i.budget)
    (reserved : ∀ (frame : ScopedFailureFrame d (recordedSite (recordedVisit
      (d := d) (i := i) (book := book) within visit.returned))) ys,
        CommandCharges d (reachedRecordedWorkerWire frame) ys → ys ≠ [])
    (actual : RecordedVisitCharges d i action attempts book [visit] cs) : cs ≠ [] := by
  cases actual with
  | preflight budget _ => exact (Nat.not_le_of_lt within budget).elim
  | reached _ frame debited tail =>
    cases tail
    simpa only [List.append_nil] using reserved frame _ debited

/-- A paid private attempt can be blocked by its append; the same owner is
    stale on the installed return, while a fresh completion from that very
    world can succeed. Both commands' real reservations stay in one prefix. -/
theorem RecordedPrefix.spool_then_checked {d m root action old memo book xs origin s u t trace x parent next}
    (prior : RecordedPrefix d m root action old memo book xs origin s trace)
    (log : IO.Ref (Array Json)) (budget : Nat) (failed fresh : Report.Attempts)
    (atKey : checkedAt book (owner book) x = .ok parent)
    (lane : route parent.path.image = .ok .activation ∨ route parent.path.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (spool : RecordedSpoolRefusal d ⟨old,log,memo,budget⟩ action failed book book.current.session
      (modernScope (parentAt book parent) x) s u)
    (badFrame : RecordedCompleteFrame d ⟨old,log,memo,budget⟩ action failed book (owner book) x s)
    (reserved : ∀ (frame : ScopedFailureFrame d (recordedSite (recordedVisit (d := d)
      (i := ⟨old,log,memo,budget⟩) (book := book) spool.within spool.returned))) cs,
        CommandCharges d (reachedRecordedWorkerWire frame) cs → cs ≠ [])
    (goodFrame : RecordedCompleteFrame d ⟨old,log,memo,budget⟩ action fresh (attempted book)
      (owner (attempted book)) x u)
    (healthy : completeM (recordedSelector d ⟨old,log,memo,budget⟩ action fresh (attempted book))
      (attempted book) (owner (attempted book)) x u = .ok (next,.checked) t)
    (evidence : ∀ call a w (hit : CompleteCall (recordedSelector d ⟨old,log,memo,budget⟩ action fresh (attempted book))
      (attempted book) (owner (attempted book)) x u t call a w),
      RecordedCallEvidence d ⟨old,log,memo,budget⟩ action fresh (attempted book) m call a w hit.returns) :
    let first := RecordedCommand.complete ⟨old,log,memo,budget⟩ failed book (owner book) x s
    let stale := RecordedCommand.complete ⟨old,log,memo,budget⟩ fresh (attempted book) (owner book) x u
    let second := RecordedCommand.complete ⟨old,log,memo,budget⟩ fresh (attempted book) (owner (attempted book)) x u
    RecordedPrefix d m root action old memo next xs origin t (((trace ++ [first]) ++ [stale]) ++ [second]) ∧
    ∃ earlier lost won, lost ≠ [] ∧
      RecordedPrefixCharges d action (((trace ++ [first]) ++ [stale]) ++ [second]) (earlier ++ lost ++ won) ∧
      (d.lock.state origin).Charges (d.lock.state t) (earlier ++ lost ++ won) ∧
      (∀ a ∈ lost, ∀ b ∈ won, a.ticket.sequence < b.ticket.sequence) := by
  obtain ⟨checked,blocked,visits⟩ := completion_spool_refusal atKey lane empty spool
  have stale : owner book ≠ owner (attempted book) := by
    intro same
    have generation := congrArg Owner.generation same
    exact Nat.ne_of_lt (Nat.lt_succ_self book.current.generation) generation
  obtain ⟨staleRan,staleVisits⟩ := recorded_stale_completion (d := d) (i := ⟨old,log,memo,budget⟩)
    (action := action) (attempts := fresh) (x := x) (s := u) stale
  have staleAt := checkedAt_stale (x := x) stale
  have staleFrame : RecordedCompleteFrame d ⟨old,log,memo,budget⟩ action fresh (attempted book) (owner book) x u :=
    ⟨goodFrame.toRecordedSelectorFrame,fun _ mem => by simp [staleVisits] at mem⟩
  have afterBlock := prior.complete log budget failed badFrame blocked
    (fun _ _ _ hit => (completeCall_absent atKey checked hit).elim)
  have afterStale := afterBlock.complete log budget fresh staleFrame staleRan (fun _ _ _ hit => by
    obtain ⟨_,_,chosen,_,_,_,_⟩ := hit
    rw [staleAt] at chosen
    cases chosen)
  refine ⟨afterStale.complete log budget fresh goodFrame healthy evidence,?_⟩
  obtain ⟨earlier,history,priorDebit⟩ := prior.accounted
  obtain ⟨lost,failTrace,failCharges⟩ := recorded_completion_charges badFrame blocked
  obtain ⟨won,winTrace,winCharges⟩ := recorded_completion_charges goodFrame healthy
  have failedNonempty := recorded_singleton_nonempty spool.within reserved (visits ▸ failTrace)
  have staleTrace : RecordedCommandCharges d action
      (.complete ⟨old,log,memo,budget⟩ fresh (attempted book) (owner book) x u) [] := by
    change RecordedVisitCharges d ⟨old,log,memo,budget⟩ action fresh (attempted book) _ []
    rw [staleVisits]
    exact .nil
  have joint := failCharges.append winCharges
  exact ⟨earlier,lost,won,failedNonempty,
    by simpa only [List.append_nil] using (.snoc (.snoc (.snoc history failTrace) staleTrace)
      winTrace : RecordedPrefixCharges d action _ ((earlier ++ lost) ++ [] ++ won)),
    (priorDebit.append failCharges).append winCharges,(List.pairwise_append.mp joint.ordered).2.2⟩

end Zcash.Runtime.NU8Capacity.Selection
