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
import all Zcash.Runtime.NU8FailedCharges
import all Zcash.Runtime.NU8LocalActionExperiment
import all Zcash.Runtime.NU8LocalActionSelected
import all Zcash.Experimental.NU8.Selection.LiveBook
import all Zcash.Experimental.NU8.Selection.Atomic

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Experimental.NU8 Acceptance Monetary
open Parallel.SpendBatch hiding Ticket
open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Selection.LiveBook (Call PublishCall ReplayCalls)
open NU8BatchPublication NU8MonetaryPublication
open NU8BatchOwner (Charge)

abbrev recordedSelector (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : NU8Report.Attempts) (book : Book) :=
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
    (attempts : NU8Report.Attempts) (book : Book) : Worker :=
  fun session _ => (recordedSelector d i action attempts book).modern session

@[no_expose] noncomputable def recordedPublishVisits (d : Deployment) (i : Invocation)
    (action : Option NU8Acceptance.ActionCheck) (attempts : NU8Report.Attempts)
    (book : Book) (key : Ticket) (s : World) : List (Visit d (RecordedSelectorWorker d i action attempts book)) :=
  projectedPublish (recordedSelector d i action attempts book)
    (fun session q atWorld => workerVisits d (RecordedSelectorWorker d i action attempts book) session i.log q atWorld)
    book key s

@[no_expose] def recordedClose := NU8Acceptance.close

/-- Only selector effects outside the entered worker are framed here.
   The worker has its own scoped frame, which enumerates the real owner calls. -/
structure RecordedTraceFrame (d : Deployment) (i : Invocation) (action : Option NU8Acceptance.ActionCheck)
    (attempts : NU8Report.Attempts) (book : Book) (key : Ticket) (entry : World) : Prop where
  historical : ∀ {session c x s t result},
    (recordedSelector d i action attempts book).historical session c x s = .ok result t → OwnerContinues d s t
  traceAlloc : ∀ s, PassiveAt d (IO.mkRef #[] : IO (IO.Ref (Array Json))) s
  documentsAlloc : ∀ s, PassiveAt d (IO.mkRef [] : IO (IO.Ref (List (String × NU8Report.Document)))) s
  confirmation : ∀ {monitor : NoteTree.Supervision} {s},
    d.providers.sapling.supervision = some monitor → PassiveAt d monitor.confirm s
  fields : ∀ (log : IO.Ref (Array Json)) s, PassiveAt d (log.get : IO _) s
  documents : ∀ (log : IO.Ref (List (String × NU8Report.Document))) s, PassiveAt d (log.get : IO _) s
  spool : ∀ row s, PassiveAt d (attempts.record row) s
  close : ∀ s, PassiveAt d (recordedClose d.providers) s
  entered : ∀ visit ∈ recordedPublishVisits d i action attempts book key entry,
    ∀ (within : visit.q.input.job < book.current.generation + i.budget),
      ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within visit.returned))

private theorem recorded_timeline {d i action attempts book key s t result}
    (frame : RecordedTraceFrame d i action attempts book key s)
    (ran : publishM (recordedSelector d i action attempts book) book key s = .ok result t) :
    Timeline d s t (recordedPublishVisits d i action attempts book key s) :=
  projected_publish_timeline frame.historical (fun hit => worker_timeline hit .same) ran

/-- The owner-neutral selector prefix and suffix surround the unique inner
   worker used by the wire timeline, even on spool failure. -/
private theorem recorded_wrapper {d i action attempts book key entry session q s t result}
    (frame : RecordedTraceFrame d i action attempts book key entry)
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
    obtain ⟨saved,_,recorded,after⟩ := returned_bind after
    have tail := ((frame.confirmation configured).at_return confirmed).trans
      (((frame.fields _ _).at_return fields).trans (((frame.documents _ _).at_return documentsRead).trans
        ((frame.spool _ _).at_return recorded)))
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
    (attempts : NU8Report.Attempts) (book : Book) :
    List (Visit d (RecordedSelectorWorker d i action attempts book)) → List Charge → Prop where
  | nil : RecordedVisitCharges d i action attempts book [] []
  | preflight {v vs cs} (budget : book.current.generation + i.budget ≤ v.q.input.job)
      (rest : RecordedVisitCharges d i action attempts book vs cs) : RecordedVisitCharges d i action attempts book (v :: vs) cs
  | reached {v vs cs rest} (within : v.q.input.job < book.current.generation + i.budget)
      (frame : ScopedFailureFrame d (recordedSite (recordedVisit (d := d) (i := i) (book := book) within v.returned)))
      (actual : CommandCharges d (reachedRecordedWorkerWire frame) cs)
      (tail : RecordedVisitCharges d i action attempts book vs rest) : RecordedVisitCharges d i action attempts book (v :: vs) (cs ++ rest)

private theorem recorded_accounted {d i action attempts book key entry s t vs}
    (frame : RecordedTraceFrame d i action attempts book key entry)
    (flow : Timeline d s t (worker := RecordedSelectorWorker d i action attempts book) vs)
    (included : vs ⊆ recordedPublishVisits d i action attempts book key entry) :
    ∃ cs, RecordedVisitCharges d i action attempts book vs cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  induction flow with
  | nil gap => exact ⟨[],.nil,.empty gap⟩
  | @cons _ _ _ hit gap _ ih =>
    obtain ⟨ys,observed,later⟩ := ih (fun _ mem => included (List.mem_cons_of_mem _ mem))
    by_cases within : hit.q.input.job < book.current.generation + i.budget
    · let actual := recordedVisit (d := d) (i := i) (book := book) within hit.returned
      have framed := frame.entered hit (included List.mem_cons_self) within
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
  recorded_accounted frame (recorded_timeline frame ran) (fun _ mem => mem)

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

theorem native_recorded_historical_entered {d i attempts book session c x ok}
    (ran : Returned ((recordedSelector d i none attempts book).historical session c x) (.ok ok)) :
    ∃ action sapling, Returned (BranchProbe.attemptWith {i.old with localSapling := d.providers.localSapling}
      (book.current.generation + i.budget)
      (NU8LocalAction.historicalTrees i.memo d.providers.localPedersen action sapling) false none c x) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold recordedSelector recordedSelectionChecks NU8Selection.observedValidators at ran
  dsimp only at ran
  obtain ⟨pair,_,prepared,ran⟩ := returned_bind ran
  unfold NU8Selection.observedHistoricalPrepare at prepared
  obtain ⟨logs,u,_,prepared⟩ := returned_bind prepared
  obtain ⟨result,v,entered,prepared⟩ := returned_bind prepared
  obtain ⟨_,_,_,prepared⟩ := returned_bind prepared
  have paired := (EST.Out.ok.inj prepared).1
  subst pair
  obtain ⟨saved,_,_,ran⟩ := returned_bind ran
  cases saved <;> cases ran
  exact nativeHistoricalEntered (providers := d.providers) (i := {i with log := logs}) (book := book) ⟨u,v,entered⟩

/-- For a successful outer return the winning row must originate in the
   actual private worker. A refused splice cannot supply an accepted row. -/
abbrev NativeCallRetirement (d : Deployment) (i : Invocation) (attempts : NU8Report.Attempts) (book : Book)
    (call : Call) (s t : World) (ran : call.Returns (recordedSelector d i none attempts book) s t) : Prop :=
  match call, ran with
  | .historical .., _ => True
  | .modern session q out, ran =>
    let observed := recordedSelectorEntered (show Returned
      ((recordedSelector d i none attempts book).modern session q) (.ok out) from ⟨s,t,ran⟩)
    ∀ u v (worker : recordedAttempt d.providers session observed.choose observed.choose_spec.choose none q u =
      .ok (.ok out) v), NativeRetirement d worker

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
    let observed := recordedSelectorEntered (old := i.old) (providers := d.providers) (attempts := attempts)
      (memo := i.memo) (budget := book.current.generation + i.budget) (session := session) (q := q) (out := out)
      ⟨a,w,hit.returns⟩
    obtain ⟨u,v,reached⟩ := observed.choose_spec.choose_spec
    exact native_modern_fact reached modern (retirement (.modern session q out) a w hit u v reached)

abbrev ActionCallRetirement (d : Deployment) (i : Invocation) (check : NU8Acceptance.ActionCheck)
    (attempts : NU8Report.Attempts) (book : Book) (call : Call) (s t : World)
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
      obtain ⟨base,next,calls,cut,replayed,installed⟩ := LiveBook.switchCalls switched failure
      have retainedPaid := pay_replayed replayed (prior.paidCurrent.rewind cut)
        (fun hit mem => action_paid_call
          (retirement hit.call hit.start hit.finish ⟨selected,base,next,calls,picked,own,cut,replayed,mem⟩))
      have activeEq : (finish book selected out).book.current.active = next.active := by
        rw [congrArg Book.current bookEq,installed]; split <;> rfl
      have sessionEq : (finish book selected out).book.current.session = book.current.session := by
        rw [congrArg Book.current bookEq,installed]; split <;> exact replayed.session
      have tipsEq := congrArg Book.tips bookEq
      have paid := activeEq ▸ retainedPaid
      refine ⟨⟨prior.rootHistory,sessionEq.symm ▸ current,?_,paid,?_⟩,?_,qualified⟩
      · simpa only [tipsEq,sessionEq] using prior.tips
      · simpa only [tipsEq] using prior.paidTips
      · intro e mem
        rcases List.mem_append.mp mem with winner | contender
        · exact paid.current e winner
        · obtain ⟨tip,eligible,seen⟩ := List.mem_flatMap.mp contender
          exact (prior.paidTips tip (Registry.eligible_iff.mp eligible).1).current e seen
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

end Zcash.Runtime.NU8Capacity.Selection
