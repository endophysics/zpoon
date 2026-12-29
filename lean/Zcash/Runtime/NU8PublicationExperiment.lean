module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Parallel.SpendBatch.PublicationProbability
public import Zcash.Runtime.NU8CommandTrace
public import Zcash.Runtime.NU8FailedCharges
public import Zcash.Runtime.NU8StrictVerdicts

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Chain.Historical.Branch (Path Controller Certified)
open Selection.LiveBook (CompleteCall PublishCall)

/-- The state installed by the two public publication interfaces. -/
inductive Machine where
  | acceptance (controller : Retained.Controller)
  | selection (book : Selection.Book)

inductive Publication where
  | acceptance (controller : Retained.Controller)
  | selection (before : Selection.Book) (ticket : Selection.Ticket) (result : Selection.Result)

@[expose] def Publication.entries : Publication → List OwnedEntry
  | .acceptance c => LivePath.entries c.active
  | .selection b _ result => Selection.LiveBook.entries b result

@[expose] def Publication.Valid (m : Meaning) (root : Path) : Publication → Prop
  | .acceptance c => ∃ xs, Chain m (embed root.state) xs c.active.state.view ∧
      xs.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source)
  | .selection b k result => Selection.LiveBook.Authorized m root b k result

@[expose] def Publication.events (x : Publication) := x.entries.map OwnedEntry.observation

@[expose] def Deployment.check (d : Deployment) (log : IO.Ref (Array Json)) :=
  selectedAttempt d.providers d.handle.session log

@[expose] def Deployment.Primitives (d : Deployment) (m : Meaning) {log}
    (hit : LivePath.CheckReturn (d.check log)) :=
  Interpreted m (d := d) (session := d.handle.session) (traces := log) hit.returned

@[expose] def issued (c : Retained.Outcome) (previous : List Publication) :=
  if c.failure.isNone then Publication.acceptance c.published :: previous else previous

@[expose] def published (b : Selection.Book) (k : Selection.Ticket) (r : Selection.Result)
    (previous : List Publication) :=
  if r.status = .published then Publication.selection b k r :: previous else previous

/-- A history of actual command equations, indexed by its initial and final
worlds, the installed machine, successful publications (newest first) and
*all* selected worker visits (oldest first). Failed commands can add visits
but never add a publication. Gaps admit legal intervening owner actions;
they cannot change a controller, reset a generation or restore a debit. -/
inductive Execution (d : Deployment) (m : Meaning) (root : Path) :
    Machine → List Publication → World → World → List (Visit d) → Prop where
  | acceptance {u} (initial : Fidelity m (embed root.state)) :
      Execution d m root (.acceptance (.start d.handle.session root.state)) [] u u []
  | selection {u} {past : Controller} (limits : Zcash.Chain.Historical.Selection.Limits)
      (same : past.active = root) (initial : Certified (Selection.primitives m) past.active) :
      Execution d m root (.selection (Selection.start past d.handle.session limits)) [] u u []
  | gap {state xs u s t vs} (prior : Execution d m root state xs u s vs)
      (later : (d.lock.state s).Continues (d.lock.state t)) : Execution d m root state xs u t vs
  | change {c xs keys inputs u s t out vs} (prior : Execution d m root (.acceptance c) xs u s vs)
      (log : IO.Ref (Array Json))
      (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
      (laws : ∀ hit ∈ (LivePath.switch_trace ran).choose, d.Primitives m hit) :
      Execution d m root (.acceptance out.published) (issued out xs) u t
        (vs ++ switchVisits d log c keys inputs s)
  | resume {c xs pending session generation input u s t out vs}
      (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Json))
      (ran : Retained.resumeM (d.check log) c pending session generation input s = .ok out t)
      (laws : ∀ hit ∈ (LivePath.resume_trace ran).choose, d.Primitives m hit) :
      Execution d m root (.acceptance out.published) (issued out xs) u t
        (vs ++ resumeVisits d log c pending session generation input s)
  | acceptanceMode {c xs u s t vs mode} (prior : Execution d m root (.acceptance c) xs u s vs)
      (ran : NU8BatchOwner.setMode d.handle mode s = .ok () t) :
      Execution d m root (.acceptance (RetainedCore.retire c)) xs u t vs
  | receive {b xs u s vs n next rank} (prior : Execution d m root (.selection b) xs u s vs)
      (ran : Selection.receive b n = .ok (next,rank)) : Execution d m root (.selection next) xs u s vs
  | detach {b xs u s vs next rank} (prior : Execution d m root (.selection b) xs u s vs)
      (ran : Selection.detach b rank = .ok next) : Execution d m root (.selection next) xs u s vs
  | configure {b xs u s vs} (prior : Execution d m root (.selection b) xs u s vs)
      (limits : Zcash.Chain.Historical.Selection.Limits) :
      Execution d m root (.selection (Selection.configure b limits)) xs u s vs
  | selectionMode {b xs u s t vs mode} (prior : Execution d m root (.selection b) xs u s vs)
      (ran : NU8BatchOwner.setMode d.handle mode s = .ok () t) :
      Execution d m root (.selection (Selection.attempted b)) xs u t vs
  | complete {b xs key request u s t result vs} (prior : Execution d m root (.selection b) xs u s vs)
      (i : Invocation) (frame : Invocation.TraceFrame d i b)
      (ran : Selection.completeM (i.validators d b) b key request s = .ok result t)
      (laws : ∀ call a w (hit : CompleteCall (i.validators d b) b key request s t call a w),
        i.Laws d m b call a w hit.returns) :
      Execution d m root (.selection result.1) xs u t (vs ++ completeVisits d i b key request s)
  | publish {b xs key u s t result vs} (prior : Execution d m root (.selection b) xs u s vs)
      (i : Invocation) (frame : Invocation.TraceFrame d i b)
      (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
      (laws : ∀ call a w (hit : PublishCall (i.validators d b) b key s t call a w),
        i.Laws d m b call a w hit.returns) :
      Execution d m root (.selection result.book) (published b key result xs) u t
        (vs ++ publishVisits d i b key s)

/-- The order and endpoints of the worker calls come from the command
semantics, independently of any receipt or reservation interpretation. -/
theorem Execution.timeline {d m root state xs u t vs} (run : Execution d m root state xs u t vs) :
    Timeline d u t vs := by
  induction run with
  | acceptance | selection => exact .nil .same
  | gap _ later ih => simpa only [List.append_nil] using ih.append (.nil later)
  | change _ log ran _ ih => exact ih.append (switch_timeline d (log := log) ran)
  | resume _ log ran _ ih => exact ih.append (resume_timeline d (log := log) ran)
  | receive _ _ ih | detach _ _ ih | configure _ _ ih => exact ih
  | selectionMode _ ran ih | acceptanceMode _ ran ih =>
    simpa only [List.append_nil] using ih.append (.nil (d.lock.mode_history ran))
  | complete _ _ frame ran _ ih => exact ih.append (complete_timeline d frame ran)
  | publish _ _ frame ran _ ih => exact ih.append (publish_timeline d frame ran)

/-- Refusal discards all speculative branch facts, not the execution of the
speculative calls. No authorization interpretation is needed to keep their
charges; a later retry starts at the advanced controller and final world. -/
theorem Execution.refusedSwitch {d m root c xs u s vs keys inputs out t}
    (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Json))
    (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
    (failure : out.failure ≠ none) :
    out.published.active = c.active ∧
      Execution d m root (.acceptance out.published) xs u t (vs ++ switchVisits d log c keys inputs s) := by
  have restore : ∀ seen, LivePath.Command (d.check log) c keys inputs s t out seen →
      out.published.active = c.active ∧ seen = [] := by
    intro seen trace
    cases trace with
    | refused _ same => exact ⟨same,rfl⟩
    | accepted _ _ success _ _ => exact (failure success).elim
  obtain ⟨same,noneSeen⟩ := restore _ (LivePath.switch_trace ran).choose_spec
  refine ⟨same,?_⟩
  have keep : issued out xs = xs := by simp [issued, failure]
  rw [← keep]
  exact prior.change log ran (by simp [noneSeen])

open NU8BatchOwner (Charge)

/-- Read/write isolation is required for these invocations only. -/
@[expose] def VisitFrames {d : Deployment} (vs : List (Visit d)) : Prop :=
  ∀ v ∈ vs, FailureFrame d v.session v.log v.q v.start

/-- For each visit, concatenate the full sequence of nested wire/owner
charges, regardless of the visit's result. There is no constructor to
skip a visit or to take only the entries on the published path. -/
inductive VisitCharges (d : Deployment) : List (Visit d) → List Charge → Prop where
  | nil : VisitCharges d [] []
  | cons {v : Visit d} {vs xs ys}
      (frame : FailureFrame d v.session v.log v.q v.start)
      (own : CommandCharges d (reachedWorkerWire frame) xs)
      (later : VisitCharges d vs ys) : VisitCharges d (v :: vs) (xs ++ ys)

private theorem Visit.debits {d : Deployment} (v : Visit d)
    (frame : FailureFrame d v.session v.log v.q v.start) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧
      (d.lock.state v.start).Charges (d.lock.state v.finish) cs :=
  (worker_wire_timeline frame v.returned).charges frame

theorem Timeline.accounted {d : Deployment} {s t vs} (flow : Timeline d s t vs)
    (frames : VisitFrames vs) :
    ∃ cs, VisitCharges d vs cs ∧ (d.lock.state s).Charges (d.lock.state t) cs := by
  induction flow with
  | nil gap => exact ⟨[], .nil, .empty gap⟩
  | cons gap tail ih =>
    have frame := frames _ (List.mem_cons.mpr (.inl rfl))
    obtain ⟨xs,actual,first⟩ := Visit.debits _ frame
    obtain ⟨ys,rest,last⟩ := ih (fun v mem => frames v (List.mem_cons_of_mem _ mem))
    exact ⟨xs ++ ys, .cons frame actual rest, (first.frame gap .same).append last⟩

/-- All fresh evaluations, including successful prefixes of a subsequently
refused switch or replay, have strictly increasing indices. A complete close
contains the corresponding exact request at each such index. -/
theorem Execution.charges {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    {m root state xs u t vs} (run : Execution d m root state xs u t vs)
    (closed : Closed d path) (frames : VisitFrames vs)
    (rest : (d.lock.state t).Continues (d.lock.state d.last)) :
    ∃ cs, VisitCharges d vs cs ∧ (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs,observed,debits⟩ := run.timeline.accounted frames
  exact ⟨cs,observed,debits,fun c mem => closed.charged rest (debits.issued c mem).2⟩

/-- In particular, even if a command contributes no publication, the
next command cannot reuse any reservation from its speculative prefix. -/
theorem Closed.retry_charges {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    (closed : Closed d path) {u v w t earlier later}
    (first : Timeline d u v earlier) (before : VisitFrames earlier)
    (gap : (d.lock.state v).Continues (d.lock.state w))
    (retry : Timeline d w t later) (after : VisitFrames later)
    (rest : (d.lock.state t).Continues (d.lock.state d.last)) :
    ∃ xs ys, VisitCharges d earlier xs ∧ VisitCharges d later ys ∧
      (∀ a ∈ xs, ∀ b ∈ ys, a.ticket.sequence < b.ticket.sequence) ∧
      ∀ c ∈ xs ++ ys, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨xs,prior,left⟩ := first.accounted before
  obtain ⟨ys,fresh,right⟩ := retry.accounted after
  have joint := (left.frame .same gap).append right
  exact ⟨xs,ys,prior,fresh,(List.pairwise_append.mp joint.ordered).2.2,
    fun c mem => closed.charged rest (joint.issued c mem).2⟩

@[expose] def Machine.Sound (d : Deployment) (m : Meaning) (root : Path) : Machine → Prop
  | .acceptance c => Fidelity m (embed root.state) ∧ LivePath.Accepted m root d.Paid c.active
  | .selection b => Selection.LiveBook.Sound m root d.Paid b

@[expose] def Publication.Supported (d : Deployment) (m : Meaning) (root : Path) (x : Publication) :=
  (∀ e ∈ x.entries, d.Paid e) ∧ (¬ TranscriptBad x.events → x.Valid m root)

private theorem keep {d : Deployment} {m root log c keys inputs s t out seen xs}
    (prior : Machine.Sound d m root (.acceptance c))
    (known : ∀ x ∈ xs, Publication.Supported d m root x)
    (command : LivePath.Command (d.check log) c keys inputs s t out seen)
    (laws : ∀ hit ∈ seen, d.Primitives m hit) :
    Machine.Sound d m root (.acceptance out.published) ∧
      ∀ x ∈ issued out xs, Publication.Supported d m root x := by
  obtain ⟨start,history⟩ := prior
  have live := command.preserve history fun hit mem =>
    interpreted_fact (d := d) (session := d.handle.session) (traces := log) (ran := hit.returned) (laws hit mem)
  refine ⟨⟨start,live⟩,?_⟩
  unfold issued
  split
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨live.paid_entries,live.history_outside start⟩
    · exact known x old
  · exact known

/-- The branch and all eligible competitors are reached, paid for, and
certified outside their retained events. There is no premise about a
precomputed winning roster or coverage of any result by tickets. -/
theorem Execution.sound {d m root state xs u t vs} (run : Execution d m root state xs u t vs) :
    Machine.Sound d m root state ∧ ∀ x ∈ xs, Publication.Supported d m root x := by
  induction run with
  | acceptance initial => exact ⟨⟨initial,.root⟩,by simp⟩
  | selection limits same initial =>
    subst root
    exact ⟨Selection.LiveBook.sound_start _ _ initial,by simp⟩
  | change _ _ ran laws _ih => exact keep _ih.1 _ih.2 (LivePath.switch_trace ran).choose_spec laws
  | resume _ _ ran laws _ih => exact keep _ih.1 _ih.2 (LivePath.resume_trace ran).choose_spec laws
  | gap _ _ ih | acceptanceMode _ _ ih => exact ih
  | receive _ ran ih => exact ⟨Selection.LiveBook.Sound.receive ih.1 ran,ih.2⟩
  | detach _ ran ih => exact ⟨Selection.LiveBook.Sound.detach ih.1 ran,ih.2⟩
  | configure _ limits ih => exact ⟨Selection.LiveBook.Sound.configure ih.1 limits,ih.2⟩
  | selectionMode _ _ ih => exact ⟨Selection.LiveBook.Sound.reframe ih.1 rfl rfl rfl rfl rfl,ih.2⟩
  | complete _ _ _ ran laws ih =>
    exact ⟨Selection.LiveBook.completeIO ih.1 ran (fun call u w hit =>
      Invocation.fact (laws call u w hit)),ih.2⟩
  | publish _ _ _ ran laws ih =>
    obtain ⟨sound,facts⟩ := Selection.LiveBook.publishIO ih.1 ran
      (fun call u w hit => Invocation.fact (laws call u w hit))
    refine ⟨sound,?_⟩
    unfold published
    split
    · rename_i ok
      intro x mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact facts ok
      · exact ih.2 x old
    · exact ih.2

/-- Index the theorem directly by the successful worker publication call. -/
theorem Execution.greatest {d m root b xs key start s t result vs}
    (prior : Execution d m root (.selection b) xs start s vs)
    (i : Invocation) (frame : Invocation.TraceFrame d i b)
    (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w), i.Laws d m b call u w hit.returns)
    (ok : result.status = .published) :
    Publication.Supported d m root (.selection b key result) := by
  apply (prior.publish i frame ran laws).sound.2
  simp [published,ok]

/-- Public maximality and state consequence of the actual returned result. -/
theorem Execution.authorized {d m root b xs key start s t result vs}
    (prior : Execution d m root (.selection b) xs start s vs)
    (i : Invocation) (frame : Invocation.TraceFrame d i b)
    (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w), i.Laws d m b call u w hit.returns)
    (ok : result.status = .published)
    (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    Selection.LiveBook.Authorized m root b key result :=
  (prior.greatest i frame ran laws ok).2 safe

/-- The selected acceptance path after any sequence of switches, resumes,
refusals and mode changes. The conclusion recovers the ordered originals. -/
theorem Execution.accepted {d m root c xs u t vs}
    (run : Execution d m root (.acceptance c) xs u t vs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) :
    ∃ steps, Chain m (embed root.state) steps c.active.state.view ∧
      steps.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source) := by
  obtain ⟨initial,history⟩ := run.sound.1
  exact history.history_outside initial safe

/-- An incorrect result from *any* of the actual command executions
compatible with this closed owner path. The path is not a trace containing
only the accepted or selected attempts. -/
@[expose] def Incorrect (m : Meaning) {session : OwnedSession cap} (path : session.Coordinates) : Prop :=
  ∃ (d : Deployment) (root : Path) (state : Machine) (xs : List Publication)
    (u t : World) (vs : List (Visit d)), Closed d path ∧ Execution d m root state xs u t vs ∧
    IncorrectPublication xs (Publication.Valid m root)

/-- Introduce the event in the probability bound from an actual incorrect
publication. No truth of a batch, or independence of the trials, is assumed. -/
theorem Execution.incorrect {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    {m root state xs u t vs} (run : Execution d m root state xs u t vs) (closed : Closed d path)
    {x : Publication} (hit : x ∈ xs) (wrong : ¬ x.Valid m root) : Incorrect m path :=
  ⟨d,root,state,xs,u,t,vs,closed,run,x,hit,wrong⟩

theorem incorrect_bad {m} {session : OwnedSession cap} {path : session.Coordinates}
    (wrong : Incorrect m path) : TranscriptBad path.observations := by
  obtain ⟨d,root,state,xs,u,t,vs,closed,run,x,member,wrong⟩ := wrong
  obtain ⟨paid,valid⟩ := run.sound.2 x member
  have bad : TranscriptBad x.events := Classical.byContradiction fun safe => wrong (valid safe)
  obtain ⟨o,seen,bad⟩ := bad
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp seen
  exact ⟨_,(closed.embedded (paid e found)).2,bad⟩

theorem worker_error_le (m : Meaning) (s : OwnedSession cap) {δ μ : ℚ}
    (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (Incorrect m) ≤ min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) :=
  (s.pathProbability_mono fun _ => incorrect_bad).trans (s.path_bad_le entropy transport coupling)

/-- Restarting either process adds a new budget; the next experiment may
be chosen after the entire previous path. -/
inductive LifetimeError (m : Meaning) : {limits : List SessionLimits} → {s : SequentialSessions limits} →
    s.Coordinates → Prop where
  | now {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      {path : s.Coordinates} (wrong : Incorrect m path) (tail : (next path).Coordinates) :
      LifetimeError m (.start path tail)
  | later {limit : SessionLimits} {s : OwnedSession limit.cap} {next : s.Coordinates → SequentialSessions rest}
      (path : s.Coordinates) {tail : (next path).Coordinates} (wrong : LifetimeError m tail) :
      LifetimeError m (.start path tail)

theorem worker_lifetime_error_le (m : Meaning) (s : SequentialSessions limits) (law : s.Law) :
    s.probability (LifetimeError m) ≤ min 1 (limits.map SessionLimits.errorCap).sum := by
  refine le_min (s.probability_le_one _) ((s.probability_mono ?_).trans (s.bad_le_sum law))
  intro path wrong
  clear law
  induction wrong with
  | now wrong tail =>
    obtain ⟨o,seen,bad⟩ := incorrect_bad wrong
    exact ⟨o,List.mem_append_left _ seen,bad⟩
  | later head wrong ih =>
    obtain ⟨o,seen,bad⟩ := ih
    exact ⟨o,List.mem_append_right _ seen,bad⟩

end Zcash.Runtime.NU8BatchPublication
