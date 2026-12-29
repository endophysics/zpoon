module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Parallel.SpendBatch.PublicationProbability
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

def Publication.entries : Publication → List OwnedEntry
  | .acceptance c => LivePath.entries c.active
  | .selection b _ result => Selection.LiveBook.entries b result

def Publication.Valid (m : Meaning) (root : Path) : Publication → Prop
  | .acceptance c => ∃ xs, Chain m (embed root.state) xs c.active.state.view ∧
      xs.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source)
  | .selection b k result => Selection.LiveBook.Authorized m root b k result

def Publication.events (x : Publication) := x.entries.map OwnedEntry.observation

def Deployment.check (d : Deployment) (log : IO.Ref (Array Json)) :=
  selectedAttempt d.providers d.handle.session log

def Deployment.Primitives (d : Deployment) (m : Meaning) {log}
    (hit : LivePath.CheckReturn (d.check log)) :=
  Interpreted m (d := d) (session := d.handle.session) (traces := log) hit.returned

def issued (c : Retained.Outcome) (previous : List Publication) :=
  if c.failure.isNone then Publication.acceptance c.published :: previous else previous

def published (b : Selection.Book) (k : Selection.Ticket) (r : Selection.Result)
    (previous : List Publication) :=
  if r.status = .published then Publication.selection b k r :: previous else previous

/-- A finite history of actual command equations, newest publication first.
Each successful return retains its own policy. Administrative commands can
change the policy, generation and resources but not the installed choices.
World gaps admit other uses of the same handle; the *whole* ledger closes
once, after all commands. We do not postulate which publications occurred. -/
inductive Execution (d : Deployment) (m : Meaning) (root : Path) : Machine → List Publication → Prop where
  | acceptance (initial : Fidelity m (embed root.state)) :
      Execution d m root (.acceptance (.start d.handle.session root.state)) []
  | selection {past : Controller} (limits : Zcash.Chain.Historical.Selection.Limits)
      (same : past.active = root) (initial : Certified (Selection.primitives m) past.active) :
      Execution d m root (.selection (Selection.start past d.handle.session limits)) []
  | change {c xs keys inputs s t out} (prior : Execution d m root (.acceptance c) xs)
      (log : IO.Ref (Array Json))
      (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t) (span : Span d s t)
      (laws : ∀ hit ∈ (LivePath.switch_trace ran).choose, d.Primitives m hit) :
      Execution d m root (.acceptance out.published) (issued out xs)
  | resume {c xs pending session generation input s t out} (prior : Execution d m root (.acceptance c) xs)
      (log : IO.Ref (Array Json))
      (ran : Retained.resumeM (d.check log) c pending session generation input s = .ok out t) (span : Span d s t)
      (laws : ∀ hit ∈ (LivePath.resume_trace ran).choose, d.Primitives m hit) :
      Execution d m root (.acceptance out.published) (issued out xs)
  | retire {c xs} (prior : Execution d m root (.acceptance c) xs) :
      Execution d m root (.acceptance (RetainedCore.retire c)) xs
  | receive {b xs n next rank} (prior : Execution d m root (.selection b) xs)
      (ran : Selection.receive b n = .ok (next,rank)) : Execution d m root (.selection next) xs
  | detach {b xs next rank} (prior : Execution d m root (.selection b) xs)
      (ran : Selection.detach b rank = .ok next) : Execution d m root (.selection next) xs
  | reframe {b xs} {next : Selection.Book} (prior : Execution d m root (.selection b) xs)
      (journalTips : next.journal.tips = b.journal.tips) (notices : next.journal.notices = b.journal.notices)
      (tips : next.tips = b.tips) (session : next.current.session = b.current.session)
      (active : next.current.active = b.current.active) : Execution d m root (.selection next) xs
  | complete {b xs key request s t result} (prior : Execution d m root (.selection b) xs) (i : Invocation)
      (ran : Selection.completeM (i.validators d b) b key request s = .ok result t) (span : Span d s t)
      (laws : ∀ call u w (hit : CompleteCall (i.validators d b) b key request s t call u w),
        i.Laws d m b call u w hit.returns) : Execution d m root (.selection result.1) xs
  | publish {b xs key s t result} (prior : Execution d m root (.selection b) xs) (i : Invocation)
      (ran : Selection.publishM (i.validators d b) b key s = .ok result t) (span : Span d s t)
      (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w),
        i.Laws d m b call u w hit.returns) :
      Execution d m root (.selection result.book) (published b key result xs)

def Machine.Sound (d : Deployment) (m : Meaning) (root : Path) : Machine → Prop
  | .acceptance c => Fidelity m (embed root.state) ∧ LivePath.Accepted m root d.Paid c.active
  | .selection b => Selection.LiveBook.Sound m root d.Paid b

def Publication.Supported (d : Deployment) (m : Meaning) (root : Path) (x : Publication) :=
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
theorem Execution.sound {d m root state xs} (run : Execution d m root state xs) :
    Machine.Sound d m root state ∧ ∀ x ∈ xs, Publication.Supported d m root x := by
  induction run with
  | acceptance initial => exact ⟨⟨initial,.root⟩,by simp⟩
  | selection limits same initial =>
    subst root
    exact ⟨Selection.LiveBook.sound_start _ _ initial,by simp⟩
  | change _ _ ran _ laws _ih => exact keep _ih.1 _ih.2 (LivePath.switch_trace ran).choose_spec laws
  | resume _ _ ran _ laws _ih => exact keep _ih.1 _ih.2 (LivePath.resume_trace ran).choose_spec laws
  | retire _ ih => exact ih
  | receive _ ran ih => exact ⟨Selection.LiveBook.Sound.receive ih.1 ran,ih.2⟩
  | detach _ ran ih => exact ⟨Selection.LiveBook.Sound.detach ih.1 ran,ih.2⟩
  | reframe _ jt n tips session active ih =>
    exact ⟨Selection.LiveBook.Sound.reframe ih.1 jt n tips session active,ih.2⟩
  | complete _ _ ran _ laws ih =>
    exact ⟨Selection.LiveBook.completeIO ih.1 ran (fun call u w hit =>
      Invocation.fact (laws call u w hit)),ih.2⟩
  | publish _ _ ran _ laws ih =>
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
theorem Execution.greatest {d m root b xs key s t result} (prior : Execution d m root (.selection b) xs)
    (i : Invocation) (ran : Selection.publishM (i.validators d b) b key s = .ok result t) (span : Span d s t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w), i.Laws d m b call u w hit.returns)
    (ok : result.status = .published) :
    Publication.Supported d m root (.selection b key result) := by
  apply (prior.publish i ran span laws).sound.2
  simp [published,ok]

/-- Public maximality and state consequence of the actual returned result. -/
theorem Execution.authorized {d m root b xs key s t result} (prior : Execution d m root (.selection b) xs)
    (i : Invocation) (ran : Selection.publishM (i.validators d b) b key s = .ok result t) (span : Span d s t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w), i.Laws d m b call u w hit.returns)
    (ok : result.status = .published)
    (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    Selection.LiveBook.Authorized m root b key result :=
  (prior.greatest i ran span laws ok).2 safe

/-- The selected acceptance path after any sequence of switches, resumes,
refusals and mode changes. The conclusion recovers the ordered originals. -/
theorem Execution.accepted {d m root c xs} (run : Execution d m root (.acceptance c) xs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) :
    ∃ steps, Chain m (embed root.state) steps c.active.state.view ∧
      steps.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source) := by
  obtain ⟨initial,history⟩ := run.sound.1
  exact history.history_outside initial safe

/-- An incorrect result from *any* of the actual command executions
compatible with this closed owner path. The path is not a trace containing
only the accepted or selected attempts. -/
def Incorrect (m : Meaning) {session : OwnedSession cap} (path : session.Coordinates) : Prop :=
  ∃ (d : Deployment) (root : Path) (state : Machine) (xs : List Publication),
    Closed d path ∧
    Execution d m root state xs ∧ IncorrectPublication xs (Publication.Valid m root)

theorem incorrect_bad {m} {session : OwnedSession cap} {path : session.Coordinates}
    (wrong : Incorrect m path) : TranscriptBad path.observations := by
  obtain ⟨d,root,state,xs,closed,run,x,member,wrong⟩ := wrong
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
