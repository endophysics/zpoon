module

public import Zcash.Runtime.Historical.LocalHistorySpine
public import Zcash.Runtime.Historical.WorkerServed
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerDocument WorkerAttempt WorkerSelected WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Validation.Historical

/-- Readback is taken from each actual accepted invocation, before the next
source occurrence is entered. In particular it uses the newly recorded edge. -/
theorem checkedDelivery_readback {source ready checked limit checker} {observed additional : Edge → Prop}
    (step : CheckedDelivery ready checked source observed limit checker)
    (readback : ∀ c x (ok : Checked c x), Returned (checker c x) (.ok ok) → additional (recorded ok)) :
    CheckedDelivery ready checked source (fun e => observed e ∧ additional e) limit checker := by
  intro c x tail after s job bytes permitted live room
  obtain ⟨ok,t,ran,checked,child,seen⟩ := step c x tail after s job bytes permitted live room
  exact ⟨ok,t,ran,checked,child,seen,readback c x ok ⟨s,t,ran⟩⟩

theorem checkedDelivery_source {source : Source} {ready checked observed limit checker}
    (step : CheckedDelivery ready checked (fun before input after => source before input.source after)
      observed limit checker) :
    CheckedDelivery ready checked (fun before input after => source before input.source after)
      (fun e => source e.before e.source e.after ∧ observed e) limit checker := by
  intro c x tail after s job bytes permitted live room
  obtain ⟨ok,t,ran,checked,child,seen⟩ := step c x tail after s job bytes permitted live room
  refine ⟨ok,t,ran,checked,child,?_,seen⟩
  change source c.active.state x.source (install ok).active.state
  rwa [child]

theorem checkedDelivery_project {route : State → Candidate → State → Prop} {source : Source}
    {ready checked observed limit checker}
    (step : CheckedDelivery ready checked route observed limit checker)
    (projects : ∀ {before input after}, route before input after → source before input.source after) :
    CheckedDelivery ready checked route (fun e => source e.before e.source e.after ∧ observed e) limit checker := by
  intro c x tail after s job bytes permitted live room
  obtain ⟨ok,t,ran,checked,child,seen⟩ := step c x tail after s job bytes permitted live room
  refine ⟨ok,t,ran,checked,child,?_,seen⟩
  change source c.active.state x.source (install ok).active.state
  rw [child]
  exact projects permitted

/-- The non-retained worker's actual `switchM` append arm, including the
successfully spooled attempts. The source itinerary is arbitrary finite;
no preparation or success of any subsequent attempt is a premise. -/
theorem checked_cut {source ready checked observed checker c blocks final s job bytes rows context spool failed}
    (route : Itinerary source c.active.state blocks final)
    (step : CheckedDelivery (Live ready HistoryStaged.jobBound (rows.quota bytes))
      (fun input => Live (checked input) HistoryStaged.jobBound (rows.quota bytes)) source observed
      (c.generation + blocks.length) checker)
    (storage : AttemptStorage ready checked ⟨c,[],blocks,job,bytes,s⟩ rows checker context spool failed)
    (initial : ready c blocks job bytes s)
    (issuances : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = blocks.length) :
    At (switchM (persistAttempt context spool failed checker) c [] blocks) s (fun out t =>
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max blocks.length 1 ∧
      (∃ nextBytes, AttemptReady ready HistoryStaged.jobBound ⟨c,[],blocks,job,bytes,s⟩ rows checker context spool failed
        ⟨out.published.active,c.generation + blocks.length⟩ [] (job + blocks.length) nextBytes t) ∧
      ∃ fresh, Suffix c.active fresh out.published.active ∧ fresh.map Edge.source = blocks.map Candidate.source ∧
        ∀ edge ∈ fresh, observed edge) := by
  have run := switch_from_source (budget := blocks.length) (c := c) (keys := []) (base := c.active)
    (by rfl) route (CheckedDelivery.persisted step storage measured)
    ⟨WorkerResources.initialLive initial issuances (rows.initial_le bytes), _, AttemptPrefix.start rfl⟩
    (Nat.le_refl _)
  refine run.weaken ?_
  rintro _ _ ⟨live,ok,count,after,generation,fresh,path,originals,seen⟩
  exact ⟨ok,count,after,generation,live,fresh,path,originals,seen⟩

/-- The permitted incumbent and a nonempty eligible set cause the actual
selector to nominate a tip. Score and tie facts are proved separately on
those exact entries, not assumed for a detached successful ticket. -/
theorem nominate_of_eligible {book : Book}
    (incumbent : Permitted book.limits book.current.active book.current.active)
    (available : ∃ t, t ∈ eligible book) : ∃ tip, nominate book = .ok tip := by
  cases picked : winner book with
  | none =>
    obtain ⟨tip, member⟩ := available
    have empty : eligible book = [] := choose_none.mp picked
    rw [empty] at member
    contradiction
  | some tip => exact ⟨tip, by simp only [nominate, picked, assess_iff.mpr incumbent, ↓reduceIte]⟩

/-- The retained replay uses exactly the contender sources past the common
ancestor. It selects and spools the actual fresh occurrences, and does not
install the stored contender by assignment. -/
theorem choose_retained_checked {source : Source} {root providers equihash ready checked observed book tip s job bytes
    rows context spool failed}
    (functional : Functional source) (incumbent : SourceSpine source root book.current.active)
    (contenders : ∀ t ∈ eligible book, SourceSpine source root t.path ∧ SourceTotal t.path (score t))
    (nominated : nominate book = .ok tip)
    (step :
      let origin := ReplayOrigin.selected book tip job bytes s
      CheckedDelivery (Live ready HistoryStaged.jobBound (rows.quota bytes))
        (fun input => Live (checked input) HistoryStaged.jobBound (rows.quota bytes))
        (fun before input after => source before input.source after) observed origin.limit
        (attemptWith providers origin.limit (configured providers equihash true)))
    (storage :
      let origin := ReplayOrigin.selected book tip job bytes s
      AttemptStorage ready checked origin rows
        (attemptWith providers origin.limit (configured providers equihash true)) context spool failed)
    (initial : ∀ base, rewind book.current.generation book.current.active (handles book tip) = .ok base →
      ready ⟨base,book.current.generation⟩ (replacement book tip) job bytes s)
    (issuances : (replacement book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = (replacement book tip).length) :
    let origin := ReplayOrigin.selected book tip job bytes s
    let checker := attemptWith providers origin.limit (configured providers equihash true)
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      origin.limit book (ticket book tip)
    At choose s (fun out t => out.status = .published ∧ Matches out.book.current.active tip.path ∧
      Greatest book.tips book.limits book.current.active tip ∧ out.book.current.active.state = tip.path.state ∧
      out.progress = (replacement book tip).length ∧ out.book.current.generation =
        book.current.generation + max (replacement book tip).length 1 ∧
      out.book.tips = book.tips ∧ out.book.notices = book.notices ∧ out.book.revision = book.revision ∧
      (∃ nextBytes, AttemptReady ready HistoryStaged.jobBound origin rows checker context spool failed
        (origin.terminal out.book.current.active) [] (job + (replacement book tip).length) nextBytes t) ∧
      SourceSpine source root out.book.current.active ∧
      ∃ base fresh, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
        SourceSpine source root base ∧ base.records.length = cut book.current.active tip.path ∧
        Suffix base fresh out.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        ∀ edge ∈ fresh, observed edge) := by
  let origin := ReplayOrigin.selected book tip job bytes s
  have selected := (nomination nominated).1
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) selected
  obtain ⟨base, rewinded, common, length, route⟩ :=
    SourceSpine.replacement (source := source) functional incumbent (contenders tip best.1).1
  have sourceRoute (other : Path)
      (same : rewind book.current.generation book.current.active (handles book tip) = .ok other) :
      Route source other.state (replacement book tip) tip.path.state := by
    rw [← Except.ok.inj (rewinded.symm.trans same)]
    exact route
  have original := chooseRetained_from_source (realize := configured providers equihash false)
    (source := fun before input after => source before input.source after) (context := context) (spool := spool)
    (failed := failed) nominated ⟨root,_,incumbent.records⟩ sourceRoute (ConsensusEq.refl _)
    (CheckedDelivery.persisted (origin := origin) (checkedDelivery_source step) storage measured)
    (fun other h => ⟨WorkerResources.initialLive (initial other h) issuances (rows.initial_le bytes), _, .start h⟩)
  refine original.weaken ?_
  rintro out t ⟨remaining,published,matched,progress,generation,tips,notices,revision,other,fresh,restored,suffix,originals,seen⟩
  have rewoundEq := Except.ok.inj (rewinded.symm.trans restored)
  subst other
  have installed := route_of_suffix suffix (fun e mem => (seen e mem).1) originals
  have exactState := Route.deterministic (source := source) functional installed route
  exact ⟨published,matched,greatest_of_eligible_work (fun t mem => (contenders t mem).2) selected,
    exactState,progress,generation,tips,notices,revision,remaining,common.extend suffix (fun e mem => (seen e mem).1),
    base,fresh,restored,common,length,suffix,originals,fun e mem => (seen e mem).2⟩

private theorem stopped_at {checker : Checker IO} {c blocks progress stop}
    (ran : Returned (rebuildM checker c progress blocks) (.error stop)) :
    progress ≤ stop.progress ∧ stop.issued + progress = c.generation + stop.progress := by
  induction blocks generalizing c progress with
  | nil =>
    obtain ⟨_,_,impossible⟩ := ran
    cases impossible
  | cons x tail ih =>
    obtain ⟨s,t,ran⟩ := ran
    rw [rebuildM] at ran
    obtain ⟨answer,u,checked,rest⟩ := returned_bind ran
    cases answer with
    | error failure =>
      cases (EST.Out.ok.inj rest).1
      exact ⟨le_rfl,rfl⟩
    | ok accepted =>
      obtain ⟨advance,retired⟩ := ih (c := install accepted) (progress := progress + 1) ⟨u,t,rest⟩
      change stop.issued + (progress + 1) = c.generation + 1 + stop.progress at retired
      exact ⟨by omega,by omega⟩

/-- A private suffix refusal retains the actual pre-command path. Its
generation still includes every completed attempt and the refusing
occurrence; a failed rewind has no prefix and retires once. -/
theorem private_suffix_refused {checker : Checker IO} {c keys blocks out}
    (ran : Returned (switchM checker c keys blocks) out) (refused : out.failure ≠ none) :
    out.published.active = c.active ∧ out.published.generation = c.generation + out.progress + 1 := by
  refine ⟨switchM_refused ran refused,?_⟩
  obtain ⟨s,t,actual⟩ := ran
  unfold switchM at actual
  cases cut : rewind c.generation c.active keys with
  | error =>
    simp only [cut] at actual
    cases actual
    rfl
  | ok base =>
    simp only [cut] at actual
    obtain ⟨answer,u,entered,settled⟩ := returned_bind actual
    cases answer with
    | ok next =>
      cases settled
      exact (refused rfl).elim
    | error stop =>
      have index := (stopped_at (c := ⟨base,c.generation⟩) ⟨s,u,entered⟩).2
      cases settled
      change stop.issued + 0 = c.generation + stop.progress at index
      change stop.issued + 1 = c.generation + stop.progress + 1
      omega

/-- Failure in the private replay, including rejection of a mandatory
attempt append, keeps the incumbent and all existing contenders. -/
theorem choose_retained_refused {providers equihash context spool failed limit book key out}
    (actual : Returned (chooseRetained providers (configured providers equihash false)
      (persistAttempt context spool failed) limit book key) out) (refused : out.status ≠ .published) :
    out.book.current.active = book.current.active ∧ out.book.tips = book.tips :=
  publishM_refused actual refused

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
