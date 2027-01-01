module

public import Zcash.Runtime.Historical.BranchProbe
public import Zcash.Runtime.Historical.WorkerPublicationProofs
public import Zcash.Runtime.Historical.WorkerAttempt
public import Zcash.Runtime.Historical.WorkerResources
public import Zcash.Chain.Historical.SelectionProofs
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.WorkerDocumentProofs
import all Zcash.Runtime.ReportDocumentProofs
import all Zcash.Runtime.ReportSeries
import all Zcash.Runtime.ReportSeriesProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerSelected

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement

/-- Even an empty replay retires its generation, so the real command's
mandatory evidence function chooses an identity for this exact private book. -/
theorem selectedEvidence_some {run : SelectionProbe.Session} {result : Result} {key op outcome}
    (retired : run.book.current.generation < result.book.current.generation) :
    ∃ row, selectionEvidence run.book.current (some run) op outcome (publishTransition key result) = some row := by
  have changed := Nat.ne_of_gt retired
  simp [selectionEvidence, publishTransition, bne, changed]

/-- The state installed after an acknowledged `workPublish` is exactly the
chosen result, with its single-use ticket retired. -/
theorem selectedInstall_exact {run : SelectionProbe.Session} {result : Result} {key : Ticket}
    (published : result.status = .published) :
    let chosen := selectedInstall run.book.current (some run) (publishTransition key result) true
    chosen.controller = result.book.current ∧ chosen.selection = some ⟨result.book,none⟩ ∧ chosen.committed = true := by
  simp [selectedInstall, publishTransition, published]
  rfl

/-- The actual actor's mandatory-spool failure path retains the whole previous
record spine and comparison set while clearing the saved authorization. -/
theorem selectedInstall_refused (run : SelectionProbe.Session) (step : SelectionProbe.Transition) :
    let rejected := selectedInstall run.book.current (some run) step false
    rejected.controller.active = run.book.current.active ∧ rejected.committed = false ∧
      ∃ next, rejected.selection = some next ∧ next.saved = none ∧ next.book.tips = run.book.tips ∧
        next.book.notices = run.book.notices ∧ run.book.current.generation < next.book.current.generation := by
  dsimp only [selectedInstall, Bool.false_eq_true, ↓reduceIte, Option.map, Option.getD, Bool.false_and]
  refine ⟨rfl,rfl,_,rfl,rfl,rfl,rfl,?_⟩
  exact (rollback_keeps _ _).2.1

open WorkerDocument
open Zcash.Validation.Historical.HistoryStaged (jobBound)

/-- The final decision host supplies operations at this invocation's
exhausted replay cursor, for the canonical payload of its actual result. -/
def SelectedDecisionStorage (ready : ReplayState) (origin : ReplayOrigin) (rows : CommandRows)
    (spool : Attempts) (failed : IO.Ref Bool) (run : SelectionProbe.Session) (key : Ticket)
    (outcome : String → Nat → Bool → Report.Outcome) (choose : IO Result) : Prop :=
  ∀ result reached priorBytes row, choose origin.world = .ok result reached →
    ready (origin.terminal result.book.current.active) [] (origin.job + origin.blocks.length) priorBytes reached →
    result.status = .published →
    selectionEvidence run.book.current (some run) (some "workPublish") outcome (publishTransition key result) = some row →
    let trace := SelectionDecisionTrace.canonical run.book.current outcome (publishTransition key result)
    ∃ cursor, trace.fragments = rows.decision ∧
      RowHost spool failed reached priorBytes (fragmentBytes trace.fragments) cursor

theorem SelectedDecisionStorage.supply {ready origin rows spool failed run key outcome choose}
    (storage : SelectedDecisionStorage ready origin rows spool failed run key outcome choose) :
    DecisionStorage ready origin rows spool failed choose (fun result =>
      selectionEvidence run.book.current (some run) (some "workPublish") outcome (publishTransition key result)) := by
  intro result reached priorBytes row ran terminal published made
  obtain ⟨cursor,payload,host⟩ := storage result reached priorBytes row ran terminal published made
  let trace := SelectionDecisionTrace.canonical run.book.current outcome (publishTransition key result)
  refine ⟨cursor,by simpa only [← payload] using host,?_,?_⟩
  · rw [← payload, selectionEvidence_object made]
    exact trace.law _
  · rw [← payload]
    change 0 < "{".toUTF8.size + _
    exact (by decide : 0 < "{".toUTF8.size).trans_le (Nat.le_add_right ..)

abbrev SelectedAcknowledged (origin : ReplayOrigin) (rows : CommandRows) (checker : Checker IO)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool)
    (run : SelectionProbe.Session) (key : Ticket) (outcome : String → Nat → Bool → Report.Outcome)
    (choose : IO Result) (result : Result) (sealed : WorkerReplay.World) : Prop :=
  DecisionAcknowledged origin rows checker context spool failed choose (fun result =>
    selectionEvidence run.book.current (some run) (some "workPublish") outcome (publishTransition key result)) result sealed

set_option maxHeartbeats 600000 in
/-- The real staged local-proof configuration yields a sealed `workPublish`
from original source transitions, normalized provider schedules, and
concrete mandatory storage provision. The retained allowance and the fact
that the final decision is mandatory are derived, not operator premises. -/
theorem local_selected_from_source {p providers equihash live context spool failed run tip final s frame outcome
    job priorBytes rows}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (contenders : ∀ t ∈ eligible run.book, SourceTotal t.path (score t))
    (selected : nominate run.book = .ok tip)
    (history : ∃ start edges, Suffix ⟨start, []⟩ edges run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary (LocalSource p providers equihash true) base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (services : LocalServices p providers equihash true live)
    (storage :
      let origin := ReplayOrigin.selected run.book tip job priorBytes s
      AttemptStorage (live .ready) (fun input => live (.checked input)) origin rows
        (attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))) context spool failed)
    (decisionStorage :
      let origin := ReplayOrigin.selected run.book tip job priorBytes s
      let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
      SelectedDecisionStorage (AttemptReady (live .ready) jobBound origin rows checker context spool failed)
        origin rows spool failed run (ticket run.book tip) outcome
        (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
          origin.limit run.book (ticket run.book tip)))
    (initial : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      live .ready ⟨base,run.book.current.generation⟩ (replacement run.book tip) job priorBytes s)
    (issuances : (replacement run.book tip).length ≤ WorkerResources.availableJobs jobBound job)
    (measured : rows.attempts.length = (replacement run.book tip).length) :
    let realize := configured providers equihash false
    let wrap := persistAttempt context spool failed
    let choose := chooseRetained providers realize wrap
    let limit := run.book.current.generation + (replacement run.book tip).length
    let decode := candidateWith providers.joinSplitSignatures
    let evidence := selectionEvidence run.book.current (some run) (some "workPublish") outcome
    At (sealSelected spool failed
      (SelectionProbe.operate decode (fun n => wrap (attemptWith providers n realize)) choose
        run.book.current (some run) frame) evidence) s (fun sealed t =>
        ∃ result, sealed = (publishTransition (ticket run.book tip) result,true) ∧
          Returned (choose limit run.book (ticket run.book tip)) result ∧
          result.status = .published ∧ Matches result.book.current.active tip.path ∧
          Greatest run.book.tips run.book.limits run.book.current.active tip ∧
          result.progress = (replacement run.book tip).length ∧
          (∃ base fresh, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base ∧
            Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement run.book tip).map Candidate.source) ∧
          (selectedInstall run.book.current (some run) sealed.1 sealed.2).controller = result.book.current ∧
          (selectedInstall run.book.current (some run) sealed.1 sealed.2).selection = some ⟨result.book,none⟩ ∧
          SelectedAcknowledged (ReplayOrigin.selected run.book tip job priorBytes s) rows
            (attemptWith providers limit (replayBackend providers realize)) context spool failed run (ticket run.book tip)
            outcome (choose limit run.book (ticket run.book tip)) result t) := by
  let origin := ReplayOrigin.selected run.book tip job priorBytes s
  have dispatch : CheckedDelivery (LocalLive live (rows.quota priorBytes) .ready)
      (fun input => LocalLive live (rows.quota priorBytes) (.checked input))
      (LocalSource p providers equihash true) (fun _ => True) origin.limit
      (attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))) :=
    localDelivery services
  refine (sealed_default_from_source (context := context) (decode := candidateWith providers.joinSplitSignatures)
    command unique selected history route agrees (CheckedDelivery.persisted dispatch storage measured)
    (fun _ retired => selectedEvidence_some retired) decisionStorage.supply
    (fun base cut => WorkerResources.initialLive (initial base cut) issuances (rows.initial_le priorBytes))
    measured).weaken ?_
  rintro _ _ ⟨result,rfl,ran,published,matched,progress,_,⟨base,fresh,cut,suffix,originals,_⟩,acknowledged⟩
  obtain ⟨installed,session,_⟩ := selectedInstall_exact (run := run) (key := ticket run.book tip) published
  exact ⟨result,rfl,ran,published,matched,greatest_of_eligible_work contenders (nomination selected).1,
    progress,⟨base,fresh,cut,suffix,originals⟩,installed,session,acknowledged⟩

/-- The selected non-replay local worker spends the allowance of this
stage and persists each entered answer. Raising an adequate allowance
leaves *the IO action* unchanged, including early exits and spool writes. -/
theorem local_staged_from_source {p providers equihash live context spool failed}
    {c owner u b n undo blocks keys base final s stage job priorBytes rows}
    (entered : WorkerStage.Stage.Source stage owner u b n undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary (LocalSource p providers equihash false) base.state blocks final)
    (services : LocalServices p providers equihash false live)
    (storage :
      let origin : ReplayOrigin := ⟨c,keys,blocks,job,priorBytes,s⟩
      AttemptStorage (live .ready) (fun input => live (.checked input)) origin rows
        (attemptWith providers origin.limit (configured providers equihash false)) context spool failed)
    (initial : live .ready ⟨base,c.generation⟩ blocks job priorBytes s)
    (issuances : blocks.length ≤ WorkerResources.availableJobs jobBound job)
    (measured : rows.attempts.length = blocks.length) (funded : b ≤ n) :
    let checker := fun limit => persistAttempt context spool failed
      (attemptWith providers limit (configured providers equihash false))
    let origin : ReplayOrigin := ⟨c,keys,blocks,job,priorBytes,s⟩
    At (WorkerStage.commitStaged checker c owner.wire stage) s (fun out t =>
      (∃ nextBytes, AttemptReady (live .ready) jobBound origin rows
        (attemptWith providers origin.limit (configured providers equihash false)) context spool failed
        (origin.terminal out.published.active) [] (job + blocks.length) nextBytes t) ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max blocks.length 1 ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source) := by
  dsimp only
  rw [WorkerStage.commitStaged_source entered same undoCount blockCount handles,
    switchM_budget_eq (blockCount.le.trans funded)]
  exact (switch_from_source (budget := blocks.length) cut route
    (CheckedDelivery.persisted (localDelivery services) storage measured)
    ⟨WorkerResources.initialLive initial issuances (rows.initial_le priorBytes),_,.start cut⟩ (Nat.le_refl _)).weaken (by
      rintro _ _ ⟨alive,ok,count,after,generation,fresh,path,sources,_⟩
      exact ⟨alive,ok,count,after,generation,fresh,path,sources⟩)

end Zcash.Runtime.Historical.BranchProbe.WorkerSelected
