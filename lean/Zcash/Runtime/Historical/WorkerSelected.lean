module

public import Zcash.Runtime.Historical.BranchProbe
public import Zcash.Runtime.Historical.WorkerPublicationProofs
public import Zcash.Runtime.Historical.WorkerAttempt
public import Zcash.Runtime.Historical.WorkerResources
import all Zcash.Runtime.Historical.BranchProbe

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

/-- This plan is the exact body handed from `present` to the shared emitter,
not a second serializer. The selected generation and identity are taken at
installation, before output that can fail independently of acceptance. -/
@[no_expose] def selectedReport (outcome : Report.Outcome) (width : Nat) (chosen : SelectedInstall)
    (attempts diagnostics : Document) (body : IO (List (String × Document))) : SelectedReport :=
  let publication := if outcome.committed then identity outcome.invocation chosen.controller else text "null"
  ⟨outcome,width,reportDocument outcome chosen.controller.generation publication attempts diagnostics body⟩

/-- The actual selected report uses bounded physical frames at its measured
logical extent. The store is prior to all reached sink effects. -/
theorem selected_report_from_storage {ref : IO.Ref α} {installed : α} {s u outcome width chosen attempts diagnostics body}
    {fragments sink ready budget}
    (stored : (ref.set installed : IO Unit) s = .ok () u)
    (writer : ReportReplayAvailable (selectedReport outcome width chosen attempts diagnostics body) u fragments sink ready)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage outcome (traceExtent (selectedReport outcome width chosen attempts diagnostics body) fragments))) :
    let plan := selectedReport outcome width chosen attempts diagnostics body
    ∃ t, installAndReport ref installed (fun _ => emit sink outcome width plan.document) s =
      .ok (traceExtent plan fragments) t :=
  installedReport_from_storage stored writer host covered

set_option maxHeartbeats 600000 in
/-- The real staged local-proof configuration yields a sealed `workPublish`
from original source transitions, normalized provider schedules, and
concrete mandatory storage provision. The retained allowance and the fact
that the final decision is mandatory are derived, not operator premises. -/
theorem local_selected_from_source {p root providers equihash live context spool failed run tip final s frame outcome}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (registry : Registry p root run.book) (selected : nominate run.book = .ok tip)
    (history : Certified p run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary (LocalSource p providers equihash true) base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (services : LocalServices p providers equihash true live)
    (storage : AttemptStorage live context spool failed)
    (decisionStorage : ∀ result t row, live t → result.status = .published →
      selectionEvidence run.book.current (some run) (some "workPublish") outcome
        (publishTransition (ticket run.book tip) result) = some row →
      ∃ u bytes, (failed.get : IO Bool) t = .ok false u ∧ MandatoryAppendAvailable spool row u bytes)
    (initial : live s) :
    let realize := configured providers equihash false
    let wrap := persistAttempt context spool failed
    let choose := chooseRetained providers realize wrap
    let limit := run.book.current.generation + (replacement run.book tip).length
    let decode := candidateWith providers.joinSplitSignatures
    let evidence := selectionEvidence run.book.current (some run) (some "workPublish") outcome
    At (sealSelected spool failed
      (SelectionProbe.operate decode (fun n => wrap (attemptWith providers n realize)) choose
        run.book.current (some run) frame) evidence) s (fun sealed _ =>
        ∃ result, sealed = (publishTransition (ticket run.book tip) result,true) ∧
          Returned (choose limit run.book (ticket run.book tip)) result ∧
          result.status = .published ∧ Matches result.book.current.active tip.path ∧
          (selectedInstall run.book.current (some run) sealed.1 sealed.2).controller = result.book.current ∧
          (selectedInstall run.book.current (some run) sealed.1 sealed.2).selection = some ⟨result.book,none⟩) := by
  have dispatch : EdgeDelivery live (LocalSource p providers equihash true) (fun _ => True)
      (fun limit => attemptWith providers limit (replayBackend providers (configured providers equihash false))) :=
    localDelivery services
  have record result t (alive : live t) (published : result.status = .published)
      (retired : run.book.current.generation < result.book.current.generation) :
    ∃ row u bytes, selectionEvidence run.book.current (some run) (some "workPublish") outcome
      (publishTransition (ticket run.book tip) result) = some row ∧
      (failed.get : IO Bool) t = .ok false u ∧ MandatoryAppendAvailable spool row u bytes := by
    obtain ⟨row,document⟩ := selectedEvidence_some (key := ticket run.book tip) (op := some "workPublish")
      (outcome := outcome) retired
    obtain ⟨u,bytes,flag,physical⟩ := decisionStorage result t row alive published document
    exact ⟨row,u,bytes,document,flag,physical⟩
  refine (sealed_default_from_source (context := context) (decode := candidateWith providers.joinSplitSignatures)
    command registry selected history route agrees dispatch storage record initial).weaken ?_
  rintro _ _ ⟨result,rfl,ran,published,matched,_,_,_⟩
  obtain ⟨installed,session,_⟩ := selectedInstall_exact (run := run) (key := ticket run.book tip) published
  exact ⟨result,rfl,ran,published,matched,installed,session⟩

/-- The selected non-replay local worker spends the allowance of this
stage and persists each entered answer. Raising an adequate allowance
leaves *the IO action* unchanged, including early exits and spool writes. -/
theorem local_staged_from_source {p providers equihash live context spool failed}
    {c owner u b n undo blocks keys base final s stage}
    (entered : WorkerStage.Stage.Source stage owner u b n undo blocks)
    (same : c.generation = owner.generation) (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (handles : selectHandles c.generation c.active.records undo = .ok keys)
    (cut : rewind c.generation c.active keys = .ok base)
    (route : Itinerary (LocalSource p providers equihash false) base.state blocks final)
    (services : LocalServices p providers equihash false live)
    (storage : AttemptStorage live context spool failed) (initial : live s) (funded : b ≤ n) :
    let checker := fun limit => persistAttempt context spool failed
      (attemptWith providers limit (configured providers equihash false))
    At (WorkerStage.commitStaged checker c owner.wire stage) s (fun out t => live t ∧
      out.failure = none ∧ out.progress = blocks.length ∧ out.published.active.state = final ∧
      ∃ fresh, Suffix base fresh out.published.active ∧
        fresh.map Edge.source = blocks.map Candidate.source) := by
  dsimp only
  rw [WorkerStage.commitStaged_source entered same undoCount blockCount handles,
    switchM_budget_eq (blockCount.le.trans funded)]
  exact (switch_from_source cut route
    (WorkerPublication.EdgeDelivery.persisted (localDelivery services) storage.acknowledges)
    initial (Nat.le_refl _)).weaken (by
      rintro _ _ ⟨alive,ok,count,after,_,fresh,path,sources,_⟩
      exact ⟨alive,ok,count,after,fresh,path,sources⟩)

end Zcash.Runtime.Historical.BranchProbe.WorkerSelected
