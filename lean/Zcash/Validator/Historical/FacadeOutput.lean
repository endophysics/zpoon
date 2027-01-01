module

public import Zcash.Runtime.Historical.WorkerServed
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.WorkerActor
import all Zcash.Runtime.ReportRefinement
import all Init.System.ST

@[expose] public section

namespace Zcash.Validator.Historical.Proofs

open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Validation.Historical (State)

/-- Report primitives for the actual `presentSelected` call. Both arms
first write the same chosen actor. A torn report may attempt one diagnostic
frame, but cannot select a new book. The host supplies no command result. -/
def OutputPrimitives (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Attempts)
    (step : SelectionProbe.Transition) (saved complete : Bool) (s t : WorkerReplay.World) : Prop :=
  let installed := selectedInstall actor.controller actor.selection step saved
  let updated := actor.afterSelection step installed
  let outcome := selectionOutcome context step installed
  let body := selectedBody snapshot updated context false step saved
  ∃ attempts diagnostics frozen stored returned,
    spool.snapshot s = .ok (attempts,diagnostics) frozen ∧
    (ref.set (updated.installed outcome) : IO Unit) frozen = .ok () stored ∧
    (let report := WorkerActor.plan updated outcome 0 attempts diagnostics body
     if complete then
       ∃ fragments ready,
         ReportReplayAvailable report stored fragments sink ready ∧
         FrameService sink (reportStorage outcome (traceExtent report fragments)) ready ∧
         ∀ sent, (emit sink outcome 0 report.document : IO Extent) stored =
            .ok (traceExtent report fragments) sent → sent = returned
     else
       ∃ error torn, (emit sink outcome 0 report.document : IO Extent) stored = .error error torn ∧
          WorkerServed.outputFailureNotice sink outcome torn = .ok () returned) ∧
    (ref.set (updated.delivered outcome complete) : IO Unit) returned = .ok () t

theorem OutputPrimitives.ran {sink snapshot ref actor context spool step saved complete s t}
    (service : OutputPrimitives sink snapshot ref actor context spool step saved complete s t) :
    presentSelected sink snapshot ref actor context spool 0 false (step,saved) s = .ok () t := by
  obtain ⟨attempts,diagnostics,frozen,stored,returned,read,write,send,mark⟩ := service
  simp only [presentSelected, bindIO_apply, read]
  cases complete
  · obtain ⟨error,torn,emitted,noticed⟩ := send
    exact WorkerServed.present_output_refused write emitted noticed mark
  · obtain ⟨fragments,ready,access,host,after⟩ := send
    obtain ⟨sent,emitted⟩ := selectedReport_emit_derived access host ⟨le_rfl,le_rfl,le_rfl⟩
    exact WorkerActor.present_at write (after sent emitted ▸ emitted) mark

theorem historicalOutcome_fields (context : AttemptContext) (step : SelectionProbe.Transition)
    (installed : SelectedInstall) (command : SelectionProbe.Command)
    (op : context.operation = some command.name) :
    let outcome := selectionOutcome context step installed
    outcome.invocation = context.invocation ∧ outcome.progress = step.progress ∧
      outcome.committed = installed.committed ∧ outcome.operation = context.operation := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (historicalOutcome context.invocation context.owner context.operation installed.status step.progress
    installed.committed).operation = _
  rw [op]
  cases command <;> simp [historicalOutcome,SelectionProbe.Command.name,protocolOperation]

end Zcash.Validator.Historical.Proofs
