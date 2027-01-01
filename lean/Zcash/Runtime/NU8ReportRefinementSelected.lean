module

public import Zcash.Runtime.NU8ReportRefinementDemand
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8ReportRefinementDemand

public section
namespace Zcash.Runtime.ReportRefinement
open Lean Zcash.Experimental.NU8 Report

/-- The selected acceptance outcome and live invocation diagnostics produce
both the measuring and delivering actions. The retired pending job is not a
report input; the controller's actual published phase is. -/
def selectAcceptanceReport (basis : String) (replay : NU8Prefix.Replay)
    (past : Zcash.Chain.Historical.Branch.Path) (outcome : Acceptance.Retained.Outcome)
    (announced : Option Json) (committed : Bool) (status : String) (invocation frameBytes : Nat)
    (batch : Option NU8BatchOwner.Handle) (attempts : Option Attempts) : SelectedReport :=
  let result : NU8Acceptance.Result := ⟨outcome,none,announced,committed,status⟩
  ⟨NU8Acceptance.outcomeFrameData invocation result, frameBytes,
    NU8Acceptance.replyDocument basis replay past result batch attempts⟩

theorem selectAcceptanceReport_owner (basis : String) (replay : NU8Prefix.Replay)
    (past : Zcash.Chain.Historical.Branch.Path) (outcome : Acceptance.Retained.Outcome)
    (announced : Option Json) (committed : Bool) (status : String) (invocation frameBytes : Nat)
    (batch : Option NU8BatchOwner.Handle) (attempts : Option Attempts) :
    let plan := selectAcceptanceReport basis replay past outcome announced committed status
      invocation frameBytes batch attempts
    plan.outcome.owner = [outcome.published.session,outcome.published.generation] ∧
      plan.outcome.progress = outcome.progress ∧ plan.outcome.committed = committed ∧
      plan.inputFrameBytes = frameBytes := ⟨rfl,rfl,rfl,rfl⟩

private theorem acceptance_selected (basis : String) (replay : NU8Prefix.Replay)
    (past : Zcash.Chain.Historical.Branch.Path) (result : NU8Acceptance.Result)
    (invocation frameBytes : Nat) (batch : Option NU8BatchOwner.Handle) (attempts : Option Attempts) :
    let plan := selectAcceptanceReport basis replay past result.outcome result.announced result.committed
      result.status invocation frameBytes batch attempts
    NU8Acceptance.reply basis replay past result invocation frameBytes batch attempts = plan.deliver := by
  cases result
  simp only [NU8Acceptance.reply, selectAcceptanceReport, SelectedReport.deliver, NU8Acceptance.outcomeFrameData]
  congr 1

/-- At the selection publication boundary use the actual `publishResponse`
projection of the reached `publishM` result. In particular failure uses its
returned retained controller, and successful publication uses its selected
book, not the pre-command book or the ticket's requested candidate. -/
def selectPublicationReport (replay : NU8Prefix.Replay) (before : NU8Selection.Session) (rank : Nat)
    (full : Bool) (result : Selection.Result) (invocation frameBytes : Nat)
    (attempts : Option Attempts) (inputs : Option Document := none) : SelectedReport :=
  let (next,response) := NU8Selection.publishResponse before rank full result inputs
  ⟨NU8Selection.outcomeFrameData invocation next response, frameBytes,
    NU8Selection.reportDocument replay next response attempts⟩

theorem selectPublicationReport_owner (replay : NU8Prefix.Replay) (before : NU8Selection.Session)
    (rank : Nat) (full : Bool) (result : Selection.Result) (invocation frameBytes : Nat)
    (attempts : Option Attempts) :
    let plan := selectPublicationReport replay before rank full result invocation frameBytes attempts
    let key := Selection.owner result.book
    plan.outcome.owner = [key.session,key.generation,key.revision] ∧
      plan.outcome.progress = result.progress ∧
      (plan.outcome.committed = true ↔ result.status = .published) ∧
      plan.outcome.operation = some "publish" ∧ plan.inputFrameBytes = frameBytes :=
  ⟨rfl,rfl,⟨of_decide_eq_true, decide_eq_true⟩,rfl,rfl⟩

private theorem publication_selected (replay : NU8Prefix.Replay) (before : NU8Selection.Session)
    (rank : Nat) (full : Bool) (result : Selection.Result) (invocation frameBytes : Nat)
    (attempts : Option Attempts) :
    let (next,response) := NU8Selection.publishResponse before rank full result
    NU8Selection.report replay next response invocation frameBytes attempts =
      (selectPublicationReport replay before rank full result invocation frameBytes attempts).deliver := by
  simp only [selectPublicationReport, NU8Selection.publishResponse, SelectedReport.deliver, NU8Selection.report]

/-- A detach report uses the same actual selected book and publication
classifier as its operation, rather than a synthesized successful result. -/
def selectDetachReport (replay : NU8Prefix.Replay) (before : NU8Selection.Session) (rank : Nat)
    (full : Bool) (invocation frameBytes : Nat) (attempts : Option Attempts) : SelectedReport :=
  let (next,response) := NU8Selection.detachResponse before rank full
  ⟨NU8Selection.outcomeFrameData invocation next response, frameBytes,
    NU8Selection.reportDocument replay next response attempts⟩

private theorem detach_selected (replay : NU8Prefix.Replay) (before : NU8Selection.Session)
    (rank : Nat) (full : Bool) (invocation frameBytes : Nat) (attempts : Option Attempts) :
    let (next,response) := NU8Selection.detachResponse before rank full
    NU8Selection.report replay next response invocation frameBytes attempts =
      (selectDetachReport replay before rank full invocation frameBytes attempts).deliver := by
  unfold selectDetachReport
  cases NU8Selection.detachResponse before rank full
  simp only [SelectedReport.deliver, NU8Selection.report]

end Zcash.Runtime.ReportRefinement
