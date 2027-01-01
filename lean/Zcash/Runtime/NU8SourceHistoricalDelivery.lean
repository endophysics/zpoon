import Zcash.Runtime.NU8SourceHistorical
import Zcash.Runtime.NU8HistoricalDelivery

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical ReportRefinement
open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Runtime.NU8Capacity.Selection

/-- The selected retained replay needs the measured spool and only the
actual counter/trace/report turns. A completed check is not a host service. -/
structure EdgeTurns (e : Endpoint) (budget : Nat) (c : Controller) (x : Request)
    (s : World) (live : World → Prop) (cut : AttemptCut) (width disk : Nat) : Prop where
  spool : SpoolSupply live e.attempts
    (historicalPreparation e.historical e.providers e.action e.memo budget c.session
      (historicalParent c) x.block) s cut width disk
  attempt : ∀ t, (∃ rows, (IO.mkRef (#[] : Array Lean.Json) : IO (IO.Ref (Array Lean.Json))) s = .ok rows t) →
    live t → AttemptTurns e.historical (historicalParent c) x.block t live

theorem endpointReceiptMode {m} {e : Endpoint} {sdk sapling phgr groth}
    (profile : LocalProfile m e.historical sdk sapling phgr groth)
    (action : e.action = some Ironwood.LocalDecision.check) : e.receiptMode = .actionFull true := by
  simpa only [Endpoint.receiptMode, Endpoint.localSprout, profile.execution, Option.isSome_some, ↓reduceIte,
    action, Option.map_some] using profile.receiptMode

/-- The ranked program receives exactly the source-result schedule which the
actual local worker produces. The reserve refers to that result alone. -/
theorem rankedEdge {m e sdk sapling phgr groth c x scope result recipes budget s live cut width disk work}
    (profile : LocalProfile m e.historical sdk sapling phgr groth)
    (action : e.action = some Ironwood.LocalDecision.check)
    (valid : Allowed m sdk sapling phgr groth (historicalParent c) x.block scope result)
    (indexed : recipes x.rank = .historical (.actionFull true) result.checked.scope result.receipts true)
    (turns : EdgeTurns e budget c x s live cut width disk)
    (bounds : StagedBounds x.block.source)
    (reserve : ∀ tag, Covers work (HistoricalWork.edge m.sha (.local sdk) tag
      ⟨c.generation+1, x.block.source, (historicalParent c).active.state, result⟩)) :
    RankedHistory recipes (.actionFull true) (HistoricalEdges e budget m live disk) true c x s
      (historicalEdgeNeed x cut width work) (· = successor (historicalParent c) x.block result) := by
  unfold RankedHistory HistoricalEdges
  refine ⟨cut, width, work, rfl, turns.spool, ?_⟩
  rw [profile.execution]
  refine ⟨Ironwood.LocalDecision.check, action, ?_⟩
  intro t trace initial
  have run := valid.service profile (turns.attempt t trace initial) bounds
  refine ⟨run.selection, run.allocate, run.bounds, ?_, run.report⟩
  obtain ⟨scope', residual, src⟩ := run.source
  refine ⟨scope', residual, { src with finish := ?_ }⟩
  dsimp only
  intro produced packet tree folded made woven picked complete
  obtain ⟨out, finished, writer, selected⟩ := src.finish produced packet tree folded made woven picked complete
  refine ⟨out, finished, writer, ?_⟩
  change (⟨out.after, ⟨c.generation + 1, x.block.source, (historicalParent c).active.state, out⟩ ::
    (historicalParent c).active.records⟩ : Branch.Path) = successor (historicalParent c) x.block result at selected
  have exactResult : out = result := Option.some.inj
    (congrArg (fun p : Branch.Path => p.records.head?.map Branch.Edge.result) selected)
  cases exactResult
  refine ⟨⟨selected, ?_⟩, ?_⟩
  · intro edge tail records
    obtain ⟨rfl, _⟩ := List.cons.inj records
    exact indexed
  · intro edge records tag
    have same := Option.some.inj records.symm
    cases same
    exact reserve tag

/-- Specialize existing retained delivery to the same fixed local provider
and policy used by `rankedEdge`. -/
theorem delivery {m e sdk sapling phgr groth budget live host}
    (profile : LocalProfile m e.historical sdk sapling phgr groth)
    (action : e.action = some Ironwood.LocalDecision.check)
    (refs : NU8AttemptCapacity.References live) :
    HistoricalDelivery (.actionFull true) m (e.validators budget) budget
      (HistoricalEdges e budget m live (host .attemptSpoolBytes)) live host true := by
  have selected : e.localSprout = true := by simp [Endpoint.localSprout, profile.execution]
  simpa only [endpointReceiptMode profile action, selected] using historical_delivery m e budget (host := host) refs

end Zcash.Runtime.NU8Capacity.SourceHistorical
