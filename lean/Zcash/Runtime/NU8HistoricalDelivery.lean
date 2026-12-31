module

public import Zcash.Runtime.NU8SelectedTariff
public import Zcash.Runtime.NU8HistoricalAttemptCapacity
public import Zcash.Runtime.NU8RecordedHistorical

public section
namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical NU8ReportRefinement
open Zcash.Chain.Historical

def Endpoint.receiptMode (e : Endpoint) :=
  historicalReceiptMode {e.historical with localSapling := e.providers.localSapling}
    (e.action.map NU8Acceptance.historicalAction)

/-- A historical occurrence reserves one spool row and the original source
dispatch; the latter adds no bytes to the spool reservation. -/
def historicalEdgeNeed (x : Request) (cut : AttemptCut) (width : Nat) : Vector :=
  serial (spoolRowNeed cut width) (historicalTariff x)

@[simp] theorem historicalEdgeNeed_work (x : Request) (cut : AttemptCut) (width : Nat)
    (axis : Resources.Attempt.UnitOfWork) :
    historicalEdgeNeed x cut width (.work axis) = historicalTariff x (.work axis) :=
  Nat.zero_add _

/-- The selected historical producer uses the existing historical provider,
the configured local trees and the same reporting ledger as activation.
Only the reached trace cells and their successor world are offered to it. -/
def HistoricalEdges (e : Endpoint) (budget : Nat) (m : Meaning) (live : World → Prop)
    (diskBytes : Nat) : HistoricalEdgeSupply := fun c x s price after =>
  ∃ supervisor cut width,
    e.historical.sapling.supervision = some supervisor ∧ HistoricalConfirmation live s supervisor ∧
    price = historicalEdgeNeed x cut width ∧ SpoolSupply live e.attempts
      (historicalPreparation e.historical e.providers e.action e.memo budget c.session
        (historicalParent c) x.block) s cut width diskBytes ∧
    ∀ a b u, HistoricalStart s e.memo.isSome e.providers.localPedersen a b u → live u →
      HistoricalAttemptService m {e.historical with localSapling := e.providers.localSapling}
        (NU8LocalAction.historicalTrees e.memo e.providers.localPedersen a b)
        (e.action.map NU8Acceptance.historicalAction) (historicalParent c) x.block u live after

/-- Compose a historical occurrence at the actual attempt generation through
its configured validator, deadline confirmation and priced spool commit. -/
theorem historical_delivery (m : Meaning) (e : Endpoint) (budget : Nat) {live : World → Prop}
    {host : Vector} (refs : NU8AttemptCapacity.References live) :
    HistoricalDelivery e.receiptMode m (e.validators budget) budget
      (HistoricalEdges e budget m live (host .attemptSpoolBytes)) live host := by
  intro c x s price after services initial room funded
  obtain ⟨supervisor,cut,width,ready,confirm,rfl,spool,turns⟩ := services
  let valid := fun r : Except Branch.Failure (Branch.Checked (historicalParent c) x.block) =>
    ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
      HistoricalSource e.receiptMode m (Branch.recorded ok)
  apply reached_historical (post := valid) (spool := spool.modern (funded.trans (left _ _)))
  refine prepared_historical ready refs confirm ?_ initial
  intro a b u start active
  refine (historical_attempt_model_complete (turns a b u start active) room active).weaken ?_
  rintro r t ⟨ht,ok,eq,desired,source,job,noteJob,computed⟩
  exact ⟨ht,ok,eq,desired,.selected (job := job) (noteJob := noteJob) source computed⟩

/-- Only the historical dispatch coordinates are projected, not the physical
storage for the attempt row. The projection needs no successful call. -/
theorem historical_edges_allowance {e budget m live disk c x s price after}
    (lane : route c.active.image = .ok .historical)
    (edge : HistoricalEdges e budget m live disk c x s price after) :
    EdgeAllowance m c x price := by
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := edge
  exact .historical lane (right _ _)

end Zcash.Runtime.NU8Capacity.Selection
