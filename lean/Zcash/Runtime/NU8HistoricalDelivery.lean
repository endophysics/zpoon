module

public import Zcash.Runtime.NU8SelectedSource
public import Zcash.Runtime.NU8HistoricalAttemptCapacity
public import Zcash.Runtime.NU8RecordedHistorical

public section
namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical
open Zcash.Chain.Historical

/-- The selected historical producer uses the existing historical provider,
the configured local trees and the same reporting ledger as activation.
Only the reached trace cells and their successor world are offered to it. -/
def HistoricalEdges (e : Endpoint) (budget : Nat) (m : Meaning) (live : World → Prop)
    (diskBytes : Nat) : HistoricalEdgeSupply := fun c x s price after =>
  ∃ supervisor cut width,
    e.historical.sapling.supervision = some supervisor ∧ HistoricalConfirmation live s supervisor ∧
    price = spoolRowNeed cut width ∧ SpoolSupply live e.attempts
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
    HistoricalDelivery m (e.validators budget) budget
      (HistoricalEdges e budget m live (host .attemptSpoolBytes)) live host := by
  intro c x s price after services initial room funded
  obtain ⟨supervisor,cut,width,ready,confirm,rfl,spool,turns⟩ := services
  let valid := fun r : Except Branch.Failure (Branch.Checked (historicalParent c) x.block) =>
    ∃ ok, r = .ok ok ∧ after (Branch.install ok).active ∧
      HistoricalSource m (Branch.recorded ok)
  apply reached_historical (post := valid) (spool := spool.modern funded)
  refine prepared_historical ready refs confirm ?_ initial
  intro a b u start active
  refine (historical_attempt_model_complete (turns a b u start active) room active).weaken ?_
  rintro r t ⟨ht,ok,eq,desired,source,job,noteJob,computed⟩
  exact ⟨ht,ok,eq,desired,.selected _ (job := job) (noteJob := noteJob) source computed⟩

end Zcash.Runtime.NU8Capacity.Selection
