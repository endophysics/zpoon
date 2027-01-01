module

public import Zcash.Runtime.NU8SelectedSource
import all Zcash.Runtime.NU8WorkerCapacity

public section
namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection

/-- The selected worker demand contains `Attempt.budget` for the reached
modern scope and the source's prepared projection, including activation. -/
theorem edge_supply_allowance {recipes e budget m deterministic live refs disk c x s price after}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (edge : EdgeSupply recipes e budget m deterministic (live := live) refs disk c x s price after) :
    EdgeAllowance m c x price := by
  obtain ⟨i,_,domain,allowed,supply⟩ := edge
  obtain ⟨trees,mmr,plan,original,canonical,admitted⟩ := domain.admitted allowed
  obtain ⟨localSource,deliver⟩ := supply trees mmr plan original canonical admitted
  obtain ⟨r,selected⟩ := localSource.admitted c.session admitted
  obtain ⟨rows,job,_,_,_,_,_,_,_,rfl,_⟩ := deliver r selected
  let parent := c.active.image.phase.view
  let raw := x.block.source
  have producer : Covers (workerNeed m parent c.generation raw i e.providers e.action c.session job plan r rows)
      (producerNeed (need m parent c.generation raw i (workerWire e.providers e.action rows r))
        (selectedRows e.providers e.action c.session plan r).vector) := by
    unfold workerNeed
    exact schedule_member (by simp)
  have source : Covers (need m parent c.generation raw i (workerWire e.providers e.action rows r))
      (attempt m (modernScope c x) (some ((i.retained parent).view (modernScope c x)))) := by
    unfold need
    exact schedule_member (by simp [modernScope,parent,raw])
  have projected : Projection m c x (some ((i.retained parent).view (modernScope c x))) :=
    Projection.modern (i := i.fill trees mmr) admitted.toPreparedSource
  exact .modern lane empty projected ((left _ _).trans (producer.trans ((producer_reserve _ _).1.trans source)))

end Zcash.Runtime.NU8Capacity.Selection
