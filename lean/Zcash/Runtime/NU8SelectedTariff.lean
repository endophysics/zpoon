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
  obtain ⟨job,_,_,_,_,_,rfl,_⟩ := deliver r selected
  have projected : Projection m c x (some ((i.retained c.active.image.phase.view).view (modernScope c x))) :=
    Projection.modern (i := i.fill trees mmr) admitted.toPreparedSource
  exact .modern lane empty projected ((left _ _).trans worker_attempt)

end Zcash.Runtime.NU8Capacity.Selection
