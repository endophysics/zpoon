module

public import Zcash.Runtime.NU8CapacityReplay

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Selection Zcash.Experimental.NU8.Resources.RouteCapacity
open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Runtime.NU8Capacity.Selection

/-- The state and retained occurrence prescribed by the source, before any
validator result exists. -/
def successor (c : Branch.Controller) (x : Branch.Candidate)
    (result : MixedBlockValidation.Accepted) : Branch.Path :=
  ⟨result.after, ⟨c.generation + 1, x.source, c.active.state, result⟩ :: c.active.records⟩

/-- Historical replay advances the original controller, preserving its
session and retaining exactly this request at its actual issue generation. -/
def retainedSuccessor (c : Controller) (x : Request)
    (result : MixedBlockValidation.Accepted) : Controller :=
  ⟨⟨⟨successor (historicalParent c) x.block result, []⟩, before c x :: c.active.frames⟩,
    c.generation + 1, c.session⟩

/-- A historical source occurrence can lead into either another historical
occurrence or an activation/modern tail. The continuation knows the source
successor in advance; it is asked for effects only at the reached world. -/
theorem itinerary_cons {v : Validators IO} {mode m budget past recipes supply localSprout live host}
    {c x xs s price envelope result}
    (delivery : HistoricalDelivery mode m v budget past live host localSprout)
    (lane : route c.active.image = .ok .historical)
    (edge : RankedHistory recipes mode past localSprout c x s price
      (· = successor (historicalParent c) x.block result))
    (room : c.generation < budget) (funded : Covers host price) (initial : live s)
    (rest : ∀ t, live t → Itinerary v (RankedHistory recipes mode past localSprout) supply
      (retainedSuccessor c x result) xs t envelope) :
    Itinerary v (RankedHistory recipes mode past localSprout) supply c (x :: xs) s (serial price envelope) := by
  refine .historical lane edge (fun _ _ => envelope) (fun _ _ => Covers.refl _) ?_
  intro checked t ran _
  have arrived := historical_step (v := v) (p := fun ready u =>
    live u ∧ (Branch.install ready).active = successor (historicalParent c) x.block result)
    lane ((delivery _ _ _ _ _ edge initial room funded).weaken (fun _ _ h => by
      obtain ⟨hl, ok, eq, ⟨expected, _⟩, _⟩ := h
      exact ⟨ok, eq, hl, expected⟩))
  obtain ⟨_, u, computed, other, ready, rfl, image, liveOut, expected⟩ := arrived
  obtain ⟨same, rfl⟩ := EST.Out.ok.inj (computed.symm.trans ran)
  cases Except.ok.inj same
  have installed : install checked = retainedSuccessor c x result := by
    change Controller.mk ⟨checked.image, _⟩ _ _ = _
    rw [image, expected]
    rfl
  exact installed.symm ▸ rest _ liveOut

/-- A finite historical itinerary specified without returned checks or
exposure of future IO worlds. `tail` can hand off to a modern source schedule
at the prescribed activation parent. The historical clauses fix rank, source
result and the reserve before allocating the first backend. -/
inductive HistoricalSuffix (past : HistoricalEdgeSupply) (recipes : SourcePlan)
    (mode : MixedBlockValidation.ReceiptMode) (localSprout : Bool) (live : World → Prop)
    (tail : Controller → List Request → Vector → Prop) : Controller → List Request → Vector → Prop where
  | tail {c xs demand} : tail c xs demand → HistoricalSuffix past recipes mode localSprout live tail c xs demand
  | next {c x xs price envelope result}
      (lane : route c.active.image = .ok .historical)
      (edge : ∀ s, live s → RankedHistory recipes mode past localSprout c x s price
        (· = successor (historicalParent c) x.block result))
      (rest : HistoricalSuffix past recipes mode localSprout live tail
        (retainedSuccessor c x result) xs envelope) :
      HistoricalSuffix past recipes mode localSprout live tail c (x :: xs) (serial price envelope)

theorem HistoricalSuffix.itinerary {past recipes mode localSprout live tail c xs demand v supply m budget host}
    (source : HistoricalSuffix past recipes mode localSprout live tail c xs demand)
    (delivery : HistoricalDelivery mode m v budget past live host localSprout)
    (atTail : ∀ c xs demand, tail c xs demand → Covers host demand → c.generation + xs.length ≤ budget →
      ∀ s, live s → Itinerary v (RankedHistory recipes mode past localSprout) supply c xs s demand)
    (funded : Covers host demand) (room : c.generation + xs.length ≤ budget) {s} (initial : live s) :
    Itinerary v (RankedHistory recipes mode past localSprout) supply c xs s demand := by
  induction source generalizing s with
  | tail ready => exact atTail _ _ _ ready funded room s initial
  | @next c x xs price envelope result lane edge rest ih =>
    simp only [List.length_cons] at room
    exact itinerary_cons delivery lane (edge s initial) (by omega) (funded.trans (left _ _)) initial
      (fun t reached => ih (funded.trans (right _ _)) (by simp only [retainedSuccessor]; omega) reached)

end Zcash.Runtime.NU8Capacity.SourceHistorical
