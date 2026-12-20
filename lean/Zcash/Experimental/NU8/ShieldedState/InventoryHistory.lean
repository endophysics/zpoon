module

public import Zcash.Experimental.NU8.ShieldedState.InventoryProofs
public import Zcash.Chain.Historical.SaplingHistoryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState.Inventory

open Zcash.Types Zcash.Validation.Historical
open Zcash.Chain.Historical

/-- The witness is the existing accepted-source history, not a local assertion
that the requested anchor was registered. -/
theorem sapling_anchor_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ anchors .sapling rows) :
    key ∈ SaplingHistory.anchorValues state.profile blocks := by
  obtain ⟨value, found⟩ := check_anchors accepted .sapling key member
  exact ((SaplingHistory.inventory history).anchors key value).1 found |>.2

theorem orchard_anchor_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ anchors .orchard rows) :
    key ∈ ShieldedHistory.anchorValues .orchard state.profile.consensus blocks := by
  obtain ⟨value, found⟩ := check_anchors accepted .orchard key member
  exact ((history.inventory .orchard).anchors key value).1 found |>.2

theorem ironwood_anchor_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ anchors .ironwood rows) :
    key ∈ ShieldedHistory.anchorValues .ironwood state.profile.consensus blocks := by
  obtain ⟨value, found⟩ := check_anchors accepted .ironwood key member
  exact ((history.inventory .ironwood).anchors key value).1 found |>.2

private theorem fresh_not_historical {table after : HashSet} {past next : List Hash32}
    (exact : ShieldedInventory.Exact table past) (unique : past.Nodup)
    (fresh : SourceFreshEntries table next after) {key : Hash32} (member : key ∈ next) :
    key ∉ past := by
  have nodup := (ShieldedInventory.fresh_exact_nodup fresh exact unique).2
  have disjoint := (List.nodup_append.mp nodup).2.2
  intro old
  exact disjoint key old key member rfl

theorem sapling_nullifier_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ keys .sapling rows) :
    key ∉ SaplingHistory.nullifiers blocks := by
  have inv := SaplingHistory.inventory history
  exact fresh_not_historical inv.nullifiers inv.unique ((check_iff state rows out).1 accepted).2.2.2.1 member

theorem orchard_nullifier_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ keys .orchard rows) :
    key ∉ (ShieldedHistory.events .orchard blocks).map (fun event => event.action.nullifier) := by
  have inv := history.inventory .orchard
  exact fresh_not_historical inv.nullifiers inv.unique ((check_iff state rows out).1 accepted).2.2.2.2.1 member

theorem ironwood_nullifier_history {sha hash blocks state rows out key}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (accepted : check state rows = .ok out) (member : key ∈ keys .ironwood rows) :
    key ∉ (ShieldedHistory.events .ironwood blocks).map (fun event => event.action.nullifier) := by
  have inv := history.inventory .ironwood
  exact fresh_not_historical inv.nullifiers inv.unique ((check_iff state rows out).1 accepted).2.2.2.2.2 member

end Zcash.Experimental.NU8.ShieldedState.Inventory
