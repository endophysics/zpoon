module

public import Zcash.Chain.Historical.Monetary.ActiveSprout
public import Zcash.Experimental.NU8.Monetary.PublicationSelection

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory SproutInventory FrozenSproutBoundary)
open Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- The selected Sprout notes replace the reservoir; they are not added to it.
The rest of the public interpretation (including FDLDF and the stored reserve)
is exactly the one used by the worker. -/
def openedAssets (s : Acceptance.State) (live : Inventory) (frozen : SproutInventory) : Int :=
  assetValue s live - s.sprout.valueBalance + frozen.value

/-- The inventory and the signed offset are indexed by the historical cut,
not picked by the eventual winner. -/
def FrozenAt (s : Acceptance.State) (frozen : SproutInventory) (offset : Int) : Prop :=
  s.sprout.valueBalance = frozen.value + offset

theorem FrozenAt.projection {s frozen offset} (h : FrozenAt s frozen offset) (live : Inventory) :
    openedAssets s live frozen + offset = assetValue s live := by
  unfold FrozenAt at h
  unfold openedAssets
  omega

theorem FrozenAt.deficit {s frozen offset} (h : FrozenAt s frozen offset) (live : Inventory) :
    ledgerValue s - openedAssets s live frozen = ledgerDeficit s live + offset := by
  have := h.projection live
  unfold ledgerDeficit
  omega

theorem embedFrozen {s frozen offset} (h : FrozenSproutBoundary s frozen offset) (live : Inventory) :
    FrozenAt (Acceptance.embed s) frozen offset ∧
    openedAssets (Acceptance.embed s) live frozen = Historical.Monetary.openedAssetValue s live frozen := by
  have here : FrozenAt (Acceptance.embed s) frozen offset := h
  exact ⟨here, add_right_cancel (((here.projection live).trans (assetValue_embed s live)).trans
    (h.assetProjection live).symm)⟩

/-- Use only the Sprout coordinate of the *same* selected accounting result.
In particular no new extraction over the winner, no optimistic reseeding,
and no change to the signed opening discrepancy are needed. -/
theorem AccountingResult.withFrozen {cut initial tip live skipped loss seed frozen offset}
    (h : AccountingResult cut initial tip live skipped loss seed)
    (start : FrozenAt cut frozen offset) :
    FrozenAt tip frozen offset ∧
    openedAssets tip live frozen + skipped + loss = openedAssets cut initial frozen + scheduled cut tip + seed ∧
    ledgerValue tip - openedAssets tip live frozen = ledgerDeficit cut initial + offset + skipped := by
  have stop : FrozenAt tip frozen offset := h.coordinates.sprout.trans start
  refine ⟨stop, ?_, ?_⟩
  · have := h.exactAssets
    have := start.projection initial
    have := stop.projection live
    omega
  · rw [stop.deficit, h.coordinates.deficit]
    omega

/-- The actual public result and the opened one are consequences of a single
readback. `trace_inventory` identifies the retained three-pool family; Sprout
is transported separately, unchanged, from the frozen historical boundary. -/
theorem SelectedReadback.frozenAccounting {m p b session path frozen offset}
    (out : @SelectedReadback m p b session path)
    (cut : FrozenSproutBoundary b.base.state frozen offset) :
    ImageAccounting b path.image out.live ∧
    FrozenAt path.image.phase.view frozen offset ∧
    ∃ edges, Branch.Suffix b.base edges path.image.past ∧
      openedAssets path.image.phase.view out.live frozen +
        (Historical.Monetary.skippedValue edges + retainedSkipped path.image.recent) +
        Historical.Monetary.permittedLoss edges =
      Historical.Monetary.openedAssetValue b.base.state (Inventory.initial b.choice.boundary) frozen +
        scheduled (Acceptance.embed b.base.state) path.image.phase.view +
        (storedNsmSeedCredit b.base.state.profile.consensus path.image.height -
         storedNsmSeedCredit b.base.state.profile.consensus b.base.state.height) := by
  obtain ⟨edges,suffix,h⟩ := out.accounting.totals
  obtain ⟨start,eq⟩ := embedFrozen cut (Inventory.initial b.choice.boundary)
  obtain ⟨tip,assets,_⟩ := h.withFrozen start
  exact ⟨out.accounting,tip,edges,suffix,eq ▸ assets⟩

/-- A single reached active history supplies the freeze, including its initial
signed discrepancy. Selection still needs the actual eligible replay, fixed
opening laws and the unchanged cumulative conditional-batch exclusion. -/
theorem selectedFrozen {m p b v book key result s t}
    (rules : @SelectionLaws m p b v (publicationInputs book))
    (current : SelectedSpine b book.current.session book.current.active)
    (run : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    {primitives script native circuit sha512}
    {ctx : Branch.SproutInventoryContext primitives script native circuit sha512 b.base} {base initial cutOpenings frozen}
    (past : SproutInventory.History ctx base initial cutOpenings b.base frozen) :
    ∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out ∧
      ImageAccounting b result.book.current.active.image out.live ∧
      FrozenAt result.book.current.active.image.phase.view frozen (SproutInventory.discrepancy base.state initial) ∧
      (out.spine.trace.map (OpenedEdge.batch b.choice)).foldl Inventory.advance
        (Inventory.initial b.choice.boundary) = out.live := by
  obtain ⟨out,replay⟩ := (selectedWinner rules current run success safe).2
  obtain ⟨accounting,tip,_⟩ := out.frozenAccounting past.frozenBoundary
  exact ⟨out,replay,accounting,tip,out.trace_inventory⟩

end Zcash.Experimental.NU8.Monetary
