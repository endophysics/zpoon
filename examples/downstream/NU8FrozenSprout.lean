module

public import Zcash.Experimental.NU8.Monetary.FrozenSprout

@[expose] public section

namespace Downstream.NU8FrozenSprout

open Zcash.Experimental.NU8 Monetary Parallel.SpendBatch
open Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (SproutInventory)

/-- Read the winner's opened deficit, not a balance supplied by the ticket.
In particular the inherited signed difference is *added* to the published
deficit, even when the difference is negative. -/
theorem selectedDeficit {m p b v book key result s t}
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
      let tip := result.book.current.active.image.phase.view
      ledgerValue tip - openedAssets tip out.live frozen =
        ledgerDeficit tip out.live + SproutInventory.discrepancy base.state initial := by
  obtain ⟨out,replay,_,boundary,_⟩ := selectedFrozen rules current run success safe past
  exact ⟨out,replay,boundary.deficit out.live⟩

end Downstream.NU8FrozenSprout
