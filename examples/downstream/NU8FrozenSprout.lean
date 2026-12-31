module

public import Zcash.Experimental.NU8.Monetary.CertifiedFrozenSprout

@[expose] public section

namespace Downstream.NU8FrozenSprout

open Zcash.Experimental.NU8 Monetary Parallel.SpendBatch
open Zcash.Chain.Historical Branch
open Zcash.Validation.Historical JoinSplitPlan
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
    {primitives script native deployment start base initial cutOpenings frozen}
    (cert : CertifiedCircuit) (history : SproutHistory primitives script b.base)
    (hash : primitives.blake = Zcash.Primitives.Blake2b256.hash)
    (accepted : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt primitives.blake b.base i j,
      LocalSproutGroth16 primitives call.edge ∧ call.row.input.revision = .groth16 ∧
      MixedBlockValidation.LocalJoinSplitAuthorization deployment primitives.blake call.edge.result ∧
      call.row.Knowledge cert.key cert.artifact)
    (past : SproutInventory.History (SproutInventoryContext.fromCertificates (native := native)
      start history cert hash accepted) base initial cutOpenings b.base frozen) :
    ∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out ∧
      let tip := result.book.current.active.image.phase.view
      ledgerValue tip - openedAssets tip out.live frozen =
        ledgerDeficit tip out.live + SproutInventory.discrepancy base.state initial := by
  obtain ⟨out, replay, _, deficit, _⟩ :=
    selectedCertifiedFrozen rules current run success safe cert history hash accepted past
  exact ⟨out, replay, deficit⟩

end Downstream.NU8FrozenSprout
