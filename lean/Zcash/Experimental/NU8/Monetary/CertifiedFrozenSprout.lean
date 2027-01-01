module

public import Zcash.Experimental.NU8.Monetary.FrozenSprout
public import Zcash.Chain.Historical.SproutSelectedCircuit

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical.Monetary (SproutInventory)
open Zcash.Pools.Sprout.Statement Zcash.Pools.Sprout.Circuit
open Zcash.Validation.Historical JoinSplitPlan
open Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- Keep the checked deployment adapter and each projected opening at its
historical coordinate. At publication a creator output was either already
consumed *before* the freeze, or remains in these exact frozen assets. The
signed difference from this opening cut is added once to the winner's deficit. -/
theorem selectedCertifiedFrozen {m p b v book key result s t}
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
      call.row.Knowledge cert.key cert.artifact) :
    let ctx := SproutInventoryContext.fromCertificates (native := native) start history cert hash accepted
    ∀ (past : SproutInventory.History ctx base initial cutOpenings b.base frozen),
    ∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out ∧
      ImageAccounting b result.book.current.active.image out.live ∧
      let tip := result.book.current.active.image.phase.view
      ledgerValue tip - openedAssets tip out.live frozen =
        ledgerDeficit tip out.live + SproutInventory.discrepancy base.state initial ∧
      (∀ {i j producer site} (issued : ctx.EdgeAt i producer) (row : producer.sproutSites[j]? = some site),
        (ctx.selection issued row).adapter = deployment.adapter producer.result.prepared.era) ∧
      ∀ {i j producer site}, base.records.reverse.length ≤ i →
        ∀ (issued : ctx.EdgeAt i producer) (row : producer.sproutSites[j]? = some site) (slot : Slot),
          let a := (ctx.selection issued row).assignment
          let held := SproutInventory.output producer site j (JoinSplit.project a) slot
          held ∈ frozen ∨ SproutInventory.SpentBeforeBlock ctx b.base.records.reverse.length held := by
  intro ctx past
  obtain ⟨out, replay, accounting, boundary, _⟩ := selectedFrozen rules current run success safe past
  refine ⟨out, replay, accounting, boundary.deficit out.live, ?_, ?_⟩
  · intro i j producer site issued row
    exact SproutInventoryContext.fromCertificates_selection_adapter start history cert hash accepted issued row
  · intro i j producer site scope issued row slot
    exact certifiedHolding past scope issued row slot

end Zcash.Experimental.NU8.Monetary
