import Zcash.Runtime.Historical.MonetaryPublication

namespace Downstream.MonetaryPublication

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical.Ironwood

/-- Read the inventories of the actual worker return. The cut carries the
explicit initial openings, and the fresh opening interface supplies the
conditional witness interpretation for those exact original completions.
No Action authorization receipt is supplied for the full-local selection. -/
theorem full_local_selected
    {p providers realize limit book key result keys base primitives notes witnesses oldEdges oldInventory}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (keysSelected : providers.localSapling = some keys)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : History base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book,
      RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published)
    (openings : ReplayExtraction p primitives base notes witnesses book key result oldEdges oldInventory
      (FullLocalObserved p (some keys))) :
    ∃ (selected : Tip) (edges : List Edge) (live : Inventory),
      Greatest book.tips book.limits book.current.active selected ∧
      Matches result.book.current.active selected.path ∧
      CutAgreement base.state (Inventory.initial notes) result.book.current.active.state live (skippedValue edges) ∧
      assetValue result.book.current.active.state live + skippedValue edges =
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨selected, _, prior, _, _, fresh, live, _, work, agreement, _, _, _, _, _, _, path, agree, value⟩ :=
    publishFullLocal laws keysSelected cut incumbent before contenders withinCut ran success openings
  exact ⟨selected, prior ++ fresh, live, work, agreement, agree,
    by simpa only [path.loss_zero, Int.add_zero] using value⟩

/-- The same returned-state accounting law on the ordinary native route.
Provider meanings and extraction remain hypotheses, not a consequence of
successful receipt association. -/
theorem native_selected
    {p providers realize limit book key result base primitives notes witnesses oldEdges oldInventory}
    (laws : NativeIOExchanges p providers (replayBackend providers realize))
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : History base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (contenders : ∀ tip ∈ eligible book, Certified p tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published)
    (openings : ReplayExtraction p primitives base notes witnesses book key result oldEdges oldInventory
      (Observed p.sha p.blake p.sinsemilla p.pedersen)) :
    ∃ edges live, History base (Inventory.initial notes) result.book.current.active edges live ∧
      assetValue result.book.current.active.state live ≤
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state result.book.current.active.state +
          seedCredit base.state result.book.current.active.state := by
  obtain ⟨_, _, prior, _, _, fresh, live, _, _, _, _, _, _, _, _, _, path, _, _⟩ :=
    publishNative laws cut incumbent contenders withinCut ran success openings
  exact ⟨prior ++ fresh, live, path, path.noAdditionalInflation cut.openings.valid (Int.le_refl _)⟩

end Downstream.MonetaryPublication
