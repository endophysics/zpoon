import Zcash.Runtime.Historical.MonetaryPublication

namespace Downstream.ActiveSproutMonetary

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Network.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Sprout.Statement

private def worker (providers : Providers) (equihash : Bool) (backend : Backend Transport) : Backend Transport :=
  withState providers.state providers.receiptMode (if equihash then withEquihash backend else backend)

/-- The selected local Groth16 equation is tied to the exact original row
at this returned edge, independently of extraction and the cut holdings. -/
theorem original_equation_on_replay {p providers equihash limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers (worker providers equihash)))
    (selected : providers.sproutGroth16.mode ≠ .native)
    (ran : Returned (publishRetained providers limit (worker providers equihash) book key) result)
    (success : result.status = .published) (hash : p.blake = Blake2b256.hash)
    {i j} (call : SproutProofAt p.blake result.book.current.active i j)
    (fresh : ReplayScope book key result call.edge) (covered : call.row.input.revision = .groth16) :
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw := by
  obtain ⟨_, _, _, _, owned, _, rewound, suffix, _, verified, _⟩ :=
    publishRetained_groth16 laws (fun _ issued => worker_sproutAuthorizer selected issued equihash) ran success
  exact (verified call.edge (fresh.on_suffix owned rewound suffix)).checked
    (by simpa only [hash] using call.checked) covered

/-- All five opened pool histories are about the actual retained worker.
The worker's own signature and proof authorizers are used together with
its local state decorator; no authorization meaning for a removed native
job is supplied. Relative conservation needs no initial coverage or backing. -/
theorem conservation_on_local_replay
    {p providers equihash limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory
      native circuit initialSprout cutOpenings incumbentSprout mode}
    (laws : LocalIOExchanges p providers (replayBackend providers (worker providers equihash)) .fullLocal)
    (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
    (keysSelected : providers.localSapling = some keys) (pedersen : p.pedersen = tree) (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit (worker providers equihash) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    {ctx : SproutInventoryContext p providers.script native circuit Ed25519.concreteSha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (modeSelected : providers.joinSplitSignatures = some mode)
    (sproutExtract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call)
    (sproutSecurity : ReplaySproutSecurity ctx
      (localGroth16SproutReplayRoute ⟨laws.resources, laws.preparation, laws.completion⟩ trees
        (fun _ issued => replayBackend_sproutAuthorizer (worker_sproutAuthorizer proofs issued equihash))
        hash ran success (fun e mem => (security e mem).era)
        (localReplaySproutSignatureOfReturned ⟨laws.resources, laws.preparation, laws.completion⟩ modeSelected
          (fun _ issued => worker_signatureAuthorizer modeSelected issued equihash) ran success)
        sproutExtract)
      base initialSprout cutOpenings) :
    ∃ (origin : Path) (atOrigin liveSprout : SproutInventory) (live : Inventory) (edges : List Edge),
      ∃ (retained : SproutInventoryContext p providers.script native circuit Ed25519.concreteSha512 result.book.current.active),
        SproutInventory.History ctx base initialSprout cutOpenings origin atOrigin ∧
        SproutInventory.History retained base initialSprout cutOpenings origin atOrigin ∧
        OpenedHistory retained base (Inventory.initial notes) initialSprout cutOpenings edges live liveSprout ∧
        (openedAssetValue result.book.current.active.state live liveSprout + skippedValue edges =
          openedAssetValue base.state (Inventory.initial notes) initialSprout +
            scheduledIssuance base.state result.book.current.active.state + seedCredit base.state result.book.current.active.state) ∧
        (SproutInventory.CutBoundary.Complete base cutOpenings →
          OtherPoolCutCoverage primitives base notes witnesses →
          0 ≤ openedLedgerDeficit base.state (Inventory.initial notes) initialSprout →
          CompleteOpenedCut primitives base notes witnesses initialSprout cutOpenings ∧
          openedAssetValue result.book.current.active.state live liveSprout ≤
            scheduledTotal (sourceBlockSubsidy base.state.profile.consensus) result.book.current.active.state.height +
              storedNsmSeedCredit base.state.profile.consensus result.book.current.active.state.height) := by
  obtain ⟨_, origin, prior, _, fresh, _, live, held, liveSprout, _, _, _, retained,
    _, _, _, _, _, _, _, _, _, _, _, _, atOld, atNew, history, _, conserved⟩ :=
    publishFullLocalGroth16Opened laws trees proofs
      (fun _ issued => replayBackend_sproutAuthorizer (worker_sproutAuthorizer proofs issued equihash))
      keysSelected pedersen hash cut incumbent old before contenders withinCut ran success extract selection security
      sprout
      (localReplaySproutSignatureOfReturned ⟨laws.resources, laws.preparation, laws.completion⟩ modeSelected
        (fun _ issued => worker_signatureAuthorizer modeSelected issued equihash) ran success)
      sproutExtract sproutSecurity
  exact ⟨origin, held, liveSprout, live, prior ++ fresh, retained, atOld, atNew, history,
    by simpa only [history.pools.loss_zero, Int.add_zero] using conserved,
    history.absoluteBound cut⟩

/-- A refused selection leaves a checked incumbent history for the next
attempt. In particular its inherited authority remains the same indexed
family; the retry need not construct a cut boundary again. -/
theorem reuse_cut_after_refusal {p primitives authority script native circuit sha512 providers realize limit book key result
    base initial initialSprout cutOpenings edges live liveSprout}
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges live)
    (ctx : SproutInventoryContext p script native circuit sha512 book.current.active)
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active liveSprout)
    (ran : Returned (publishRetained providers limit realize book key) result) (failed : result.status ≠ .published) :
    ∃ same : result.book.current.active = book.current.active,
      let kept : SproutInventoryContext p script native circuit sha512 result.book.current.active := same.symm ▸ ctx
      SproutInventory.History kept base initialSprout cutOpenings result.book.current.active liveSprout ∧
        SproutInventory.CutBoundary base initialSprout cutOpenings := by
  obtain ⟨same, _, preserved, _⟩ := publishOpenedRefused incumbent ctx sprout ran failed
  exact ⟨same, preserved.sprout, preserved.sprout.opening.boundary⟩

end Downstream.ActiveSproutMonetary
