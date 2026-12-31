import Zcash.Runtime.Historical.MonetaryPublication

namespace Downstream.ActiveSproutMonetary

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Sprout.Statement

/-- The selected local Groth16 equation is tied to the exact original row
at this returned edge, independently of extraction and the cut holdings. -/
theorem original_equation_on_replay {p providers realize limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (owns : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (realize b))
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published) (hash : p.blake = Blake2b256.hash)
    {i j} (call : SproutProofAt p.blake result.book.current.active i j)
    (fresh : ReplayScope book key result call.edge) (covered : call.row.input.revision = .groth16) :
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw := by
  obtain ⟨_, _, _, _, owned, _, rewound, suffix, _, verified, _⟩ :=
    publishRetained_groth16 laws owns ran success
  exact (verified call.edge (fresh.on_suffix owned rewound suffix)).checked
    (by simpa only [hash] using call.checked) covered

/-- All five opened pool histories are about the actual retained worker
return. The cut is not reopened, and local signature checking introduces
no signature or proof meaning for a removed native job. -/
theorem conservation_on_local_replay
    {p providers realize limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory
      native circuit initialSprout incumbentSprout mode}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
    (realizes : ∀ b, JoinSplitProofAuthorizer providers b → JoinSplitProofAuthorizer providers (realize b))
    (keysSelected : providers.localSapling = some keys) (pedersen : p.pedersen = tree) (hash : p.blake = Blake2b256.hash)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit realize book key) result) (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (selection : ExtractionChoice p primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result selection e)
    {ctx : SproutInventoryContext p providers.script native circuit Ed25519.concreteSha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout book.current.active incumbentSprout)
    (modeSelected : providers.joinSplitSignatures = some mode)
    (signatures : ∀ b, Returned (backend providers) b → JoinSplitSignatureAuthorizer mode.deployment (realize b))
    (sproutExtract : ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := p) circuit call)
    (sproutSecurity : ReplaySproutSecurity ctx
      (localGroth16SproutReplayRoute ⟨laws.resources, laws.preparation, laws.completion⟩ trees
        (fun b issued => replayBackend_sproutAuthorizer (realizes b (backend_sproutAuthorizer proofs issued)))
        hash ran success (fun e mem => (security e mem).era)
        (localReplaySproutSignatureOfReturned ⟨laws.resources, laws.preparation, laws.completion⟩ modeSelected signatures ran success)
        sproutExtract)
      base initialSprout) :
    ∃ (origin : Path) (atOrigin liveSprout : SproutInventory) (live : Inventory) (edges : List Edge),
      ∃ (retained : SproutInventoryContext p providers.script native circuit Ed25519.concreteSha512 result.book.current.active),
        SproutInventory.History ctx base initialSprout origin atOrigin ∧
        SproutInventory.History retained base initialSprout origin atOrigin ∧
        OpenedHistory retained base (Inventory.initial notes) initialSprout edges live liveSprout ∧
        openedAssetValue result.book.current.active.state live liveSprout + skippedValue edges =
          openedAssetValue base.state (Inventory.initial notes) initialSprout +
            scheduledIssuance base.state result.book.current.active.state + seedCredit base.state result.book.current.active.state := by
  obtain ⟨_, origin, prior, _, fresh, _, live, held, liveSprout, _, _, _, retained,
    _, _, _, _, _, _, _, _, _, _, _, _, atOld, atNew, history, _, conserved⟩ :=
    publishFullLocalGroth16Opened laws trees proofs
      (fun b issued => replayBackend_sproutAuthorizer (realizes b (backend_sproutAuthorizer proofs issued)))
      keysSelected pedersen hash cut incumbent old before contenders withinCut ran success extract selection security
      sprout
      (localReplaySproutSignatureOfReturned ⟨laws.resources, laws.preparation, laws.completion⟩ modeSelected signatures ran success)
      sproutExtract sproutSecurity
  exact ⟨origin, held, liveSprout, live, prior ++ fresh, retained, atOld, atNew, history,
    by simpa only [history.pools.loss_zero, Int.add_zero] using conserved⟩

end Downstream.ActiveSproutMonetary
