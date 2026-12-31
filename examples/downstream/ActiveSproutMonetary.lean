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

private theorem frozen_extension {p script native circuit sha512 base initial cutOpenings live common tip full fresh rest}
    {ctx : SproutInventoryContext p script native circuit sha512 full}
    (prior : SproutInventory.History ctx base initial cutOpenings common live)
    (tail : Suffix common fresh tip) (kept : Suffix tip rest full)
    (frozen : ∀ e ∈ fresh, e.result.prepared.era = .nu7) :
    SproutInventory.History ctx base initial cutOpenings tip live := by
  induction tail generalizing rest with
  | here => exact prior
  | @next earlier parent issued source result _ ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    have link : Suffix parent [edge] ⟨result.after, edge :: parent.records⟩ := .next .here
    have before := ih (link.sproutAppend kept) (fun e mem => frozen e (List.mem_append_left _ mem))
    have atEdge : ctx.EdgeAt parent.records.reverse.length edge := ⟨kept.sproutLastAt, before.inScope⟩
    have empty := SproutInventory.noRows_of_nu7 ctx atEdge (frozen edge (by simp [edge]))
    exact .next before kept before.inScope (SproutInventory.EdgeStepAt.of_empty atEdge empty live)

/-- Proof-level regression: a positive V4 output from the last active row is
newly live after the NU6.3 edge. An admitted NU7 tail freezes that exact
inventory. A rejected replay that made private progress leaves it intact,
and a healthy publication extending the frozen tip consumes the preserved
history and family rather than assuming or recomputing its inventory. The
worker returns are premises, not fabricated executions. -/
theorem active_freeze_refusal_then_continuation
    {p providers realize limit book rejectedKey refused retryKey published primitives authority
      base initial initialSprout cutOpenings edges poolLive native circuit sha512 parent beforeSprout
      issued input accepted firstFrozen restFrozen j site}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (localTrees : providers.localSprout = true)
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges poolLive)
    {ctx : SproutInventoryContext p providers.script native circuit sha512 book.current.active}
    (before : SproutInventory.History ctx base initialSprout cutOpenings parent beforeSprout)
    (frozenTail : Suffix ⟨accepted.after, ⟨issued, input, parent.state, accepted⟩ :: parent.records⟩
      (firstFrozen :: restFrozen) book.current.active)
    (activeEra : accepted.prepared.era = .nu6_3)
    (frozenEra : ∀ e ∈ firstFrozen :: restFrozen, e.result.prepared.era = .nu7)
    (activeSecurity : SproutInventory.EdgeSecurity ctx ⟨frozenTail.sproutLastAt, before.inScope⟩ base cutOpenings)
    (row : (⟨issued, input, parent.state, accepted⟩ : Edge).sproutSites[j]? = some site)
    (lastRow : j + 1 = (⟨issued, input, parent.state, accepted⟩ : Edge).sproutSites.length) (slot : Slot)
    (positive : ((ctx.selection ⟨frozenTail.sproutLastAt, before.inScope⟩ row).witness.new slot).value ≠ 0)
    (failed : Returned (publishRetained providers limit realize book rejectedKey) refused)
    (rejected : refused.status = .rejected) (_privateProgress : 0 < refused.progress)
    (retry : Returned (publishRetained providers limit realize refused.book retryKey) published)
    (healthy : published.status = .published) (advanced : 0 < published.progress)
    (atTip : retryKey.ancestor = refused.book.current.active.records.length)
    (retryEra : ∀ e, ReplayScope refused.book retryKey published e → e.result.prepared.era = .nu7) :
    let producer : Edge := ⟨issued, input, parent.state, accepted⟩
    let atProducer : ctx.EdgeAt parent.records.reverse.length producer :=
      ⟨frozenTail.sproutLastAt, before.inScope⟩
    let picked := ctx.selection atProducer row
    let held := SproutInventory.output producer site j picked.witness slot
    ∃ (same : refused.book.current.active = book.current.active) (live : SproutInventory) (fresh : List Edge),
      ∃ (added : Suffix refused.book.current.active fresh published.book.current.active)
        (next : SproutInventoryContext p providers.script native circuit sha512 published.book.current.active),
        fresh ≠ [] ∧ picked.call.row.input.revision = .groth16 ∧ held.note.value ≠ 0 ∧
        held ∉ beforeSprout ∧ held ∈ live ∧
        SproutInventory.History ctx base initialSprout cutOpenings
          ⟨accepted.after, producer :: parent.records⟩ live ∧
        SproutInventory.History ctx base initialSprout cutOpenings book.current.active live ∧
        SproutInventory.History (same.symm ▸ ctx) base initialSprout cutOpenings refused.book.current.active live ∧
        KeepsSproutAssignments (same.symm ▸ ctx) next .here added ∧
        SproutInventory.History next base initialSprout cutOpenings published.book.current.active live ∧
        FrozenSproutBoundary accepted.after live (SproutInventory.discrepancy base.state initialSprout) ∧
        FrozenSproutBoundary published.book.current.active.state live
          (SproutInventory.discrepancy base.state initialSprout) := by
  dsimp only
  let producer : Edge := ⟨issued, input, parent.state, accepted⟩
  let atProducer : ctx.EdgeAt parent.records.reverse.length producer := ⟨frozenTail.sproutLastAt, before.inScope⟩
  let picked := ctx.selection atProducer row
  let held := SproutInventory.output producer site j picked.witness slot
  obtain ⟨live, activeStep⟩ := SproutInventory.EdgeStepAt.of_security before frozenTail activeSecurity
  have active : SproutInventory.History ctx base initialSprout cutOpenings
      ⟨accepted.after, producer :: parent.records⟩ live := .next before frozenTail before.inScope activeStep
  have nonreused : held ∉ beforeSprout := by
    intro member
    have earlier := before.beforePosition held member
    change parent.state.sprout.current.leafCount + 2 * j + slot.val <
      parent.state.sprout.current.leafCount at earlier
    omega
  have afterCut : base.records.reverse.length ≤ parent.records.reverse.length := by
    obtain ⟨_, suffix⟩ := before.suffix
    have := suffix.sproutLength
    omega
  have created : held ∈ live :=
    active.last_row_output afterCut (by simp [producer]) lastRow atProducer row slot
  have v4 := actionEraSproutGroth16 (picked.call.source ctx.history)
    (.inl (by rw [ctx.selection_edge atProducer row]; exact activeEra)) picked.call.checked
  have frozen := frozen_extension active frozenTail .here frozenEra
  obtain ⟨same, _, preserved, _⟩ := publishOpenedRefused incumbent ctx frozen failed (by simp [rejected])
  obtain ⟨tip, common, fresh, _, owns, _, rewound, added, sources, seen, progress⟩ :=
    publishRetained_sproutSource laws localTrees retry healthy
  have cutAtTip := congrArg Ticket.ancestor owns
  change retryKey.ancestor = Selection.cut refused.book.current.active tip.path at cutAtTip
  have noRewind : handles refused.book tip = [] := by simp [handles, ← cutAtTip, atTip]
  rw [noRewind] at rewound
  have commonEq : refused.book.current.active = common := Except.ok.inj rewound
  subst common
  have rewindAtTip : rewind refused.book.current.generation refused.book.current.active (handles refused.book tip) =
      .ok refused.book.current.active := by simpa only [noRewind] using rewound
  let kept : SproutInventoryContext p providers.script native circuit sha512 refused.book.current.active :=
    same.symm ▸ ctx
  have observed : ∀ e ∈ fresh, SproutReplaySource p providers.script e := seen
  have era : ∀ e ∈ fresh, e.result.prepared.era = .nu7 :=
    fun e mem => retryEra e ⟨tip, refused.book.current.active, fresh, owns, rewindAtTip, added, mem⟩
  have history := sproutHistory_of_suffix kept.history added observed
  have noFreshProof {i r} (call : SproutProofAt p.blake published.book.current.active i r)
      (member : call.edge ∈ fresh) :
      ∃ choice : SproutAssignment native circuit sha512 p.blake published.book.current.active i r, choice.call = call := by
    have admitted := (observed call.edge member).1.prepared.admission
    have selected : call.edge.result.checked.scope.prepared.era = .nu7 := era call.edge member
    rw [selected] at admitted
    have empty := (SproutFrozen.ofNu7 admitted).noSites history call.retained
    have lookup : call.edge.sproutSites[r]? = some call.row.site := call.rowAt
    simp [empty] at lookup
  let next := sproutLifecycle_of_suffix kept .here added kept.history observed noFreshProof
  have keptChoices := sproutLifecycle_keeps kept .here added kept.history observed noFreshProof
  have newPrefix := preserved.sprout.onPrefix next .here added keptChoices.start (by
    intro i r inScope original
    have selected := keptChoices.same i r inScope original
    exact ⟨selected.1.symm, selected.2.2.symm⟩)
  have continued := frozen_extension newPrefix added .here era
  have nonempty : fresh ≠ [] := by
    intro empty
    have len := congrArg List.length sources
    simp [empty] at len
    omega
  have activeBoundary := FrozenSproutBoundary.ofInventory accepted.after live
  have gap := active.discrepancy
  change SproutInventory.discrepancy accepted.after live = _ at gap
  rw [gap] at activeBoundary
  have continuedBoundary := continued.frozenBoundary
  exact ⟨same, live, fresh, added, next, nonempty, v4, positive, nonreused, created, active, frozen,
    preserved.sprout, keptChoices, continued, activeBoundary, continuedBoundary⟩

end Downstream.ActiveSproutMonetary
