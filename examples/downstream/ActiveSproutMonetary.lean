import Zcash.Runtime.Historical.ReturnedOpeningFamily

namespace Downstream.ActiveSproutMonetary

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary Zcash.Runtime.Historical.BranchProbe
open Zcash.Runtime.Historical.BranchProbe.WorkerLocalExecution
open Zcash.Runtime.Historical.BranchProbe.WorkerPublication (chooseRetained persistAttempt)
open Zcash.Primitives
open Zcash.Validation.Historical.JoinSplitPlan
  (selectedCircuit CertifiedCircuit ProofCall CircuitModel)
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Network.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Pools.Sprout.Statement

private def worker (providers : Providers) (equihash : Bool) (backend : Backend Transport) : Backend Transport :=
  WorkerAuthorization.configured providers equihash false backend

private theorem worker_base (providers : Providers) (equihash : Bool) (base : Backend Transport) :
    worker providers equihash base = withSelectedState providers
      (if equihash && !providers.state.verdicts then withEquihash base else base) := by
  cases gate : (equihash && !providers.state.verdicts) <;>
    simp [worker, WorkerAuthorization.configured, gate]

private theorem workerProof {p b} (equihash : Bool) (selected : p.sproutGroth16.mode ≠ .native)
    (issued : Returned (backend p) b) : JoinSplitProofAuthorizer p (worker p equihash b) := by
  rw [worker_base]
  intro scope rows calls ran
  exact worker_sproutAuthorizer selected issued (equihash && !p.state.verdicts)
    scope rows calls (WorkerAuthorization.selectedState_returned ran)

private theorem workerSignature {p b mode} (equihash : Bool) (selected : p.joinSplitSignatures = some mode)
    (issued : Returned (backend p) b) : JoinSplitSignatureAuthorizer mode.deployment (worker p equihash b) := by
  rw [worker_base]
  intro scope rows calls ran
  exact worker_signatureAuthorizer selected issued (equihash && !p.state.verdicts)
    scope rows calls (WorkerAuthorization.selectedState_returned ran)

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
    publishRetained_groth16 laws (fun _ issued => workerProof equihash selected issued) ran success
  exact (verified call.edge (fresh.on_suffix owned rewound suffix)).checked
    (by simpa only [hash] using call.checked) covered

/-- The route returns the exact designated raw assignment at every reached
call. It does not impose a new law on inherited sites. -/
def UsesSproutReturns {p script c book key result} {experiment : SproutExtractionExperiment p c}
    (route : ReturnedSproutReplay p script (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result)
    (returns : ReplaySproutReturns p c book key result experiment) : Prop :=
  ∀ {i j} (call : SproutProofAt p.blake result.book.current.active i j)
    (member : ReplayScope book key result call.edge),
    (route.extract call member).assignment = (returns call member).assignment

/-- The installed assignment at each in-scope original site on the fresh
suffix is the designated return for its own call. -/
def FreshSproutAssignments {p script native c book key result common discarded fresh}
    {experiment : SproutExtractionExperiment p c}
    (replay : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native (selectedCircuit c.artifact) Ed25519.concreteSha512 book.current.active)
    (route : ReturnedSproutReplay p script (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result)
    (returns : ReplaySproutReturns p c book key result experiment) : Prop :=
  let installed := replay.returnedLifecycle incumbent route
  ∀ {i j} (_later : common.records.reverse.length ≤ i) (inScope : incumbent.start ≤ i)
    (original : SproutOriginalAt result.book.current.active i j),
    let picked := installed.assignments i j inScope original
    ∃ member : ReplayScope book key result picked.call.edge, picked.assignment = (returns picked.call member).assignment

theorem fresh_assignments_eq_designated {p script native c book key result common discarded fresh}
    {experiment : SproutExtractionExperiment p c}
    (replay : SproutReplayCut book key result common discarded fresh)
    (incumbent : SproutInventoryContext p script native (selectedCircuit c.artifact) Ed25519.concreteSha512 book.current.active)
    {route : ReturnedSproutReplay p script (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result}
    {returns : ReplaySproutReturns p c book key result experiment} (uses : UsesSproutReturns route returns) :
    FreshSproutAssignments replay incumbent route returns := by
  intro i j later inScope original
  let installed := replay.returnedLifecycle incumbent route
  let call := Classical.choice (installed.history.proofAt original)
  let member := replay.scope (SproutProofAt.fresh replay.new call later)
  change ∃ reached : ReplayScope book key result (installed.assignments i j inScope original).call.edge,
    (installed.assignments i j inScope original).assignment =
      (returns (installed.assignments i j inScope original).call reached).assignment
  rw [show installed.assignments i j inScope original = route.select call member from
    replay.returnedLifecycle_fresh incumbent route later inScope original]
  exact ⟨member, uses call member⟩

private noncomputable def certifiedReturns
    {p providers equihash limit book key result c} {experiment : SproutExtractionExperiment p c}
    (localMode : WorkerLocalExecution.LocalSelection p providers)
    (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
    (ran : Returned (publishRetained providers limit (worker providers equihash) book key) result)
    (success : result.status = .published) (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (signature : ReplaySproutSignature p Ed25519.concreteSha512 book key result)
    (returns : ReplaySproutReturns p c book key result experiment) :
    ReturnedSproutReplay p providers.script (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result :=
  let laws := configuredLocalIO localMode equihash true
  localReturnedSproutReplay ⟨laws.resources, laws.preparation, laws.completion⟩ trees
    (fun _ issued => workerProof equihash proofs issued)
    localMode.blake ran success domain signature (certifiedSproutExtract c returns)

private noncomputable def certifiedStreamedReturns
    {p providers equihash context spool failed limit book key result c mode}
    {experiment : SproutExtractionExperiment p c} (localMode : WorkerLocalExecution.LocalSelection p providers)
    (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
    (modeSelected : providers.joinSplitSignatures = some mode)
    (ran : Returned (chooseRetained providers (worker providers equihash) (persistAttempt context spool failed) limit book key) result)
    (published : result.status = .published) (domain : ∀ e, ReplayScope book key result e → ActionEra e.result.prepared)
    (returns : ReplaySproutReturns p c book key result experiment) :
    ReturnedSproutReplay p providers.script (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result :=
  let laws := configuredLocalIO localMode equihash true
  streamedReturnedSproutReplay (signatureMode := mode) ⟨laws.resources, laws.preparation, laws.completion⟩
    trees (fun _ issued => replayBackend_sproutAuthorizer (workerProof equihash proofs issued))
    (fun _ issued => workerSignature equihash modeSelected issued) localMode.blake ran published domain
    (certifiedSproutExtract c returns)

/-- All five opened pool histories are about the actual retained worker.
The worker's own signature and proof authorizers are used together with
its local state decorator; no authorization meaning for a removed native
job is supplied. The loaded circuit is used only for fresh proof knowledge;
the incumbent assignments and cut openings stay fixed, and the fresh
assignments are exactly the designated returns. Relative conservation needs
no initial coverage or backing. -/
def Conservation {p : Interpreters} (c : CertifiedCircuit) (experiment : SproutExtractionExperiment p c) : Prop :=
  ∀ {providers equihash limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory
      native initialSprout cutOpenings incumbentSprout mode}
    (localMode : WorkerLocalExecution.LocalSelection p providers)
    (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
    (keysSelected : providers.localSapling = some keys)
    (cut : CertifiedCut p primitives base notes witnesses)
    (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active oldEdges oldInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
    (ran : Returned (publishRetained providers limit (worker providers equihash) book key) result)
    (success : result.status = .published)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (security : ∀ e, ReplayScope book key result e →
      ReplayEdgeSecurity cut incumbent key result (FullLocalReplay.extractionChoice extract) e)
    {ctx : SproutInventoryContext p providers.script native (selectedCircuit c.artifact) Ed25519.concreteSha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (modeSelected : providers.joinSplitSignatures = some mode)
    (sproutReturns : ReplaySproutReturns p c book key result experiment),
    let laws := configuredLocalIO localMode equihash true
    let route := certifiedReturns localMode trees proofs ran success (fun e mem => (security e mem).era)
      (localReplaySproutSignatureOfReturned ⟨laws.resources, laws.preparation, laws.completion⟩ modeSelected
        (fun _ issued => workerSignature equihash modeSelected issued) ran success) sproutReturns
    ∀ (_sproutSecurity : ReturnedSproutSecurity ctx route base initialSprout cutOpenings),
    ∃ (origin : Path) (atOrigin liveSprout : SproutInventory) (live : Inventory) (prior discarded fresh : List Edge),
      ∃ replay : SproutReplayCut book key result origin discarded fresh,
        let retained := replay.returnedLifecycle ctx route
        let edges := prior ++ fresh
        KeepsSproutAssignments ctx retained replay.old replay.new ∧
        FreshSproutAssignments replay ctx route sproutReturns ∧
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
              storedNsmSeedCredit base.state.profile.consensus result.book.current.active.state.height)

theorem conservation_on_local_replay {p : Interpreters} (c : CertifiedCircuit)
    (experiment : SproutExtractionExperiment p c) : Conservation c experiment := by
  intro providers equihash limit book key result keys base primitives notes witnesses subsequent oldEdges oldInventory
    native initialSprout cutOpenings incumbentSprout mode localMode trees proofs keysSelected cut incumbent
    old contenders withinCut ran success extract security ctx sprout modeSelected sproutReturns laws returned sproutSecurity
  have monetary := fullLocalPublishedOfReturn (fun _ _ _ done => attemptWithLocalIronwood_observed laws done)
    keysSelected localMode.pedersen localMode.blake cut incumbent old contenders
    withinCut (publishRetained_returned.mp ran) success extract security
  obtain ⟨_, origin, prior, discarded, fresh, _, live, held, liveSprout, _, _, replay,
    _, _, _, _, _, _, _, _, keeps, atOld, atNew, history⟩ := monetary.openedFromReturns sprout returned sproutSecurity
  exact ⟨origin, held, liveSprout, live, prior, discarded, fresh, replay, keeps,
    fresh_assignments_eq_designated replay ctx (fun _ _ => rfl), atOld, atNew, history,
    by simpa only [history.pools.loss_zero, Int.add_zero] using history.conservation cut.openings.valid,
    history.absoluteBound cut⟩

/-- Produce one dependent result offline using the Lean reference loader, not
an accelerated execution receipt. Reuse it without reopening setup files. -/
@[no_expose] def loadRetained (files : Zcash.Pools.SetupInputFiles) :
    IO (Except CertifiedCircuit.LoadError { c : CertifiedCircuit //
      ∀ {p} (experiment : SproutExtractionExperiment p c), Conservation c experiment }) := do
  return (← CertifiedCircuit.loadReference files).map fun c => ⟨c, conservation_on_local_replay c⟩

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

private theorem cut_inventory_at_length {p script native circuit sha512 full base tip initial openings live}
    {ctx : SproutInventoryContext p script native circuit sha512 full}
    (history : SproutInventory.History ctx base initial openings tip live)
    (atCut : tip.records.reverse.length = base.records.reverse.length) : live = initial := by
  cases history with
  | cut => rfl
  | @next parent before after issued source result rest prior kept scope step =>
    obtain ⟨_, earlier⟩ := prior.suffix
    have length := earlier.sproutLength
    simp only [List.length_reverse, List.length_cons] at atCut length
    omega

private theorem consume_singleton {input : SproutInventory.Input} {seed : SproutHolding} {rest : SproutInventory}
    (step : SproutInventory.Consume input [seed] rest) (positive : input.note.value ≠ 0) : rest = [] := by
  have short {xs ys} (consumed : SproutInventory.Consume input xs ys) : ys.length + 1 = xs.length := by
    cases consumed with
    | zero amount => exact (positive amount).elim
    | positive => simp only [List.length_append, List.length_cons]; omega
  exact List.length_eq_zero_iff.mp (by simpa using short step)

-- The model begins with one certified older holding. The first active
-- row actually spends it, rather than fabricating a positive deposit in
-- NU6.3. As this is the only row, the full inventory is its two openings.
private theorem one_active_row_inventory {p script native circuit sha512 full base common openings live seed k producer site}
    {ctx : SproutInventoryContext p script native circuit sha512 full}
    (history : SproutInventory.History ctx base [seed] openings common live)
    (fromCut : k = base.records.reverse.length) (lastBlock : k + 1 = common.records.reverse.length)
    (atProducer : ctx.EdgeAt k producer) (layout : producer.sproutSites = [site])
    (row : producer.sproutSites[0]? = some site)
    (spends : ((ctx.selection atProducer row).witness.old 0).note.value ≠ 0) :
    live = [SproutInventory.output producer site 0 (ctx.selection atProducer row).witness 0,
      SproutInventory.output producer site 0 (ctx.selection atProducer row).witness 1] := by
  cases history with
  | cut => omega
  | @next parent before after issued source result rest prior kept scope ordered =>
    have atParent : k = parent.records.reverse.length := by simpa using lastBlock
    have initialDepth := atParent.symm.trans fromCut
    clear fromCut
    subst k
    have same := Option.some.inj (atProducer.indexed.symm.trans kept.sproutLastAt)
    subst producer
    have seedOnly := cut_inventory_at_length prior initialDepth
    subst before
    have rows : SproutInventory.Rows ctx ⟨kept.sproutLastAt, scope⟩ 0 [site] [seed] live :=
      layout ▸ ordered
    clear ordered
    cases rows with
    | cons selected first remaining =>
      cases remaining
      obtain ⟨_, inputs, checked, updates⟩ := first.checked
      obtain ⟨middle, rest, consume, consumeOther, _, _, installed⟩ := updates.checked
      have positive : (inputs 0).note.value ≠ 0 := by
        rw [(checked 0).note]
        exact spends
      have empty := consume_singleton consume positive
      have noRemainder : rest = [] := by
        have sub := consumeOther.sublist.length_le
        rw [empty, List.length_nil] at sub
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero sub)
      simpa only [noRemainder, List.nil_append] using installed

/-- Focused replacement with a positive V4 holding on the shared portion.
The selected ticket discards at least one original child; its nonempty
replacement has different original inputs, all admitted at NU7. The
inventories returned by `Published.opened` at the common ancestor and the
new frozen tip are the *same two notes* selected by the active creator,
not just equal-valued witnesses. The accepted sources and worker's
public-pool publication certificate are model inputs. -/
theorem frozen_replacement_preserves_active_holdings
    {p script native circuit sha512 primitives base notes witnesses subsequent book key result
      priorEdges priorInventory seed openings oldSprout common oldHead oldTail producer site}
    {incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory}
    {ctx : SproutInventoryContext p script native circuit sha512 book.current.active}
    {priorAuthorized authorized : ∀ {e}, SelectedFamily p primitives e → Prop}
    (settled : Published key result incumbent priorAuthorized authorized)
    (cut : CertifiedCut p primitives base notes witnesses)
    (old : SproutInventory.History ctx base [seed] openings book.current.active oldSprout)
    (route : SproutReplayRoute p script native circuit sha512 book key result)
    (discarded : Suffix common (oldHead :: oldTail) book.current.active)
    (ancestor : key.ancestor = common.records.length)
    (freshProgress : key.ancestor < key.selected.length)
    (differentInputs : key.selected ≠ key.active)
    (frozen : ∀ e, ReplayScope book key result e → e.result.prepared.era = .nu7)
    (lastBlock : base.records.reverse.length + 1 = common.records.reverse.length)
    (atProducer : ctx.EdgeAt base.records.reverse.length producer)
    (active : producer.result.prepared.era = .nu6_3)
    (layout : producer.sproutSites = [site])
    (row : producer.sproutSites[0]? = some site)
    (spends : ((ctx.selection atProducer row).witness.old 0).note.value ≠ 0)
    (positive : ((ctx.selection atProducer row).witness.new 0).value ≠ 0) :
    let picked := ctx.selection atProducer row
    let held := SproutInventory.output producer site 0 picked.witness 0
    let inventory := [held, SproutInventory.output producer site 0 picked.witness 1]
    ∃ (fresh chronological : List Edge) (otherAssets : Inventory),
      ∃ (replay : SproutReplayCut book key result common (oldHead :: oldTail) fresh)
        (next : SproutInventoryContext p script native circuit sha512 result.book.current.active),
        fresh ≠ [] ∧ fresh.map Edge.source ≠ (oldHead :: oldTail).map Edge.source ∧
        (∀ e ∈ fresh, e.result.prepared.era = .nu7) ∧
        picked.call.row.input.revision = .groth16 ∧ held.note.value ≠ 0 ∧ held ∈ inventory ∧
        KeepsSproutAssignments ctx next replay.old replay.new ∧
        SproutInventory.History ctx base [seed] openings common inventory ∧
        SproutInventory.History next base [seed] openings common inventory ∧
        OpenedHistory next base (Inventory.initial notes) [seed] openings chronological otherAssets inventory ∧
        FrozenSproutBoundary result.book.current.active.state inventory
          (SproutInventory.discrepancy base.state [seed]) := by
  dsimp only
  have proved := settled.opened cut old route (by
    intro base removed fresh replay parent before issued source accepted rest previous next member nonempty
    exact (nonempty (SproutInventory.noRows_of_nu7 (replay.lifecycle ctx route)
      ⟨next.sproutLastAt, previous.inScope⟩ (frozen _ (replay.scope member)))).elim)
  obtain ⟨tip, actualCommon, prior, removed, fresh, _, live, heldAtCut, liveSprout,
    _, _, replay, next, owns, _, compared, rewound, _, sources, _, _, _, _, _, keeps,
    retainedOld, retainedNew, accounting, boundary, _⟩ := proved
  have depth := congrArg Ticket.ancestor owns
  change key.ancestor = Selection.cut book.current.active tip.path at depth
  have chronology := congrArg List.reverse discarded.sproutChronology
  simp only [List.reverse_reverse, List.reverse_append] at chronology
  have handlesEq : handles book tip = (oldHead :: oldTail).reverse.map (handle book.current.generation) := by
    simp only [handles, ← depth, ancestor, chronology, List.length_append, Nat.add_sub_cancel,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have reaches := discarded.restore_all book.current.generation
  have sameCommon : actualCommon = common := Except.ok.inj (rewound.symm.trans (by simpa only [handlesEq] using reaches))
  subst actualCommon
  have sameOld := List.append_cancel_left (replay.old.sproutChronology.symm.trans discarded.sproutChronology)
  subst removed
  have nonempty : fresh ≠ [] := by
    have count := congrArg List.length sources
    have original := congrArg (fun t : Ticket => t.selected.length) owns
    change key.selected.length = (originals tip.path).length at original
    simp [replacement, ← depth] at count
    simp [originals] at original
    intro empty
    rw [empty, List.length_nil] at count
    omega
  have distinct : fresh.map Edge.source ≠ (oldHead :: oldTail).map Edge.source := by
    intro repeated
    have original : originals result.book.current.active = originals book.current.active := by
      simp only [originals, replay.new.sproutChronology, discarded.sproutChronology, List.map_append, repeated]
    exact differentInputs ((congrArg Ticket.selected owns).trans
      (compared.1.symm.trans (original.trans (congrArg Ticket.active owns).symm)))
  have eras e (member : e ∈ fresh) := frozen e (replay.scope member)
  have oldHolding := one_active_row_inventory retainedOld rfl lastBlock atProducer layout row spends
  have onCommon : common.records.reverse[base.records.reverse.length]? = some producer := by
    have found := atProducer.indexed
    rw [discarded.sproutChronology, List.getElem?_append_left (by omega)] at found
    exact found
  have newAt : next.EdgeAt base.records.reverse.length producer :=
    ⟨by rw [replay.new.sproutChronology, List.getElem?_append_left (by omega)]; exact onCommon,
      keeps.start.symm ▸ atProducer.inScope⟩
  have preserved := keeps.same _ 0 atProducer.inScope ⟨producer, site, onCommon, row⟩
  have sameWitness : (next.selection newAt row).witness = (ctx.selection atProducer row).witness := preserved.2.2
  have tilt := replay.new.sproutLength
  obtain ⟨lastLive, _, inner, height, liveAtFreeze⟩ := accounting.sprout.frozenAtLength
    (n := common.records.reverse.length) (by omega) (by omega) (by
      intro e member
      rw [replay.new.sproutChronology, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length,
        List.nil_append] at member
      exact eras e member)
  have sameFreeze := Suffix.sproutSameCut inner replay.new height
  subst lastLive
  have finalHolding := one_active_row_inventory liveAtFreeze rfl lastBlock newAt layout row (by simpa only [sameWitness])
  rw [sameWitness] at finalHolding
  let picked := ctx.selection atProducer row
  have v4 := actionEraSproutGroth16 (picked.call.source ctx.history)
    (.inl (by rw [ctx.selection_edge atProducer row]; exact active)) picked.call.checked
  exact ⟨fresh, prior ++ fresh, live, replay, next, nonempty, distinct, eras, v4, positive, by simp,
    keeps, oldHolding ▸ retainedOld, oldHolding ▸ retainedNew, finalHolding ▸ accounting, finalHolding ▸ boundary⟩

open Zcash.Runtime.Historical
open WorkerPublication WorkerReplay WorkerAttempt WorkerAuthorization WorkerSelected
open Zcash.Runtime.ReportRefinement

/-- On the spool-wrapped route, refusal preserves the same openings and
Sprout assignment family, even if a private replacement prefix ran. -/
theorem reuse_cut_after_stream_refusal {p primitives authority script native circuit sha512 providers realize
    context spool failed limit book key result base initial initialSprout cutOpenings edges live liveSprout}
    (incumbent : ExtractedSuffix p primitives authority base initial book.current.active edges live)
    (ctx : SproutInventoryContext p script native circuit sha512 book.current.active)
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active liveSprout)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool failed) limit book key) result)
    (refused : result.status ≠ .published) :
    ∃ same : result.book.current.active = book.current.active,
      let kept : SproutInventoryContext p script native circuit sha512 result.book.current.active := same.symm ▸ ctx
      OpenedHistory kept base initial initialSprout cutOpenings edges live liveSprout ∧ result.book.tips = book.tips := by
  obtain ⟨same, tips⟩ := streamed_state_refused ran refused
  refine ⟨same, ?_, tips⟩
  generalize book.current.active = previous at incumbent ctx sprout same
  generalize result.book.current.active = current at same ⊢
  cases same
  exact ⟨incumbent.history, sprout⟩

/-- The selected source, its reached services and the storage supplied before
publication determine the book first. Conditional openings then refer to that
book and only its fresh suffix, where the route returns exactly the
designated assignment for each original call. No successful publication is
an input. -/
theorem conservation_on_streamed_replay {p providers equihash live} {context : AttemptContext} {spool failed} {run : SelectionProbe.Session}
    {tip final s frame job} {actor : Actor} {ref : IO.Ref Actor} {sink snapshot} {line : String} {ceiling : Nat}
    (c : CertifiedCircuit) (experiment : SproutExtractionExperiment p c)
    (wire : Lean.Json.parse line = .ok frame) (funded : line.utf8ByteSize ≤ ceiling)
    (current : actor.controller = run.book.current) (opened : actor.selection = some run)
    (op : context.operation = some "workPublish")
    (owner : context.owner = [run.book.current.generation,run.book.revision])
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (contenders : ∀ t ∈ eligible run.book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling t.path)
    (selected : nominate run.book = .ok tip)
    (history : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling run.book.current.active)
    (route : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      Itinerary (OwnedSource p providers true) base.state (replacement run.book tip) final)
    (agrees : ConsensusEq final tip.path.state)
    (services : LocalServices p providers equihash true live)
    (rows : CommandRows)
    (storage :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      AttemptStorage (live .ready) (fun input => live (.checked input)) origin rows
        (attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))) context spool failed)
    (decisionStorage :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
      SelectedDecisionStorage (AttemptReady (live .ready) HistoryStaged.jobBound origin rows checker context spool failed)
        origin rows spool failed run (ticket run.book tip)
        (historicalOutcome context.invocation context.owner context.operation)
        (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
          origin.limit run.book (ticket run.book tip)))
    (initial : ∀ base, rewind run.book.current.generation run.book.current.active (handles run.book tip) = .ok base →
      live .ready ⟨base,run.book.current.generation⟩ (replacement run.book tip) job 0 s)
    (issuances : (replacement run.book tip).length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (measured : rows.attempts.length = (replacement run.book tip).length)
    (output :
      let origin := ReplayOrigin.selected run.book tip job 0 s
      let checker := attemptWith providers origin.limit (replayBackend providers (configured providers equihash false))
      WorkerServed.Output sink snapshot ref actor context spool failed (line.utf8ByteSize + 1) (WorkerServed.observed frame)
        (WorkerServed.dispatch providers equihash context spool failed run frame) (ticket run.book tip) s
        (SelectedAcknowledged origin rows checker context spool failed run (ticket run.book tip)
          (historicalOutcome context.invocation context.owner context.operation)
          (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
            origin.limit run.book (ticket run.book tip))) rows.fragments) :
    let choose := chooseRetained providers (worker providers equihash) (persistAttempt context spool failed)
    let origin := ReplayOrigin.selected run.book tip job 0 s
    let limit := origin.limit
    let checker := attemptWith providers limit (replayBackend providers (worker providers equihash))
    let select := WorkerServed.dispatch providers equihash context spool failed run frame
    let key := ticket run.book tip
    WorkerReplay.At (selectedCommand sink snapshot ref actor context spool failed (line.utf8ByteSize + 1)
      (WorkerServed.observed frame) select) s (fun _ t =>
        ∃ (result : Result) (u : WorkerReplay.World)
          (ran : Returned (choose limit run.book key) result) (published : result.status = .published),
          Matches result.book.current.active tip.path ∧
          Greatest run.book.tips run.book.limits run.book.current.active tip ∧
          SelectedAcknowledged origin rows checker context spool failed run key
            (historicalOutcome context.invocation context.owner context.operation) (choose limit run.book key) result u ∧
          WorkerActor.Delivered sink snapshot ref actor context spool (line.utf8ByteSize + 1)
            (WorkerServed.observed frame) key result u t rows.fragments ∧
          let book := run.book
          let key := ticket book tip
          ∀ {keys base primitives notes witnesses subsequent oldEdges oldInventory native initialSprout
            cutOpenings incumbentSprout mode}
            (localMode : WorkerLocalExecution.LocalSelection p providers)
            (trees : providers.localSprout = true) (proofs : providers.sproutGroth16.mode ≠ .native)
            (keysSelected : providers.localSapling = some keys)
            (cut : CertifiedCut p primitives base notes witnesses)
            (incumbent : ExtractedSuffix p primitives (cutAuthority notes witnesses subsequent)
              base (Inventory.initial notes) book.current.active oldEdges oldInventory)
            (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
            (withinCut : book.current.active.records.length - key.ancestor ≤ oldEdges.length)
            (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
            (security : ∀ e, ReplayScope book key result e →
              ReplayEdgeSecurity cut incumbent key result (FullLocalReplay.extractionChoice extract) e)
            {ctx : SproutInventoryContext p providers.script native (selectedCircuit c.artifact) Ed25519.concreteSha512 book.current.active}
            (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
            (modeSelected : providers.joinSplitSignatures = some mode)
            (sproutReturns : ReplaySproutReturns p c book key result experiment)
            (sproutSecurity : ReturnedSproutSecurity ctx
              (certifiedStreamedReturns localMode trees proofs modeSelected ran published
                (fun e mem => (security e mem).era) sproutReturns) base initialSprout cutOpenings),
            ∃ route : ReturnedSproutReplay p providers.script
              (selectedCircuit c.artifact) Ed25519.concreteSha512 book key result,
              UsesSproutReturns route sproutReturns ∧
              (∀ e, ReplayScope book key result e → LocalStateObserved p providers.state providers.receiptMode e) ∧
              PublishedOpenedFromReturns (initialSprout := initialSprout) (cutOpenings := cutOpenings)
                key result incumbent ctx route (FullLocalReplay.extractionChoice extract).Chosen) := by
  obtain ⟨_,_,_,_,reached⟩ := WorkerServed.serve_local_original wire funded current opened op owner
    command unique (fun t mem => (contenders t mem).work) selected history.spine
    (fun base cut => owned_itinerary (route base cut) equihash) agrees services
    rows storage decisionStorage initial issuances measured output
  apply reached.weaken
  rintro _ t ⟨result,u,published,⟨ran,matched,greatest,_,_,acknowledged⟩,delivered⟩
  refine ⟨result,u,ran,published,matched,greatest,acknowledged,delivered,?_⟩
  intro book key keys base primitives notes witnesses subsequent oldEdges oldInventory native initialSprout cutOpenings
    incumbentSprout mode localMode trees proofs keysSelected cut incumbent old withinCut
    extract security ctx sprout modeSelected sproutReturns sproutSecurity
  let laws := configuredLocalIO localMode equihash true
  let sproutRoute := certifiedStreamedReturns localMode trees proofs modeSelected ran published
    (fun e mem => (security e mem).era) sproutReturns
  have monetary := streamedFullLocalPublished laws keysSelected localMode.pedersen localMode.blake cut incumbent old
    contenders withinCut ran published extract security
  obtain ⟨_, _, _, owned, _, _, rewound, suffix, _, _, seen⟩ :=
    configured_retained localMode trees contenders ran published
  exact ⟨sproutRoute, (fun _ _ => rfl), (fun e fresh => (seen e (fresh.on_suffix owned rewound suffix)).2),
    monetary.openedFromReturns sprout sproutRoute sproutSecurity⟩

open SaplingGroth16 SaplingCircuit in
private noncomputable def inventorySaplingReturns {keys scope} (inventory : LocalChecked keys scope)
    (r : BalanceReturns LocalTranscript) : BalanceReturns LocalTranscript := by
  classical
  let recorded := fun t => ∃ site ∈ inventory.sites, site.transcript = t
  exact ⟨fun t => if recorded t then r.assignments t else none,
    fun t => if recorded t then r.binding t else none, r.paired⟩

open SaplingGroth16 SaplingCircuit SaplingEquationCircuit in
/-- Model regression: the designated extractor can return nothing outside
the successful inventory. The same setup and verifier equations would make
the old `Original`-only extraction premise require a return there. -/
theorem sapling_returns_only_at_recorded_sites {keys} {e : Edge} {artifact parameters}
    {inventory : LocalChecked keys e.result.checked.scope}
    (ran : checkLocal keys e.result.checked.scope = .ok inventory)
    (matrices : checkSystems artifact = true) (certs : Certificates keys artifact parameters)
    (r : BalanceReturns LocalTranscript)
    (events : ∀ (slot : Nat) (site : LocalSite keys), inventory.sites[slot]? = some site →
      let guarded := inventorySaplingReturns inventory r
      site.BalanceSecurity (selected matrices) guarded ∧
        ProofExtraction (selection keys artifact) guarded.assignments site.transcript site.plan site.proofBytes)
    (outside : LocalSite keys) (original : outside.Original e.result.checked.scope e.source.raw)
    (missing : ¬ ∃ site ∈ inventory.sites, site.transcript = outside.transcript) :
    ∃ security : JointSaplingSecurity keys e,
      security.returns = inventorySaplingReturns inventory r ∧
      ¬ (∀ site : LocalSite keys, site.Original e.result.checked.scope e.source.raw →
        ProofExtraction (selection keys artifact) security.returns.assignments
          site.transcript site.plan site.proofBytes) := by
  classical
  let security : JointSaplingSecurity keys e := ⟨artifact, parameters, matrices, certs,
    inventorySaplingReturns inventory r, fun slot site ⟨actual, checked, atSite⟩ =>
      events slot site (Except.ok.inj (checked.symm.trans ran) ▸ atSite)⟩
  refine ⟨security, rfl, ?_⟩
  intro broad
  obtain ⟨a, returned, _⟩ :=
    broad outside original (certifiedSetup certs) outside.selectedRows
  change (inventorySaplingReturns inventory r).assignments outside.transcript = some a at returned
  simp [inventorySaplingReturns, missing] at returned

open Zcash.Primitives.Ironwood.Deployment (Extracted)
open Zcash.Pools.Orchard.Statement (AuxiliaryInputs)

-- A proof-only original site does not demand producer evidence.
example {result raw slot} {site : Zcash.Chain.Historical.Ironwood.LocalSite result}
    (_original : site.source.Original result.prepared result.commitments.projection raw)
    (unsigned : site.signatureCheck = none) : ¬ ReturnedActionAt slot site := by
  intro reached
  have signed := reached.full
  simp [LocalAuthorization.Site.Full, unsigned] at signed

/-- Model regression: the two sites come from the same authorized finisher
inventory and can repeat their public anchor and balance. Even with the
correct site, slot and producer at each side, swapping their distinct
designated returns does not satisfy the accounting opening premise. -/
theorem repeated_action_data_rejects_swapped_returns
    {keys e primitives sha hash sinsemilla pedersen} {out : Finished LocalDecision.check}
    (security : FullLocalOpeningSecurity keys primitives e)
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    {inventory leftSlot rightSlot} {left right : Zcash.Chain.Historical.Ironwood.LocalSite out.result}
    (returned : out.action = some inventory)
    (atLeft : inventory.val[leftSlot]? = some left) (atRight : inventory.val[rightSlot]? = some right)
    (_repeated : left.plan.anchor = right.plan.anchor ∧ left.source.tail.balance = right.source.tail.balance) :
    let ran := fullLocalActionRun done.source.action returned
    let leftProducer := (security.action same leftSlot left ⟨inventory, ran, atLeft⟩).family
    let rightProducer := (security.action same rightSlot right ⟨inventory, ran, atRight⟩).family
    ∀ (leftWs rightWs : List AuxiliaryInputs),
      Extracted (input left.source left.plan) leftProducer primitives leftWs →
      Extracted (input right.source right.plan) rightProducer primitives rightWs →
      leftWs ≠ rightWs →
      leftSlot ≠ rightSlot ∧
      ¬ Extracted (input left.source left.plan) leftProducer primitives rightWs ∧
      ¬ Extracted (input right.source right.plan) rightProducer primitives leftWs := by
  dsimp only
  intro leftWs rightWs leftReturn rightReturn distinct
  refine ⟨?_, fun swapped => distinct (extractedInventory_unique leftReturn swapped),
    fun swapped => distinct (extractedInventory_unique swapped rightReturn)⟩
  intro sameSlot
  subst rightSlot
  have sameSite := Option.some.inj (atLeft.symm.trans atRight)
  subst right
  exact distinct (extractedInventory_unique leftReturn rightReturn)

section SproutModel

open Zcash.Types (Hash32)
open JoinSplitPlan (keySha256 pack PublicInputs logicalInputs)

-- A model JoinSplit with zero-valued old notes. Their path positions can
-- differ because membership is waived, without changing any hash preimage
-- used by its public statement.
private def modeledOld (slot : Slot) (path : Bool) : OldNote :=
  ⟨⟨prfAddr 0 0, 0, BitVec.ofNat 256 slot.val, 0⟩, 0,
    ⟨Vector.replicate _ Hash32.zero, if path then 1 else 0⟩, false⟩

private def modeledHSig : Hash32 :=
  Hash32.ofWireBytes32 Blake2b256.zero.val Blake2b256.zero.property

private def modeledNew (slot : Slot) : Zcash.Pools.Sprout.Statement.Note :=
  ⟨0, 0, prfRho 0 slot modeledHSig, 0⟩

private def modeledWitness (path : Bool) : Witness :=
  ⟨fun slot => modeledOld slot path, modeledNew, 0⟩

private def modeledDescription (tx : Nat) : SproutSource.Description :=
  .groth16 ⟨⟨0, 0, 0,
    (prfNf 0 (modeledOld 0 false).note.rho, prfNf 0 (modeledOld 1 false).note.rho),
    ((modeledNew 0).commitment, (modeledNew 1).commitment), 0, 0,
    (prfMac 0 0 modeledHSig, prfMac 0 1 modeledHSig)⟩,
    ⟨tx * 2048, tx * 2048 + Zcash.Pools.Sprout.Groth16Wire.wireBytes⟩⟩

private def modeledInputs : PublicInputs := logicalInputs (modeledDescription 0) Blake2b256.zero

private def modeledPacked : List Nat := pack .groth16 modeledInputs.packingBytes

private theorem modeledHolds (path : Bool) : Holds modeledInputs (modeledWitness path) := by
  constructor
  · intro _ h
    change false = true at h
    contradiction
  · intro _ h
    exact (h rfl).elim
  · refine ⟨rfl, ?_⟩
    change 0 < 2 ^ 64
    decide
  · intro i
    fin_cases i <;> rfl
  · intro i
    rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    rfl
  · intro i
    fin_cases i <;> rfl

private def modeledCall (tx : Nat) : ProofCall :=
  let description := modeledDescription tx
  { job := ⟨.sproutGroth16, 1, 0, 0, 0, "", tx, 0, [], .empty, .empty, [], none, .empty, .empty⟩
    site := ⟨tx, 0, description⟩
    proofSpan := JoinSplitPlan.Description.proofSpan description
    format := 4
    branchId := 0
    hSigMessage := .empty
    hSig := Blake2b256.zero
    publicBytes := modeledInputs.packingBytes
    input := ⟨.groth16, keySha256 .groth16, .empty, modeledInputs, modeledPacked⟩ }

private def modeledCircuit : CircuitModel where
  Assignment := Bool
  satisfies revision identity packed path :=
    revision = .groth16 ∧ identity = keySha256 .groth16 ∧
    packed = modeledPacked ∧ Holds modeledInputs (modeledWitness path)
  witness path := some (modeledWitness path)

private theorem modeledSatisfies (tx : Nat) (path : Bool) (meaning : Holds modeledInputs (modeledWitness path)) :
    modeledCircuit.Satisfies (modeledCall tx).input path := by
  simpa only [CircuitModel.Satisfies, modeledCircuit, modeledCall, true_and] using meaning

private def modeledReturn (tx : Nat) : SproutExtractionReturn modeledCircuit (modeledCall tx) :=
  let path := decide (tx = 1)
  designatedSproutExtract (circuit := modeledCircuit) (row := modeledCall tx)
    (Knowledge := fun path => Holds modeledInputs (modeledWitness path))
    ⟨path, modeledHolds path⟩ (fun path meaning _ => modeledSatisfies tx path meaning)
    (fun path sat => ⟨modeledWitness path, rfl, sat.2.2.2⟩)

/-- The same designated-return adapter used for certified replay keeps two
source-distinct transaction sites separate despite identical public proof
inputs. Both model assignments satisfy their circuit relation and project
to different valid semantic witnesses. This constructs neither Groth16
acceptance nor a validator IO return. -/
theorem modeled_sprout_sites_keep_designated_returns :
    ∃ (circuit : CircuitModel) (left right : ProofCall)
      (first : SproutExtractionReturn circuit left) (second : SproutExtractionReturn circuit right)
      (a b : circuit.Assignment) (u v : Witness),
      left.site ≠ right.site ∧ left.input = right.input ∧
      first.assignment = a ∧ second.assignment = b ∧ a ≠ b ∧
      circuit.Satisfies left.input first.assignment ∧ circuit.Satisfies right.input second.assignment ∧
      circuit.witness first.assignment = some u ∧ circuit.witness second.assignment = some v ∧
      u ≠ v ∧ Holds left.input.inputs u ∧ Holds right.input.inputs v := by
  refine ⟨modeledCircuit, modeledCall 0, modeledCall 1, modeledReturn 0, modeledReturn 1,
    false, true, modeledWitness false, modeledWitness true, ?_, rfl, rfl, rfl, ?_,
    modeledSatisfies 0 false (modeledHolds false), modeledSatisfies 1 true (modeledHolds true),
    rfl, rfl, ?_, modeledHolds false, modeledHolds true⟩
  · intro same
    exact Nat.zero_ne_one (congrArg SproutSource.Occurrence.txIndex same)
  · intro same
    cases same
  · intro same
    exact Nat.zero_ne_one (congrArg (fun w : Witness => (w.old 0).path.position.val) same)

open Zcash.Pools.Sprout.Circuit Zcash.Pools.Sapling.Circuit.R1CS

@[irreducible] private def modeledAssignment (path : Bool) : Assignment :=
  JoinSplit.produce modeledInputs (modeledWitness path)

private theorem modeledAssignment_project (c : CertifiedCircuit) (path : Bool) :
    JoinSplit.project (modeledAssignment path) = modeledWitness path := by
  unfold modeledAssignment
  exact (JoinSplit.complete c.recognized (modeledHolds path)).2.2

private noncomputable def siblingExperiment {p : Interpreters} (c : CertifiedCircuit)
    (key : Ticket) {leftPath rightPath : Path} {i j : Nat}
    (left : SproutProofAt p.blake leftPath i j) (right : SproutProofAt p.blake rightPath i j) :
    SproutExtractionExperiment p c := by
  classical
  exact ⟨fun ticket path block row call =>
    if ticket = key ∧ path = leftPath ∧ block = i ∧ row = j ∧ HEq call left then
      some (modeledAssignment false)
    else if ticket = key ∧ path = rightPath ∧ block = i ∧ row = j ∧ HEq call right then
      some (modeledAssignment true)
    else none⟩

private theorem modeledKnowledge {p : Interpreters} (c : CertifiedCircuit) {path : Path} {i j : Nat}
    (call : SproutProofAt p.blake path i j) (model : call.row.input.inputs = modeledInputs)
    (revision : call.row.input.revision = .groth16) (choice : Bool) :
    DesignatedSproutKnowledge c call.row (modeledAssignment choice) := by
  unfold modeledAssignment
  intro _ _
  obtain ⟨sat, ports, _⟩ := JoinSplit.complete c.recognized (modeledHolds choice)
  exact ⟨by rw [call.packed, revision, model]; exact ports, sat⟩

/-- Model control: sibling suffixes can repeat the original raw buffer and
proof input at the same two ordinals. Both model witnesses give satisfying
assignments for the same selected circuit, but swapping either assignment
cannot certify it against the fixed experiment at the other call. No
verifier equation or concrete producer execution is asserted. -/
theorem modeled_sprout_siblings_reject_copied_returns {p : Interpreters} (c : CertifiedCircuit)
    (key : Ticket) {common leftPath rightPath : Path} {leftEdges rightEdges : List Edge} {i j : Nat}
    (_leftSuffix : Suffix common leftEdges leftPath) (_rightSuffix : Suffix common rightEdges rightPath)
    (_fresh : common.records.length ≤ i) (different : rightPath ≠ leftPath)
    (left : SproutProofAt p.blake leftPath i j) (right : SproutProofAt p.blake rightPath i j)
    (_raw : left.edge.source.raw = right.edge.source.raw)
    (repeated : left.row.input = right.row.input)
    (model : left.row.input.inputs = modeledInputs) (revision : left.row.input.revision = .groth16) :
    let experiment := siblingExperiment c key left right
    ∃ (l : CertifiedSproutReturn experiment key left) (r : CertifiedSproutReturn experiment key right),
      JoinSplit.project l.assignment = modeledWitness false ∧
      JoinSplit.project r.assignment = modeledWitness true ∧
      (¬ ∃ copied : CertifiedSproutReturn experiment key right, copied.assignment = l.assignment) ∧
      (¬ ∃ copied : CertifiedSproutReturn experiment key left, copied.assignment = r.assignment) := by
  classical
  dsimp only
  let experiment := siblingExperiment c key left right
  let l : CertifiedSproutReturn experiment key left :=
    ⟨modeledAssignment false, by simp [experiment, siblingExperiment], modeledKnowledge c left model revision false⟩
  let r : CertifiedSproutReturn experiment key right :=
    ⟨modeledAssignment true, by simp [experiment, siblingExperiment, different],
      modeledKnowledge c right (by rwa [← repeated]) (by rwa [← repeated]) true⟩
  have la : l.assignment = modeledAssignment false := rfl
  have ra : r.assignment = modeledAssignment true := rfl
  have lp := (congrArg JoinSplit.project la).trans (modeledAssignment_project c false)
  have rp := (congrArg JoinSplit.project ra).trans (modeledAssignment_project c true)
  have noCopy (same : l.assignment = r.assignment) : False := by
    have h := lp.symm.trans ((congrArg JoinSplit.project same).trans rp)
    exact Nat.zero_ne_one (congrArg (fun w : Witness => (w.old 0).path.position.val) h)
  refine ⟨l, r, lp, rp, ?_, ?_⟩
  · rintro ⟨copied, same⟩
    exact noCopy (same.symm.trans (Option.some.inj (copied.returned.symm.trans r.returned)))
  · rintro ⟨copied, same⟩
    exact noCopy ((Option.some.inj (l.returned.symm.trans copied.returned)).trans same)

end SproutModel

#print axioms conservation_on_local_replay
#print axioms conservation_on_streamed_replay
#print axioms modeled_sprout_sites_keep_designated_returns
#print axioms modeled_sprout_siblings_reject_copied_returns
#print axioms repeated_action_data_rejects_swapped_returns

end Downstream.ActiveSproutMonetary
