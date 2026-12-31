import Zcash.Chain.Historical.Ironwood.Installed
import Zcash.Chain.Historical.Ironwood.LocalOrigin
import Zcash.Validation.Historical.Ironwood.LocalDecision
import Zcash.Validation.Historical.Ironwood.LocalFinishProofs

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood
open Zcash.Pools.Orchard.Statement ActionAuthorization

/-- The selected concrete aggregate verifier, stated at the shared encoded
boundary. The witnesses here are public input rows, not circuit witnesses. -/
def LocalDecision.aggregate : RedPallas.Aggregate :=
  fun revision rows bytes =>
    ∃ actions : List PublicInputs,
      actions.map (fun action => action.instanceValues.map encodeBase) = rows ∧
        Selected.Supported ⟨revision, actions, bytes⟩ ∧
        Selected.Accepted ⟨revision, actions, bytes⟩

private theorem LocalDecision.planAggregate {source : Occurrence} {plan : Plan}
    (ran : LocalDecision.check (input source plan) = .accepted) :
    LocalDecision.aggregate source.revision (Pallas.readback source plan).instances source.proofBytes := by
  obtain ⟨supported, accepted⟩ := LocalDecision.check_iff.mp ran
  refine ⟨(input source plan).actions, ?_, supported, accepted⟩
  rw [Pallas.instances_readback, ← input_instances source plan, List.map_map]
  rfl

theorem LocalAuthorization.CheckedOccurrence.localVerification {source : Occurrence}
    (checked : LocalAuthorization.CheckedOccurrence LocalDecision.check true source) :
    Verification (RedPallas.algorithms LocalDecision.aggregate) source checked.plan :=
  RedPallas.verified ((RedPallas.verifyPlan_eq source checked.plan).symm.trans (checked.signed rfl))
    (LocalDecision.planAggregate checked.ran)

theorem LocalAuthorization.Site.localVerification {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) (full : site.Full) :
    Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan :=
  RedPallas.verified (site.signatureVerified full) (LocalDecision.planAggregate site.ran)

theorem LocalAuthorization.Site.localSignatures {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) (full : site.Full) :
    site.Signatures (RedPallas.algorithms LocalDecision.aggregate) :=
  let verified := site.localVerification full
  ⟨verified.spends, verified.binding⟩

end Zcash.Validation.Historical.Ironwood

namespace Zcash.Chain.Historical.Ironwood

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization Zcash.Validation.Historical.Ironwood
open Zcash.Primitives.Pallas Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood
open Zcash.Pools.Orchard.Historical (Bundle Action)
open Zcash.Chain.Historical.ShieldedHistory
open Zcash.Validation.Historical.ShieldedEvents Zcash.Validation.Historical.ShieldedInventory
open Zcash.Accounting.PoolEffects

variable {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
  {algorithms : Algorithms} {p : Primitives}

abbrev LocalSite (result : MixedBlockValidation.Accepted) :=
  LocalAuthorization.Site LocalDecision.check result.checked.scope

abbrev LocalSource (before : State) (raw : ByteArray) (receivedAt : Nat)
    (result : MixedBlockValidation.Accepted) :=
  MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash before ⟨raw, 0, raw.size⟩ receivedAt
    result.checked.scope

variable {site : LocalSite result} {f : Family (input site.source site.plan)} {ws : List AuxiliaryInputs}

/-- The selected checker alone establishes verifier acceptance. A represented
producer still has the same pointwise extraction/failure alternatives. -/
theorem localAlternatives (site : LocalSite result) {support : Supported (input site.source site.plan)}
    {f : Family (input site.source site.plan)} (linked : Matches support f)
    (compatible : Compatible p) :
    (∃ ws, Extracted (input site.source site.plan) f p ws ∧
      ∀ {index : Nat} {use : ActionUse}, site.plan.actions[index]? = some use →
        ∃ w, ws[index]? = some w ∧ ActionRelation group p .postNu63 use.inputs w) ∨ Failure f := by
  rcases linked.alternatives (site.formalPostNu63 support.revision) compatible with ⟨ws, extracted⟩ | failure
  · exact .inl ⟨ws, extracted, fun atUse => SelectedUse.witnessAt extracted.ordered atUse⟩
  · exact .inr failure

private theorem modernEffects (site : LocalSite result) (modern : site.source.revision = .postNu63)
    (rules : SourceCompletionRules result.prepared result.completion result.after) :
    (result.after.orchard.active = true ∧ result.after.orchard.current = result.completion.orchard ∧
      result.after.orchard.anchors = result.prepared.before.orchard.anchors.insert
        result.completion.orchard.root result.completion.orchard.root ∧
      result.after.orchard.nullifiers = result.prepared.candidateOrchardNullifiers ∧
      result.after.orchard.valueBalance = result.prepared.before.orchard.valueBalance + result.prepared.orchardDelta) ∧
    (result.after.ironwood.active = true ∧ result.after.ironwood.current = result.completion.ironwood ∧
      result.after.ironwood.anchors = result.prepared.before.ironwood.anchors.insert
        result.completion.ironwood.root result.completion.ironwood.root ∧
      result.after.ironwood.nullifiers = result.prepared.candidateIronwoodNullifiers ∧
      result.after.ironwood.valueBalance = result.prepared.before.ironwood.valueBalance + result.prepared.ironwoodDelta) := by
  have era : result.prepared.era = .nu6_3 ∨ result.prepared.era = .nu7 := by
    have selected := site.revision
    rw [modern] at selected
    change site.source.pool.revision result.prepared.era = some .postNu63 at selected
    cases pool : site.source.pool <;> cases era : result.prepared.era <;>
      simp_all [Pool.revision, Era.orchardCircuit, Era.hasIronwood]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, orchard, _, _, _, _, _, ironwood, _, _, _⟩ := rules
  rcases era with era | era <;>
    simpa [SourceOrchardEffects, SourceIronwoodEffects, era, Era.hasOrchard, Era.hasIronwood]
      using And.intro orchard.2.2 ironwood.2.2

/-- The actual ordered projection, with just this bundle's value replaced by
the net of the one returned Action inventory. -/
structure LocalOpened (before : State) (raw : ByteArray) (receivedAt : Nat)
    (site : LocalSite result) (algorithms : Algorithms) (f : Family (input site.source site.plan))
    (p : Primitives) (ws : List AuxiliaryInputs) (tx : Transaction) (bundle : Bundle) : Prop where
  source : LocalSource before raw receivedAt result
  original : site.source.Original result.prepared result.commitments.projection raw
  inputs : SourcePlan group Blake2b256.hash site.source site.plan
  modern : site.source.revision = .postNu63
  fold : SourcePreparedFold before result.commitments.projection.block result.prepared
  rules : SourceCompletionRules result.prepared result.completion result.after
  signatures : site.Signatures algorithms
  atTx : result.commitments.projection.block.transactions[site.source.job.txIndex]? = some tx
  present : site.source.pool.projected tx = some bundle
  extracted : Extracted (input site.source site.plan) f p ws
  bases : p.ProtocolBases group
  balance : site.source.tail.balance = totalNet ws
  net : PoolNet group p site.source.pool tx (totalNet ws)
  contribution : (site.source.pool.flow (PoolEffects.sourceContributions tx site.source.job.previousOutputs)).delta =
    -totalNet ws
  installed :
    let txs := result.commitments.projection.block.transactions
    let index := site.source.job.txIndex
    let balance := transactionBalance site.source.pool
    balanceAtPool site.source.pool result.after = balanceAtPool site.source.pool before -
      ((txs.take index).map balance).sum - totalNet ws - ((txs.drop (index + 1)).map balance).sum

/-- Uses the signature semantics of this site, whether verified locally or
interpreted from residual checks. Binding extraction and finite opening
non-equivocation apply to the very list returned by the matched producer. -/
theorem openLocalBundle (source : LocalSource before raw receivedAt result)
    (prepared : prepareBlock before result.commitments.projection.block receivedAt = .ok result.prepared)
    (fold : SourcePreparedFold before result.commitments.projection.block result.prepared)
    (rules : SourceCompletionRules result.prepared result.completion result.after)
    (signed : site.Signatures algorithms) {support : Supported (input site.source site.plan)}
    (linked : Matches support f)
    (compatible : Compatible p) (events : Exclusions f) (bases : FixedBaseAgreement p) :
    ∃ ws, Extracted (input site.source site.plan) f p ws ∧
      ∀ {T : Type} (transcript : T), ResidualConditions group algorithms site.source site.plan transcript ws →
        ∃ tx bundle, LocalOpened before raw receivedAt site algorithms f p ws tx bundle := by
  have modern : site.source.revision = .postNu63 := support.revision
  obtain ⟨ws, extracted⟩ := linked.extract (site.formalPostNu63 modern) compatible events
  refine ⟨ws, extracted, ?_⟩
  intro T transcript residual
  have original : site.source.Original result.prepared result.commitments.projection raw :=
    site.original source prepared fold
  have inputs := site.inputs source
  obtain ⟨tx, bundle, atTx, present, serialized, _, _⟩ := original.projected
  have selected : result.commitments.projection.block.transactions[site.source.job.txIndex]? = some tx := by
    rw [original.block]; exact atTx
  have balance := inventoryBalance original inputs.toSourcePlanFields signed.binding laws
    extracted.ordered residual
  have ordered : OrderedActions (ActionRelation group p site.source.revision)
      (site.plan.actions.map ActionUse.inputs) ws := modern.symm ▸ extracted.ordered
  have net := PoolNet.present present rfl serialized ordered balance
  have effects := modernEffects site modern rules
  have bound : result.prepared.before = before := source.binding.1
  exact ⟨tx, bundle, source, original, inputs, modern, fold, rules, signed, selected, present,
    extracted, (protocolBases_iff p).mpr bases, balance, net,
    net.publicDelta PoolEffects.sourceContributions_sound,
    installedNet fold (bound ▸ effects.1.2.2.2.2) (bound ▸ effects.2.2.2.2.2) selected net.publicBalance⟩

/-- Select the original proof at its scheduled slot in the actual local-only
finisher result. The extracted net and lifecycle still concern that result's
own state, including when a retained branch was revalidated. -/
theorem openFinishedBundle {keys} {out : Finished LocalDecision.check}
    (finished : Finished.Source .localOnly keys Sha256.hash Blake2b256.hash before
      ⟨raw, 0, raw.size⟩ receivedAt out)
    (parent : StateInvariant before) {slot : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope false)[slot]? = some job) :
    ∃ site : LocalSite out.result, (out.action.bind fun sites => sites.val[slot]?) = some site ∧
      site.source.job = job ∧
      site.source.Original out.result.prepared out.result.commitments.projection raw ∧
      (input site.source site.plan).Accepted postNu63 ∧
      ∀ {support : Supported (input site.source site.plan)} {f : Family (input site.source site.plan)},
        site.Signatures algorithms → Matches support f → Compatible p → Exclusions f → FixedBaseAgreement p →
        ∃ ws, Extracted (input site.source site.plan) f p ws ∧
          ∀ {T : Type} (transcript : T), ResidualConditions group algorithms site.source site.plan transcript ws →
            ∃ tx bundle, LocalOpened before raw receivedAt site algorithms f p ws tx bundle := by
  obtain ⟨inventory, returned, ran⟩ := finished.actionPresent (by decide)
  have proofOnly := (LocalAuthorization.runFor_policy (full := false) ran).1
  have indexed : (LocalAuthorization.jobs out.result.checked.scope inventory.fullCoverage)[slot]? = some job := by
    simpa only [proofOnly] using atJob
  obtain ⟨site, atSite, owner⟩ := inventory.atJob indexed
  have modern := inventory.modern proofOnly (List.mem_of_getElem? atSite)
  have fold := finished.fold parent
  refine ⟨site, ?_, owner, site.original finished.preparation finished.prepareBlock fold, site.formalPostNu63 modern,
    fun signed linked compatible events bases =>
    openLocalBundle finished.preparation finished.prepareBlock fold finished.transition
      signed linked compatible events bases⟩
  simpa only [returned, Option.bind_some] using atSite

/-- Select the exact site of the actual receipt-free completion. Local
SpendAuth and Binding are already available, not hypotheses of the opening.
The proof producer, binding extraction and opening assumptions remain. -/
theorem openFinishedAuthorizedBundle {keys} {out : Finished LocalDecision.check}
    (finished : out.Source .fullLocal keys Sha256.hash Blake2b256.hash before
      ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) {slot : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[slot]? = some job) :
    let algorithms := RedPallas.algorithms LocalDecision.aggregate
    ∃ site : LocalSite out.result, (out.action.bind fun sites => sites.val[slot]?) = some site ∧
      site.source.job = job ∧
      site.source.Original out.result.prepared out.result.commitments.projection raw ∧
      Selected.Accepted (input site.source site.plan) ∧ Verification algorithms site.source site.plan ∧
      ∀ {support : Supported (input site.source site.plan)} {f : Family (input site.source site.plan)},
        Matches support f → Compatible p → Exclusions f → FixedBaseAgreement p →
        ∃ ws, Extracted (input site.source site.plan) f p ws ∧
          ∀ {T : Type} (transcript : T), ResidualConditions group algorithms site.source site.plan transcript ws →
            ∃ tx bundle, LocalOpened before raw receivedAt site algorithms f p ws tx bundle := by
  obtain ⟨inventory, returned, ran⟩ := finished.action
  obtain ⟨coverage, all⟩ := LocalAuthorization.runFor_policy (full := true) ran
  have indexed : (LocalAuthorization.jobs out.result.checked.scope inventory.fullCoverage)[slot]? = some job := by
    simpa only [coverage] using atJob
  obtain ⟨site, atSite, owner⟩ := inventory.atJob indexed
  have full := all rfl site (List.mem_of_getElem? atSite)
  have fold := finished.fold parent
  refine ⟨site, ?_, owner, site.original finished.preparation finished.prepareBlock fold, site.formal,
    site.localVerification full, fun linked compatible events bases =>
      openLocalBundle finished.preparation finished.prepareBlock fold finished.transition
        (site.localSignatures full) linked compatible events bases⟩
  simpa only [returned, Option.bind_some] using atSite

/-- Read the same extracted row at the original Action ordinal, including
its wire fields, the original SpendAuth bytes and the common signing digest. -/
structure LocalActionAt (site : LocalSite result) (p : Primitives) (algorithms : Algorithms)
    (raw : ByteArray) (ws : List AuxiliaryInputs) (index : Nat) (bundle : Bundle) (action : Action)
    (use : ActionUse) (w : AuxiliaryInputs) : Prop where
  atUse : site.plan.actions[index]? = some use
  atWitness : ws[index]? = some w
  relation : ActionRelation group p .postNu63 use.inputs w
  actionAt : site.source.component.actions[index]? = some use.action
  signatureAt : site.source.tail.actionSigs[index]? = some use.signature
  fields : SourceAction site.plan.anchor site.source.tail.flags
    (site.source.pool.crossAddress .postNu63 site.source.tail.flags) use.action use.signature use
  physical : use.signature.ValidFor raw
  nullifier : decodeBase action.nullifier = some use.inputs.nullifier
  commitment : decodeBase action.commitment = some use.inputs.cmx
  anchor : decodeBase bundle.anchor = some use.inputs.anchor
  message : site.source.transaction.CommonMessage Blake2b256.hash site.source.job.previousOutputs site.plan.message
  spend : algorithms.spendSignature use.inputs.rk site.plan.message (use.signature.extract raw)
  binding : algorithms.bindingSignature site.plan.bindingKey site.plan.message (site.source.tail.bindingSig.extract raw)

variable {tx : Transaction} {bundle : Bundle} {index : Nat} {action : Action}

/-- The ordinary lifecycle accounting consumer can use the locally installed
net without an `AcceptedUse` certificate or a native aggregate verifier. -/
theorem LocalOpened.lifecycleBalance (opened : LocalOpened before raw receivedAt site algorithms f p ws tx bundle)
    {issued : Nat} :
    Lifecycle.Installed ⟨issued, ⟨raw, receivedAt⟩, before, result⟩
      site.source.pool site.source.job.txIndex (totalNet ws) := by
  have installed := opened.installed
  have same : Lifecycle.publicNet = transactionBalance := rfl
  cases pool : site.source.pool <;> simpa [Lifecycle.Installed, same, poolState,
    balanceAtPool, Branch.Edge.after, pool] using installed

private theorem planActionAt {sha hash projection prepared} (site : LocalAuthorization.Site LocalDecision.check scope)
    (projected : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (original : site.source.Original prepared projection raw)
    (inputs : SourcePlan group Blake2b256.hash site.source site.plan)
    (atTx : projection.block.transactions[site.source.job.txIndex]? = some tx)
    (present : site.source.pool.projected tx = some bundle)
    (atAction : bundle.actions[index]? = some action) :
    ∃ use, site.plan.actions[index]? = some use ∧
      site.source.component.actions[index]? = some use.action ∧
      site.source.tail.actionSigs[index]? = some use.signature ∧
      SourceAction site.plan.anchor site.source.tail.flags
        (site.source.pool.crossAddress site.source.revision site.source.tail.flags) use.action use.signature use ∧
      decodeBase action.nullifier = some use.inputs.nullifier ∧
      decodeBase action.commitment = some use.inputs.cmx ∧
      decodeBase bundle.anchor = some use.inputs.anchor := by
  obtain ⟨planned, tx', sameView, selected, projection⟩ :=
    projected.transaction_at_role original.original
  have sameTx := Option.some.inj (selected.symm.trans atTx)
  subst tx'
  obtain ⟨component, tail, row, atComponent, atTail, atRow, nf, cmx, anchor⟩ :=
    sourceActionAt projection site.source.pool present atAction
  have sameComponent := Option.some.inj (atComponent.symm.trans
    ((component_of_view planned site.source.transaction site.source.pool sameView).trans original.selected.region))
  subst component
  have sameTail := Option.some.inj (atTail.symm.trans original.selected.tail)
  subst tail
  have bound : index < site.plan.actions.length := inputs.actionCount.symm ▸ (List.getElem?_eq_some_iff.mp atRow).1
  have atUse := List.getElem?_eq_getElem bound
  obtain ⟨physicalRow, span, atPhysical, atSpan, fields, _⟩ := inputs.actionAt atUse
  have sameRow := Option.some.inj (atPhysical.symm.trans atRow)
  subst physicalRow
  refine ⟨_, atUse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [fields.actionAt]
  · rwa [fields.signatureAt]
  · simpa only [fields.actionAt, fields.signatureAt] using fields
  · rw [nf]; exact fields.nullifier
  · rw [cmx]; exact fields.cmx
  · rw [anchor, fields.anchor]; exact inputs.anchor

theorem LocalOpened.actionAt (opened : LocalOpened before raw receivedAt site algorithms f p ws tx bundle)
    (atAction : bundle.actions[index]? = some action) :
    ∃ use w, LocalActionAt site p algorithms raw ws index bundle action use w := by
  obtain ⟨use, atUse, atAction, atSignature, fields, nf, cmx, anchor⟩ :=
    planActionAt site opened.source.commitments.projection opened.original opened.inputs opened.atTx opened.present atAction
  obtain ⟨w, atWitness, relation⟩ := SelectedUse.witnessAt opened.extracted.ordered atUse
  have spend := opened.signatures.spends _ (List.mem_of_getElem? atUse)
  refine ⟨use, w, atUse, atWitness, relation, atAction, atSignature, ?_,
    (signatureSpan opened.original atSignature).1, nf, cmx, anchor, opened.inputs.message, ?_, ?_⟩
  · simpa only [opened.modern] using fields
  · simpa only [opened.original.bytes] using spend
  · simpa only [Occurrence.bindingSignature, opened.original.bytes] using opened.signatures.binding

/-- Public lifecycle on the owning parent, including the exact earlier-candidate
cut and the installed commitment position. The parent inventory is explicit;
no provider is asked for an aggregate proof or another accepted occurrence. -/
theorem LocalOpened.lifecycle (opened : LocalOpened before raw receivedAt site algorithms f p ws tx bundle)
    {blocks : List CheckedHistory.AcceptedOccurrence} (prior : Inventory site.source.pool blocks before)
    (atAction : bundle.actions[index]? = some action) :
    let pool := site.source.pool
    let block := result.commitments.projection.block
    let height := before.height + 1
    let position := (blockEventsFrom pool height 0 (block.transactions.take site.source.job.txIndex)).length + index
    let stream := blockEvents pool height block
    let next : CheckedHistory.AcceptedOccurrence := ⟨raw, block, height, CheckedHistory.PoolRoots.ofState result.after⟩
    (poolState pool before).anchors[bundle.anchor]? = some bundle.anchor ∧
    (poolState pool before).nullifiers[action.nullifier]? = none ∧
    (∃ cut : HashSet, Exact cut (((events pool blocks) ++ stream.take position).map (·.action.nullifier)) ∧
      cut[action.nullifier]? = none ∧ (poolState pool result.after).nullifiers[action.nullifier]? = some action.nullifier) ∧
    (commitments pool (blocks ++ [next]))[(events pool blocks).length + position]? = some action.commitment ∧
    (poolState pool result.after).anchors[(poolState pool result.after).current.root]? =
      some (poolState pool result.after).current.root ∧
    Exact (poolState pool result.after).nullifiers ((events pool (blocks ++ [next])).map (·.action.nullifier)) ∧
    ((events pool (blocks ++ [next])).map (·.action.nullifier)).Nodup := by
  intro pool block height position stream next
  have bound : result.prepared.before = before := opened.source.binding.1
  have projected : result.prepared.block = block := opened.source.binding.2.1
  have preparedFold : SourcePreparedFold result.prepared.before result.prepared.block result.prepared :=
    bound.symm ▸ projected.symm ▸ opened.fold
  have member : tx ∈ result.prepared.block.transactions := projected.symm ▸ List.mem_of_getElem? opened.atTx
  have effects := modernEffects site opened.modern opened.rules
  have known : (poolState pool before).anchors.contains bundle.anchor = true := by
    have present : pool.projected tx = some bundle := opened.present
    cases poolEq : pool with
    | orchard =>
      have selected : tx.orchard = some bundle := by simpa only [poolEq, Pool.projected] using present
      simpa [poolState, bound, SourceOrchardBundleAnchor, SourceKnownOrchardBundleAnchor, selected] using
        PoolStateEffects.SourcePreparedFold.orchardParentAnchors preparedFold tx member
    | ironwood =>
      have selected : tx.ironwood = some bundle := by simpa only [poolEq, Pool.projected] using present
      simpa [poolState, bound, SourceIronwoodBundleAnchor, SourceKnownIronwoodBundleAnchor, selected] using
        PoolStateEffects.SourcePreparedFold.ironwoodParentAnchors preparedFold tx member
  have anchor : (poolState pool before).anchors[bundle.anchor]? = some bundle.anchor := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
    cases hit : (poolState pool before).anchors[bundle.anchor]? with
    | none => simp [hit] at known
    | some value => exact congrArg some ((prior.anchors bundle.anchor value).mp hit).1
  have fresh : SourceFreshEntries (poolState pool before).nullifiers (stream.map (·.action.nullifier))
      (poolState pool result.after).nullifiers := by
    rw [show stream = blockEvents pool height block from rfl, blockEvents_nullifiers]
    cases poolEq : pool with
    | orchard =>
      simpa [poolState, Pool.projected, bound, projected, effects.1.2.2.2.1] using
        PoolStateEffects.SourcePreparedFold.orchardFresh preparedFold
    | ironwood =>
      simpa [poolState, Pool.projected, bound, projected, effects.2.2.2.2.1] using
        PoolStateEffects.SourcePreparedFold.ironwoodFresh preparedFold
  let event : Event := ⟨pool, height, site.source.job.txIndex, index, action⟩
  have atEvent : stream[position]? = some event := blockEvents_at pool height block opened.atTx opened.present atAction
  obtain ⟨within, hit⟩ := List.getElem?_eq_some_iff.mp atEvent
  have split : stream.take position ++ event :: stream.drop (position + 1) = stream := by
    rw [← hit, ← List.drop_eq_getElem_cons within, List.take_append_drop]
  obtain ⟨installed, unique⟩ := fresh_exact_nodup fresh prior.nullifiers prior.unique
  rw [← split, List.map_append, List.map_cons] at fresh
  obtain ⟨cut, leading, absent, _⟩ := fresh_cut fresh
  have exactCut := (fresh_exact_nodup leading prior.nullifiers prior.unique).1
  have parentFresh : (poolState pool before).nullifiers[action.nullifier]? = none :=
    (prior.nullifiers.absent_iff _).mpr (fun member =>
      (exactCut.absent_iff _).mp absent (List.mem_append_left _ member))
  refine ⟨anchor, parentFresh, ⟨cut, ?_, absent, ?_⟩,
    commitment_at_next (blocks := blocks) (next := next) pool opened.atTx opened.present atAction, ?_, ?_⟩
  · simpa only [List.map_append] using exactCut
  · exact (installed.contains_iff _).mpr
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? atEvent)))
  · cases h : pool with
    | orchard => simp [poolState, effects.1.2.1, effects.1.2.2.1]
    | ironwood => simp [poolState, effects.2.2.1, effects.2.2.2.1]
  · simpa only [events, List.flatMap_append, List.flatMap_singleton, List.map_append, next, stream]
      using And.intro installed unique

/-- Resolve the old leaf against a native-certified parent. For selected
local ancestry, `LocalOpened.retainedOriginOrFailure` consumes the actual
installed local history instead. -/
theorem LocalOpened.originOrFailure {h : Branch.Interpreters} {parent : Branch.Path} {k : Nat}
    (opened : LocalOpened parent.state raw receivedAt site algorithms f p ws tx bundle)
    (atAction : bundle.actions[index]? = some action)
    (history : Branch.Certified h parent) (cut : Lifecycle.ParentCut h parent site.source.pool bundle.anchor k)
    (compatible : Lifecycle.CompressionAgreement h.sinsemilla p) :
    ∃ use w, LocalActionAt site p algorithms raw ws index bundle action use w ∧
      (w.oldValue ≠ 0 →
        (∃ creator, Lifecycle.Earlier h parent site.source.pool k w creator) ∨
        Lifecycle.OriginFailure h p parent site.source.pool k w) := by
  obtain ⟨use, w, atRow⟩ := opened.actionAt atAction
  exact ⟨use, w, atRow, Lifecycle.origin_or_failure history cut atRow.anchor compatible atRow.relation⟩

/-- Carry one actual selected edge into the next retained certificate, and
resolve its extracted old leaf at the exact eligible cut without asking for
native verification of either the spender or a local creator. -/
theorem LocalOpened.retainedOriginAtCut {h : Branch.Interpreters} {parent : Branch.Path} {mode keys issued k}
    (opened : LocalOpened parent.state raw receivedAt site algorithms f p ws tx bundle)
    (atAction : bundle.actions[index]? = some action)
    (history : Branch.RetainedProofs h LocalDecision.check mode keys parent)
    (seen : Branch.LocalProofObserved h LocalDecision.check mode keys
      ⟨issued, ⟨raw, receivedAt⟩, parent.state, result⟩)
    (cut : Lifecycle.RetainedCut h LocalDecision.check mode keys parent site.source.pool bundle.anchor k)
    (compatible : Lifecycle.CompressionAgreement h.sinsemilla p) :
    Branch.RetainedProofs h LocalDecision.check mode keys
      ⟨result.after, ⟨issued, ⟨raw, receivedAt⟩, parent.state, result⟩ :: parent.records⟩ ∧
    ∃ use w, LocalActionAt site p algorithms raw ws index bundle action use w ∧
      (w.oldValue ≠ 0 →
        (∃ creator, Lifecycle.RetainedEarlier h LocalDecision.check mode keys parent site.source.pool k w creator) ∨
        Lifecycle.OriginFailure h p parent site.source.pool k w) := by
  obtain ⟨use, w, atRow⟩ := opened.actionAt atAction
  exact ⟨.step history seen, use, w, atRow,
    Lifecycle.retained_origin_or_failure history cut atRow.anchor compatible atRow.relation⟩

/-- Read the old-leaf lifecycle directly from the actual retained parent.
The parent anchor lookup comes from the spender's installed fold. Creator
provenance retains the creating edge's own selected finisher, including
when that edge was locally installed just before this spender. -/
theorem LocalOpened.retainedOriginOrFailure {h : Branch.Interpreters} {parent : Branch.Path} {mode keys issued}
    (opened : LocalOpened parent.state raw receivedAt site algorithms f p ws tx bundle)
    (atAction : bundle.actions[index]? = some action)
    (history : Branch.RetainedProofs h LocalDecision.check mode keys parent)
    (seen : Branch.LocalProofObserved h LocalDecision.check mode keys
      ⟨issued, ⟨raw, receivedAt⟩, parent.state, result⟩)
    (initial : NoteTreeValidation.InitialRootAgreement h.sinsemilla)
    (compatible : Lifecycle.CompressionAgreement h.sinsemilla p) :
    Branch.RetainedProofs h LocalDecision.check mode keys
      ⟨result.after, ⟨issued, ⟨raw, receivedAt⟩, parent.state, result⟩ :: parent.records⟩ ∧
    ∃ k, Lifecycle.RetainedCut h LocalDecision.check mode keys parent site.source.pool bundle.anchor k ∧
      ∃ use w, LocalActionAt site p algorithms raw ws index bundle action use w ∧
        (w.oldValue ≠ 0 →
          (∃ creator, Lifecycle.RetainedEarlier h LocalDecision.check mode keys parent site.source.pool k w creator) ∨
          Lifecycle.OriginFailure h p parent site.source.pool k w) := by
  have inv := (history.modernTrees initial site.source.pool).2
  obtain ⟨k, cut⟩ := Lifecycle.retained_parent_cut history initial (opened.lifecycle inv atAction).1
  obtain ⟨successor, origin⟩ := opened.retainedOriginAtCut atAction history seen cut compatible
  exact ⟨successor, k, cut, origin⟩

private theorem localCreatorSite {h : Branch.Interpreters} {mode keys} {creator : Lifecycle.Creator pool}
    {prior : Branch.Path} (history : Branch.RetainedProofs h LocalDecision.check mode keys prior)
    (parent : prior.state = creator.edge.before)
    (seen : Branch.LocalProofObserved h LocalDecision.check mode keys creator.edge) (selected : mode ≠ .native)
    {revision : Zcash.Pools.Orchard.Historical.CircuitRevision}
    (policy : pool.revision creator.edge.result.prepared.era = some revision)
    (applies : mode = .fullLocal ∨ revision = .postNu63) :
    ∃ out : Finished LocalDecision.check, out.result = creator.edge.result ∧
      out.Completed mode keys h.sha h.blake h.sinsemilla h.pedersen creator.edge.before
        ⟨creator.edge.source.raw, 0, creator.edge.source.raw.size⟩ creator.edge.source.receivedAt ∧
      ∃ inventory, out.action = some inventory ∧ ∃ proofSite ∈ inventory.val,
        proofSite.source.pool = pool ∧ proofSite.source.job.txIndex = creator.site.txIndex ∧
        proofSite.source.revision = revision ∧
        proofSite.source.Original out.result.prepared out.result.commitments.projection creator.edge.source.raw ∧
        SourcePlan group Blake2b256.hash proofSite.source proofSite.plan := by
  obtain ⟨out, eq, done⟩ := seen
  refine ⟨out, eq, done, ?_⟩
  have valid : StateInvariant creator.edge.before := parent ▸ history.invariant
  have atTx := creator.site.atTx
  rw [← eq] at atTx policy
  have source := done.source
  have fold := source.fold valid
  obtain ⟨inventory, found, ran⟩ := source.actionPresent selected
  have covered : inventory.fullCoverage = true ∨ revision = .postNu63 := applies.imp_left fun full => by
    rw [(LocalAuthorization.runFor_policy ran).1, full]
    rfl
  have context : ∃ previous, out.result.prepared.scriptContexts[creator.site.txIndex]? = some previous := by
    by_cases ordinary : 0 < creator.site.txIndex
    · obtain ⟨_, _, _, previous, _, _, selected, _⟩ := V5SignatureDigest.preparedContextAt_of_fold fold ordinary atTx
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hit⟩ := selected
      exact ⟨previous, hit⟩
    · have coinbase : creator.site.txIndex = 0 := by omega
      exact ⟨[], coinbase.symm ▸ V5SignatureDigest.sourcePreparedFold_coinbase_context fold⟩
  obtain ⟨previous, hit⟩ := context
  obtain ⟨own, member, pool, tx, _, rev⟩ :=
    inventory.atBundle source.preparation.binding atTx creator.site.selected policy covered hit
  exact ⟨inventory, found, own, member, pool, tx, rev, own.original source.preparation source.prepareBlock fold,
    own.inputs source.preparation⟩

/-- A proof-only creator carries the original covered site at its own deployment. -/
theorem localCreatorProof {h : Branch.Interpreters} {keys} {creator : Lifecycle.Creator pool}
    {prior : Branch.Path} (history : Branch.RetainedProofs h LocalDecision.check .localOnly keys prior)
    (parent : prior.state = creator.edge.before)
    (seen : Branch.LocalProofObserved h LocalDecision.check .localOnly keys creator.edge)
    (revision : pool.revision creator.edge.result.prepared.era = some .postNu63) :
    ∃ out : Finished LocalDecision.check, out.result = creator.edge.result ∧
      out.Completed .localOnly keys h.sha h.blake h.sinsemilla h.pedersen creator.edge.before
        ⟨creator.edge.source.raw, 0, creator.edge.source.raw.size⟩ creator.edge.source.receivedAt ∧
      ∃ inventory, out.action = some inventory ∧ ∃ proofSite ∈ inventory.val,
        proofSite.source.pool = pool ∧ proofSite.source.job.txIndex = creator.site.txIndex ∧
        proofSite.source.Original out.result.prepared out.result.commitments.projection creator.edge.source.raw ∧
        (input proofSite.source proofSite.plan).Accepted postNu63 := by
  obtain ⟨out, same, done, inventory, found, site, member, pool, tx, modern, original, _⟩ :=
    localCreatorSite history parent seen (by decide) revision (.inr rfl)
  exact ⟨out, same, done, inventory, found, site, member, pool, tx, original, site.formalPostNu63 modern⟩

/-- A full-local creator retains its own source-bound proof and signatures.
An inherited native creator still uses its original native provenance. -/
theorem localCreatorAuthorization {h : Branch.Interpreters} {keys} {creator : Lifecycle.Creator pool}
    {prior : Branch.Path} (history : Branch.RetainedProofs h LocalDecision.check .fullLocal keys prior)
    (parent : prior.state = creator.edge.before)
    (seen : Branch.LocalProofObserved h LocalDecision.check .fullLocal keys creator.edge)
    {revision : Zcash.Pools.Orchard.Historical.CircuitRevision}
    (policy : pool.revision creator.edge.result.prepared.era = some revision) :
    ∃ out : Finished LocalDecision.check, out.result = creator.edge.result ∧
      out.Completed .fullLocal keys h.sha h.blake h.sinsemilla h.pedersen creator.edge.before
        ⟨creator.edge.source.raw, 0, creator.edge.source.raw.size⟩ creator.edge.source.receivedAt ∧
      ∃ inventory, out.action = some inventory ∧ ∃ site ∈ inventory.val,
        site.source.pool = pool ∧ site.source.job.txIndex = creator.site.txIndex ∧
        site.source.revision = revision ∧
        site.source.Original out.result.prepared out.result.commitments.projection creator.edge.source.raw ∧
        SourcePlan group Blake2b256.hash site.source site.plan ∧
        Selected.Accepted (input site.source site.plan) ∧
        Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan := by
  obtain ⟨out, same, done, inventory, found, site, member, pool, tx, rev, original, inputs⟩ :=
    localCreatorSite history parent seen (by decide) policy (.inl rfl)
  obtain ⟨checked, eq, full⟩ := done.source.fullAction
  have sameInventory := Option.some.inj (eq.symm.trans found)
  subst checked
  exact ⟨out, same, done, inventory, found, site, member, pool, tx, rev, original, inputs,
    site.formal, site.localVerification (full site member)⟩

/-- Link the originating output's own installed authorization to a later
spend, without changing either revision. The earlier finite extraction
remains explicit; in particular this cannot open the original revision.
A creator inherited at the cut need not be supplied to this theorem. -/
theorem retainedAuthorizedCreatorOpening {h keys parent pool k} {T : Type} {transcript : T}
    {creator : Lifecycle.Creator pool} {w : AuxiliaryInputs} {revision inputs}
    {site : LocalSite creator.edge.result}
    (earlier : Lifecycle.RetainedEarlier h LocalDecision.check .fullLocal keys parent pool k w creator)
    (original : site.source.Original creator.edge.result.prepared creator.edge.result.commitments.projection
      creator.edge.source.raw)
    (projected : MixedBlockProjection.Source h.sha h.blake
      ⟨creator.edge.source.raw, 0, creator.edge.source.raw.size⟩ creator.edge.result.commitments.projection)
    (plan : SourcePlan group Blake2b256.hash site.source site.plan)
    (verified : Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan)
    (extraction : FiniteExtraction group p (RedPallas.algorithms LocalDecision.aggregate)
      site.source site.plan transcript)
    (owner : site.source.pool = pool) (ordinal : site.source.job.txIndex = creator.site.txIndex)
    (spender : ActionRelation group p revision inputs w) :
    ∃ (ws : List AuxiliaryInputs) (use : ActionUse) (aux : AuxiliaryInputs),
      site.source.tail.balance = totalNet ws ∧
      site.plan.actions[creator.site.index]? = some use ∧ ws[creator.site.index]? = some aux ∧
      ActionRelation group p site.source.revision use.inputs aux ∧
      ((Lifecycle.created use.inputs aux = Lifecycle.old w ∧ w.oldCommitment p = some w.cmOld ∧
        decodeBase creator.site.action.nullifier = some w.rhoOld) ∨ Lifecycle.OpeningFailure p use.inputs aux w) := by
  obtain ⟨ws, ordered, balance⟩ := verified.hiddenBalance original plan laws extraction
  have atTx : creator.edge.result.commitments.projection.block.transactions[site.source.job.txIndex]? =
      some creator.site.tx := ordinal.symm ▸ creator.site.atTx
  have present : site.source.pool.projected creator.site.tx = some creator.site.bundle :=
    owner.symm ▸ creator.site.selected
  obtain ⟨use, atUse, _, _, _, nf, cmx, _⟩ :=
    planActionAt site projected original plan atTx present creator.site.atAction
  obtain ⟨aux, atWitness, relation⟩ := ordered_action_at ordered atUse
  rw [earlier.location.commitment, decodeBase_encodeBase, Option.some.injEq] at cmx
  refine ⟨ws, use, aux, balance, atUse, atWitness, relation, ?_⟩
  rcases Lifecycle.opening_or_failure relation spender cmx.symm with ⟨same, defined, rho⟩ | failure
  · exact .inl ⟨same, defined, by rw [rho]; exact nf⟩
  · exact .inr failure

/-- If the retained creator is locally opened, compare that same original
Action's extracted opening with the spender's old note. A shared commitment
encoding alone is not an opening equality. -/
theorem LocalOpened.retainedCreatorOpening {h check mode keys parent pool k}
    {creator : Lifecycle.Creator pool} {creatorSite : LocalSite creator.edge.result}
    {creatorFamily : Family (input creatorSite.source creatorSite.plan)}
    {w : AuxiliaryInputs} {revision inputs}
    (opened : LocalOpened creator.edge.before creator.edge.source.raw creator.edge.source.receivedAt
      creatorSite algorithms creatorFamily p ws tx bundle)
    (earlier : Lifecycle.RetainedEarlier h check mode keys parent pool k w creator)
    (owner : creatorSite.source.pool = pool) (ordinal : creatorSite.source.job.txIndex = creator.site.txIndex)
    (spender : ActionRelation group p revision inputs w) :
    ∃ use aux, LocalActionAt creatorSite p algorithms creator.edge.source.raw ws creator.site.index
      bundle creator.site.action use aux ∧
      ((Lifecycle.created use.inputs aux = Lifecycle.old w ∧ w.oldCommitment p = some w.cmOld ∧
        decodeBase creator.site.action.nullifier = some w.rhoOld) ∨ Lifecycle.OpeningFailure p use.inputs aux w) := by
  have atTx := opened.atTx
  rw [ordinal] at atTx
  have sameTx := Option.some.inj (atTx.symm.trans creator.site.atTx)
  subst tx
  have selected := opened.present
  rw [owner] at selected
  have sameBundle := Option.some.inj (selected.symm.trans creator.site.selected)
  subst bundle
  obtain ⟨use, aux, row⟩ := opened.actionAt creator.site.atAction
  have commitment := row.commitment
  rw [earlier.location.commitment, decodeBase_encodeBase, Option.some.injEq] at commitment
  refine ⟨use, aux, row, ?_⟩
  rcases Lifecycle.opening_or_failure row.relation spender commitment.symm with ⟨same, defined, rho⟩ | failure
  · exact .inl ⟨same, defined, by rw [rho]; exact row.nullifier⟩
  · exact .inr failure

/-- A matched creator of a nonzero spend had nonzero value in its own
extracted row. Both rows also carry the original commitment and nullifier. -/
theorem LocalOpened.retainedPositiveCreatorOpening {h check mode keys parent pool k}
    {creator : Lifecycle.Creator pool} {creatorSite : LocalSite creator.edge.result}
    {creatorFamily : Family (input creatorSite.source creatorSite.plan)}
    {w : AuxiliaryInputs} {revision inputs}
    (opened : LocalOpened creator.edge.before creator.edge.source.raw creator.edge.source.receivedAt
      creatorSite algorithms creatorFamily p ws tx bundle)
    (earlier : Lifecycle.RetainedEarlier h check mode keys parent pool k w creator)
    (owner : creatorSite.source.pool = pool) (ordinal : creatorSite.source.job.txIndex = creator.site.txIndex)
    (spender : ActionRelation group p revision inputs w) (positive : w.oldValue ≠ 0) :
    ∃ use aux, LocalActionAt creatorSite p algorithms creator.edge.source.raw ws creator.site.index
      bundle creator.site.action use aux ∧
      ((aux.newValue ≠ 0 ∧ Lifecycle.created use.inputs aux = Lifecycle.old w ∧
        w.oldCommitment p = some w.cmOld ∧ decodeBase creator.site.action.nullifier = some w.rhoOld) ∨
        Lifecycle.OpeningFailure p use.inputs aux w) := by
  obtain ⟨use, aux, row, matched⟩ := opened.retainedCreatorOpening earlier owner ordinal spender
  refine ⟨use, aux, row, matched.imp ?_ id⟩
  rintro ⟨same, defined, nullifier⟩
  have value : aux.newValue = w.oldValue := congrArg Lifecycle.Opening.value same
  exact ⟨fun zero => positive (value.symm.trans zero), same, defined, nullifier⟩

end Zcash.Chain.Historical.Ironwood
