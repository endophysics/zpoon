module

public import Zcash.Validation.Historical.Ironwood.LocalAuthorization
public import Zcash.Validation.Historical.Ironwood.Selected
public import Zcash.Validation.Historical.RedPallas.Bundle
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import Zcash.Validation.Historical.RedPallas.ConfiguredCoverage

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood.LocalAuthorization

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Bundle SourceBundle SourceCanonicalProofLength SourceProofLength)
open Zcash.Upgrades.Historical ActionAuthorization

theorem Site.signatureVerified {check scope} (site : Site check scope) (full : site.Full) :
    RedPallas.verifyInputs (Pallas.readback site.source site.plan) = .ok () := by
  rw [← RedPallas.verifyPlan_eq]
  exact site.planVerified full

private theorem jobs_owner {state : State} {block : Block} {job : Job} {pool : Pool}
    (kind : job.kind = pool.jobKind) (txs : List Transaction) (contexts : List (List Output))
    (start : Nat) (member : job ∈ sourceVerifyJobs state block contexts start txs) :
    ∃ i tx bundle, txs[i]? = some tx ∧ pool.projected tx = some bundle ∧ job.txIndex = start + i ∧
      job = verifyJob state block pool (start + i) ((contexts[i]?).getD []) := by
  induction txs generalizing contexts start with
  | nil => simp [sourceVerifyJobs] at member
  | cons tx rest ih =>
    simp only [sourceVerifyJobs, List.mem_append] at member
    rcases member with (orchard | ironwood) | later
    · cases h : tx.orchard with
      | none => simp [h] at orchard
      | some bundle =>
        simp [h] at orchard
        subst job
        cases pool with
        | orchard =>
          exact ⟨0, tx, bundle, rfl, h, (Nat.add_zero _).symm, by cases contexts <;> simp [verifyJob]⟩
        | ironwood => simp [verifyJob, semanticBaseJob, Pool.jobKind] at kind
    · cases h : tx.ironwood with
      | none => simp [h] at ironwood
      | some bundle =>
        simp [h] at ironwood
        subst job
        cases pool with
        | orchard => simp [verifyJob, semanticBaseJob, Pool.jobKind] at kind
        | ironwood =>
          exact ⟨0, tx, bundle, rfl, h, (Nat.add_zero _).symm, by cases contexts <;> simp [verifyJob]⟩
    · obtain ⟨i, tx, bundle, atTx, present, ordinal, same⟩ := ih (contexts.drop 1) (start + 1) later
      refine ⟨i + 1, tx, bundle, atTx, present, by omega, ?_⟩
      have context : (contexts.drop 1)[i]? = contexts[i + 1]? := by
        cases contexts <;> rfl
      rw [same, context, show start + 1 + i = start + (i + 1) by omega]

private theorem scheduled_owner {prepared : Prepared} {job : Job} {pool : Pool}
    (canonical : CanonicalPlan prepared) (kind : job.kind = pool.jobKind) (member : job ∈ prepared.jobs) :
    ∃ tx bundle, prepared.block.transactions[job.txIndex]? = some tx ∧ pool.projected tx = some bundle ∧
      job = verifyJob prepared.before prepared.block pool job.txIndex ((prepared.scriptContexts[job.txIndex]?).getD []) := by
  have inVerify : job ∈ prepared.jobs.filter isActionVerify :=
    List.mem_filter.mpr ⟨member, by cases pool <;> simp [isActionVerify, kind, Pool.jobKind]⟩
  rw [canonical_verify_jobs canonical] at inVerify
  obtain ⟨i, tx, bundle, atTx, present, ordinal, jobEq⟩ := jobs_owner kind _ _ _ inVerify
  simp only [Nat.zero_add] at ordinal jobEq
  exact ⟨tx, bundle, ordinal.symm ▸ atTx, present, ordinal.symm ▸ jobEq⟩

private theorem TxView.supported_injective : Function.Injective TxView.supported := by
  intro a b same
  cases a <;> cases b <;> simp_all [TxView.supported]

theorem Site.originalWire {check sha blake before raw receivedAt scope} (site : Site check scope)
    (source : MixedBlockValidation.PreparedSource sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope) :
    site.source.transaction.Wire ∧ site.source.transaction.bytes = raw := by
  obtain ⟨plan, _, wire, _, _, assembled⟩ := source.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ scope.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := (congrArg MixedBlockProjection.Projection.view assembled).symm ▸ wire
  have atTx := site.atTx
  cases selected : site.source.transaction with
  | v5 view =>
    rw [selected] at atTx
    obtain ⟨wire, bytes, _, _⟩ := framed.v5_transaction_at atTx
    exact ⟨wire, bytes⟩
  | v6 view =>
    rw [selected] at atTx
    obtain ⟨wire, bytes, _, _⟩ := framed.v6_transaction_at atTx
    exact ⟨wire, bytes⟩

theorem Site.inputs {check sha blake before raw receivedAt scope} (site : Site check scope)
    (source : MixedBlockValidation.PreparedSource sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope) :
    SourcePlan Zcash.Primitives.Pallas.group Zcash.Primitives.Blake2b256.hash site.source site.plan := by
  obtain ⟨plan, built, same⟩ := site.constructed
  exact same ▸ buildPlan_sound (site.originalWire source).1 built

/-- At each original Action ordinal, use the original digest, key and bounded
signature span, not a row reconstructed from an external verdict. -/
theorem Site.localSpendAt {check sha blake before raw receivedAt scope}
    (site : Site check scope) (full : site.Full)
    (source : MixedBlockValidation.PreparedSource sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope)
    {i : Nat} {action : ActionView}
    (atAction : site.source.component.actions[i]? = some action) :
    ∃ (span : Span) (key : Point), site.source.tail.actionSigs[i]? = some span ∧
      Point.Decodes action.rk key ∧ key ≠ .identity ∧
      RedPallas.SignatureSpan raw site.source.tail.span span ∧
      Zcash.Primitives.RedPallas.Valid .spendAuth action.rk.toWireBytes site.plan.message.val
        (span.extract raw) := by
  obtain ⟨span, key, atSig, decoded, other, valid⟩ :=
    RedPallas.spendAt (site.inputs source) (site.signatureVerified full) atAction
  obtain ⟨wire, bytes⟩ := site.originalWire source
  have bounded := RedPallas.spendSpan wire site.region site.tail atSig
  rw [bytes] at bounded valid
  exact ⟨span, key, atSig, decoded, other, bounded, valid⟩

/-- The locally derived binding key includes every commitment and the
original signed balance, without imposing SpendAuth key admission on it. -/
theorem Site.localBinding {check sha blake before raw receivedAt scope}
    (site : Site check scope) (full : site.Full)
    (source : MixedBlockValidation.PreparedSource sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope) :
    RedPallas.SignatureSpan raw site.source.tail.span site.source.tail.bindingSig ∧
    site.plan.bindingKey = Zcash.Primitives.Pallas.bindingKey site.plan.commitments site.source.tail.balance ∧
    Zcash.Primitives.RedPallas.Valid .binding site.plan.bindingKey.representation.toWireBytes site.plan.message.val
      (site.source.tail.bindingSig.extract raw) := by
  obtain ⟨wire, bytes⟩ := site.originalWire source
  have bounded := RedPallas.bindingSpan wire site.region site.tail
  have valid := RedPallas.binding (site.signatureVerified full)
  rw [bytes] at bounded
  rw [Occurrence.bindingSignature, bytes] at valid
  exact ⟨bounded, RedPallas.bindingKeySigned (site.inputs source), valid⟩

/-- The selected job comes from the independently specified canonical plan.
Read the same format, pool and tail from the original projection; the exact
previous outputs come from the parent-bound ordered preparation fold. -/
theorem Site.original {check sha blake before raw receivedAt scope} (site : Site check scope)
    (source : MixedBlockValidation.PreparedSource sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope)
    (prepared : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (fold : SourcePreparedFold before scope.commitments.projection.block scope.prepared) :
    site.source.Original scope.prepared scope.commitments.projection raw := by
  let ordinal := site.source.job.txIndex
  obtain ⟨tx, bundle, atPrepared, present, owned⟩ := scheduled_owner source.binding.2.2.2 site.kind site.scheduled
  have atTx : scope.commitments.projection.block.transactions[ordinal]? = some tx := by
    simpa only [source.binding.2.1, ordinal] using atPrepared
  have atContext : ∃ previous, scope.prepared.scriptContexts[ordinal]? = some previous := by
    by_cases ordinary : 0 < ordinal
    · obtain ⟨_, _, _, previous, _, _, selected, _⟩ := V5SignatureDigest.preparedContextAt_of_fold fold ordinary atTx
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, context⟩ := selected
      exact ⟨previous, context⟩
    · have coinbase : ordinal = 0 := by omega
      exact ⟨[], coinbase.symm ▸ V5SignatureDigest.sourcePreparedFold_coinbase_context fold⟩
  obtain ⟨previous, context⟩ := atContext
  have shape := prepareBlock_success_transactions before scope.commitments.projection.block receivedAt
    scope.prepared prepared tx (List.mem_of_getElem? atPrepared)
  obtain ⟨proofs, format, branch, _, _, orchard, ironwood, _⟩ := shape
  obtain ⟨planned, projected, planView, hit, roles⟩ := source.commitments.projection.transaction_at_role site.atTx
  have sameTx := Option.some.inj (hit.symm.trans atTx)
  subst projected
  have atView := site.atTx.trans (congrArg some planView.symm)
  obtain ⟨plan, _, wire, _, _, assembled⟩ := source.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ scope.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := (congrArg MixedBlockProjection.Projection.view assembled).symm ▸ wire
  obtain ⟨original, component, tail, readback⟩ := component_source framed atView roles
    source.admission.supportedNext.1 format branch orchard present
  have eqView := TxView.supported_injective (Option.some.inj (readback.original.symm.trans site.atTx))
  subst original
  have eqComponent := Option.some.inj (readback.region.symm.trans site.region)
  subst component
  have eqTail := Option.some.inj (readback.tailAt.symm.trans site.tail)
  subst tail
  have bundleShape : SourceBundle before.profile.consensus.subsidy.maxMoney (some bundle) := by
    cases pool : site.source.pool with
    | orchard => exact (show tx.orchard = some bundle by simpa [Pool.projected, pool] using present) ▸ orchard.1
    | ironwood => exact (show tx.ironwood = some bundle by simpa [Pool.projected, pool] using present) ▸ ironwood
  have size : 0 < site.source.component.actions.length ∧ site.source.component.actions.length < 2 ^ 16 := by
    have positive : 0 < bundle.actions.length := List.length_pos_iff.mpr bundleShape.1
    simpa only [readback.length] using And.intro positive bundleShape.2.1
  have proofSize (canonical : site.source.revision ≠ .insecurePreNu62) :
      SourceProofLength site.source.component.actions.length site.source.tail.proof.length := by
    have exactLength : SourceCanonicalProofLength (some bundle) := by
      cases pool : site.source.pool with
      | orchard =>
        have revision : Pool.orchard.revision scope.prepared.era = some site.source.revision := by
          simpa only [pool] using site.revision
        exact (show tx.orchard = some bundle by simpa [Pool.projected, pool] using present) ▸ proofs.1
          (orchard_canonical_active source.admission.eraSelected revision canonical)
      | ironwood => exact (show tx.ironwood = some bundle by simpa [Pool.projected, pool] using present) ▸ proofs.2.1
    simpa only [SourceCanonicalProofLength, readback.length, readback.proofLength] using exactLength
  have bound : BoundNativeJob scope.prepared site.source.job := by
    rw [owned, show scope.prepared.scriptContexts[site.source.job.txIndex]? = some previous from context]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have samePrevious := congrArg Job.previousOutputs owned
  have exactContext : scope.prepared.scriptContexts[site.source.job.txIndex]? = some site.source.job.previousOutputs := by
    rw [samePrevious]
    simp [verifyJob, semanticBaseJob, ordinal, context]
  exact ⟨⟨site.kind, bound, exactContext, site.revision,
    readback.allowed, readback.branch, site.region, site.tail, size, readback.flags, proofSize⟩,
    source.binding.2.1.symm, site.atTx, readback.bytes, readback.wire,
    tx, bundle, atPrepared, present, readback.balance, readback.length, readback.anchor⟩

/-- Coverage filters the independently generated original verification
jobs, preserving multiplicity and their exact positional order. -/
theorem jobs_canonical {scope : MixedBlockValidation.Prepared} (canonical : CanonicalPlan scope.prepared)
    (full : Bool) :
    jobs scope full =
      (sourceVerifyJobs scope.prepared.before scope.prepared.block scope.prepared.scriptContexts 0
        scope.prepared.block.transactions).filter (if full then covered scope.prepared.era
          else MixedBlockValidation.coveredActionProof scope.prepared.era) := by
  rw [← canonical_verify_jobs canonical, List.filter_filter]
  apply List.filter_congr
  intro job _
  cases full <;> cases kind : job.kind <;>
    simp [jobs, covered, MixedBlockValidation.coveredActionJob, MixedBlockValidation.coveredActionProof,
      isActionVerify, kind]

theorem Site.postNu63_of_active {check scope} (site : Site check scope)
    (active : scope.prepared.era.hasIronwood = true) : site.source.revision = .postNu63 := by
  have selected := site.revision
  cases pool : site.source.pool <;> cases era : scope.prepared.era <;>
    simp_all [Pool.revision, Era.orchardCircuit, Era.hasIronwood]

theorem Inventory.modern {check scope} (inventory : Inventory check scope)
    (proofOnly : inventory.fullCoverage = false) {site : Site check scope} (member : site ∈ inventory.val) :
    site.source.revision = .postNu63 := by
  have covered := (List.mem_filter.mp (inventory.siteJob member)).2
  rw [proofOnly] at covered
  exact site.postNu63_of_active (Bool.and_eq_true_iff.mp covered).1

/-- Each present covered pool at its original transaction ordinal has an
entry in the returned inventory, even if its proof bytes match another site. -/
theorem Inventory.atBundle {check before scope} (inventory : Inventory check scope)
    (binding : PreparationBinding before scope.commitments.projection.block scope.prepared)
    {ordinal : Nat} {tx : Transaction} {bundle : Bundle} {pool : Pool} {previous : List Output}
    {revision : Zcash.Pools.Orchard.Historical.CircuitRevision}
    (atTx : scope.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) (policy : pool.revision scope.prepared.era = some revision)
    (applies : inventory.fullCoverage = true ∨ revision = .postNu63)
    (context : scope.prepared.scriptContexts[ordinal]? = some previous) :
    ∃ site ∈ inventory.val, site.source.pool = pool ∧ site.source.job.txIndex = ordinal ∧
      site.source.job.previousOutputs = previous ∧ site.source.revision = revision := by
  let job := verifyJob scope.prepared.before scope.prepared.block pool ordinal previous
  have required : job ∈ scope.prepared.jobs :=
    verify_job_member binding.2.2.2 (binding.2.1.symm ▸ atTx) present context
  have included : job ∈ jobs scope inventory.fullCoverage := by
    refine List.mem_filter.mpr ⟨required, ?_⟩
    cases full : inventory.fullCoverage <;> cases pool <;> cases era : scope.prepared.era <;>
      simp_all [job, verifyJob, semanticBaseJob, covered, MixedBlockValidation.coveredActionJob,
        MixedBlockValidation.coveredActionProof, Pool.jobKind, Pool.revision, Era.orchardCircuit,
        Era.hasIronwood, Era.hasOrchard]
  have owned : job ∈ inventory.val.map (·.source.job) := inventory.property.symm ▸ included
  obtain ⟨site, member, same⟩ := List.mem_map.mp owned
  have kind : site.source.pool.jobKind = pool.jobKind := site.kind.symm.trans (congrArg Job.kind same)
  have samePool : site.source.pool = pool := by
    cases p : site.source.pool <;> cases pool <;> simp_all [Pool.jobKind]
  have sameRevision : site.source.revision = revision :=
    Option.some.inj (site.revision.symm.trans (samePool.symm ▸ policy))
  exact ⟨site, member, samePool, congrArg Job.txIndex same, congrArg Job.previousOutputs same, sameRevision⟩

theorem Site.signatureJob_kind {check scope} (site : Site check scope) :
    (MixedBlockValidation.actionSignatureJob site.source.job).kind =
      match site.source.pool with | .orchard => .orchardSignatures | .ironwood => .ironwoodSignatures := by
  cases pool : site.source.pool <;>
    simp [MixedBlockValidation.actionSignatureJob, MixedBlockValidation.residualActionJob, site.kind,
      pool, Pool.jobKind, Era.hasIronwood]

theorem Site.coveredJob {check scope} (site : Site check scope) :
    covered scope.prepared.era site.source.job = true := by
  have revision := site.revision
  cases pool : site.source.pool <;> cases era : scope.prepared.era <;>
      simp_all [covered, MixedBlockValidation.coveredActionJob, site.kind, Pool.jobKind, Pool.revision,
      Era.orchardCircuit, Era.hasIronwood, Era.hasOrchard]

/-- A covered original occurrence has neither native authorization role,
including no proof-only rewrite carrying the same source identity. -/
theorem Site.noNativeAuthorization {check scope} (site : Site check scope) (localSapling : Bool)
    (canonical : CanonicalPlan scope.prepared) :
    let dispatched := (MixedBlockValidation.ReceiptMode.actionFull localSapling).jobs scope
    site.source.job ∉ dispatched ∧
      MixedBlockValidation.actionSignatureJob site.source.job ∉ dispatched := by
  constructor
  · intro member
    have omitted := (MixedBlockValidation.ReceiptMode.mem_jobs_actionFull.mp member).2.2
    exact Bool.noConfusion (site.coveredJob.symm.trans omitted)
  · intro member
    have original := (MixedBlockValidation.ReceiptMode.mem_jobs_actionFull.mp member).1
    have ⟨notOrchard, notIronwood⟩ := RedPallas.canonicalJob_notSignature canonical original
    cases pool : site.source.pool with
    | orchard => exact notOrchard (by simpa [pool] using site.signatureJob_kind)
    | ironwood => exact notIronwood (by simpa [pool] using site.signatureJob_kind)

theorem Inventory.fullAtJob {check scope} (inventory : Inventory check scope) (full : inventory.Full)
    {i : Nat} {job : Job} (atJob : (jobs scope inventory.fullCoverage)[i]? = some job) :
    ∃ site, inventory.val[i]? = some site ∧ site.source.job = job ∧ site.Full := by
  obtain ⟨site, atSite, same⟩ := inventory.atJob atJob
  exact ⟨site, atSite, same, full _ (List.mem_of_getElem? atSite)⟩

theorem Site.residualJob_mem {check scope} (site : Site check scope) (localSapling : Bool)
    (modern : site.source.revision = .postNu63) :
    MixedBlockValidation.residualActionJob scope.prepared.era site.source.job ∈
      (MixedBlockValidation.ReceiptMode.actionLocal localSapling).jobs scope := by
  have active : scope.prepared.era.hasIronwood = true := by
    have revision := site.revision
    cases pool : site.source.pool <;> cases era : scope.prepared.era <;>
      simp_all [Pool.revision, Era.orchardCircuit, Era.hasIronwood]
  have other : site.source.job.kind ≠ .sapling := by
    rw [site.kind]
    cases site.source.pool <;> decide
  rw [MixedBlockValidation.ReceiptMode.jobs_actionLocal]
  simp only [active, if_true]
  apply List.mem_map_of_mem
  cases localSapling
  · exact site.scheduled
  · exact Zcash.Validation.Historical.Prepared.mem_residualSaplingJobs.mpr ⟨site.scheduled, other⟩

/-- The selected replacement has its own role and the exact original
occurrence fields. No success is read from the removed aggregate proof job. -/
theorem Site.residualReceipt {check scope receipts} (site : Site check scope) (localSapling : Bool)
    (modern : site.source.revision = .postNu63) (shapes : ExactNativeReceiptShapes scope.prepared
      ((MixedBlockValidation.ReceiptMode.actionLocal localSapling).jobs scope) receipts) :
    let job := MixedBlockValidation.residualActionJob scope.prepared.era site.source.job
    ∃ receipt, (job, receipt) ∈ ((MixedBlockValidation.ReceiptMode.actionLocal localSapling).jobs scope).zip receipts ∧
      SourceReceiptShape scope.prepared job receipt := by
  exact receipt_shape_for_member shapes (site.residualJob_mem localSapling modern)

end Zcash.Validation.Historical.Ironwood.LocalAuthorization
