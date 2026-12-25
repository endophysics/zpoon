module

public import Zcash.Validation.Historical.Pallas.Plan
public import Zcash.Chain.Historical.ActionCompositionProofs

@[expose] public section

namespace Zcash.Validation.Historical.Pallas

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Accounting.PoolEffects
open Zcash.Upgrades.Historical
open Zcash.Primitives.Blake2b256 (Digest Interpretation)

/-- The SDK predicates retain each exact encoded call. They do not assert point
admission, local calculation, extraction, or any primitive's security. -/
structure EncodedAlgorithms where
  aggregateProof : Zcash.Pools.Orchard.Historical.CircuitRevision → List (List Hash32) → ByteArray → Prop
  spendSignature : Hash32 → Digest → ByteArray → Prop
  bindingSignature : Hash32 → Digest → ByteArray → Prop

def EncodedAlgorithms.spec (algorithms : EncodedAlgorithms) : Algorithms where
  aggregateProof revision rows proof := algorithms.aggregateProof revision (rows.map (·.map encodeBase)) proof
  spendSignature key := algorithms.spendSignature key.representation
  bindingSignature key := algorithms.bindingSignature key.representation

structure VerifiedSdkCalls (algorithms : EncodedAlgorithms) (inputs : SdkInputs) : Prop where
  aggregate : algorithms.aggregateProof inputs.revision inputs.instances inputs.proof
  spends : ∀ action ∈ inputs.actions, algorithms.spendSignature action.rk inputs.sighash action.signature
  binding : algorithms.bindingSignature inputs.bindingKey inputs.sighash inputs.bindingSignature

/-- `Reports` selects the actual retained readback attached to a native receipt.
This association must come from the provider observation, not a local re-echo. -/
abbrev Reports := Receipt → Option Report

/-- Residual SDK trust: the owning provider's proof and signatures are verified
on its *reported* inputs. Independent local comparison, not this premise,
establishes correspondence to the original-byte concrete plan. -/
def NativeCallMeaning (algorithms : EncodedAlgorithms) (native : HistoricalPrimitives)
    (before : State) (raw : ByteArray) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (reports : Reports) : Prop :=
  ∀ (source : Occurrence) (receipt : Receipt) (report : Report),
    source.Original prepared projection raw →
    (let context := nextNativeContext raw before projection.block prepared.era
     match source.pool with
     | .orchard => SourceOrchardVerification native context source.job receipt
     | .ironwood => SourceIronwoodVerification native context source.job receipt) →
    reports receipt = some report → VerifiedSdkCalls algorithms report.inputs

/-- Runtime observation for one pair. This refers to the same executable
preflight and full comparison as the worker; there is no proposed key to assume. -/
def ExecutedAt (R : Realization) (hash : Interpretation) (reports : Reports)
    (source : Occurrence) (receipt : Receipt) : Prop :=
  ∃ (plan : PreparedPlan R hash source) (report : Report),
    reports receipt = some report ∧ preflightOccurrence R hash source = .ok plan ∧
      ∃ compared, plan.confirm report = .ok compared

/-- The selected original-block result provides the actual occurrence
preflight, which together with exact receipt confirmation is what the
accepted-use consumer requires. -/
theorem ExecutedAt.ofConfirmed {hash : Interpretation} {reports : Reports}
    (result : BundleReadback R hash raw era job) {receipt : Receipt} {report : Report}
    (reported : reports receipt = some report) {compared : {_u : Unit //
      report.job = result.selection.source.job ∧ report.inputs = result.inputs}}
    (confirmed : result.plan.confirm report = .ok compared) :
    ExecutedAt R hash reports result.selection.source receipt :=
  ⟨result.plan, report, reported, result.plan.executedPreflight, compared, confirmed⟩

abbrev ReceiptCoverage (R : Realization) (hash : Interpretation) (reports : Reports)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (raw : ByteArray)
    (receipts : List Receipt) :=
  ∀ source receipt, source.Original prepared projection raw →
    (source.job, receipt) ∈ prepared.jobs.zip receipts → SourceReceiptShape prepared source.job receipt →
    ExecutedAt R hash reports source receipt

private theorem instances_readback (source : Occurrence) (plan : Plan) :
    (readback source plan).instances = plan.instances.map (·.map encodeBase) := by
  apply List.ext_getElem?
  intro index
  simp only [SdkInputs.instances, readback, ActionCall.ofUse, Plan.instances, List.getElem?_map, List.getElem?_zipIdx]
  cases plan.actions[index]? <;> rfl

theorem readbackAt {source : Occurrence} {plan : Plan} {index : Nat} {use : ActionUse}
    (selected : plan.actions[index]? = some use) :
    (readback source plan).actions[index]? = some (ActionCall.ofUse source.transaction.bytes use index) := by
  simp [readback, List.getElem?_zipIdx, selected]

private theorem fieldReadback {raw : Hash32} {field : BaseField} (decoded : decodeBase raw = some field) :
    encodeBase field = raw := by
  apply BitVec.eq_of_toNat_eq
  exact (encodeBase_value field).trans ((decodeBase_eq_some_iff raw field).mp decoded).symm

theorem sourceAnchorReadback {group : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    (inputs : SourcePlan group hash source plan) : (readback source plan).anchor = source.tail.anchor :=
  fieldReadback inputs.anchor

/-- The SDK observation's complete Action readback uses the original ordered
role encodings, original spend signature, and the independently specified row. -/
theorem sourceActionReadback {group : GroupOps} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    (inputs : SourcePlan group hash source plan) {index : Nat} {use : ActionUse}
    (selected : plan.actions[index]? = some use) :
    ∃ (action : ActionView) (signature : Span) (row : List BaseField) (call : ActionCall),
      source.component.actions[index]? = some action ∧ source.tail.actionSigs[index]? = some signature ∧
      (readback source plan).actions[index]? = some call ∧
      call.ordinal = index ∧ call.cv = action.cv ∧ call.nullifier = action.nullifier ∧ call.rk = action.rk ∧
      call.cmx = action.cmx ∧ call.ephemeralKey = action.ephemeralKey ∧
      call.signature = signature.extract source.transaction.bytes ∧ call.instanceWords = row.map encodeBase ∧
      plan.instances[index]? = some row ∧ SourceInstance use.inputs row ∧
      row.length = instanceArity source.revision := by
  obtain ⟨action, signature, atAction, atSignature, original, arity⟩ := inputs.actionAt selected
  obtain ⟨atRow, rowSpec⟩ := Plan.instanceAt selected
  exact ⟨action, signature, use.inputs.instanceValues, ActionCall.ofUse source.transaction.bytes use index,
    atAction, atSignature, readbackAt selected, rfl, original.cv, fieldReadback original.nullifier,
    original.rk, fieldReadback original.cmx, original.ephemeral,
    congrArg (fun (span : Span) => span.extract source.transaction.bytes) original.signatureAt, rfl, atRow, rowSpec, arity⟩

private theorem checkedSdkCalls {algorithms : EncodedAlgorithms} {source : Occurrence} {plan : Plan}
    (calls : VerifiedSdkCalls algorithms (readback source plan)) : Verification algorithms.spec source plan := by
  refine ⟨?_, ?_, calls.binding⟩
  · have aggregate := calls.aggregate
    rw [instances_readback] at aggregate
    exact aggregate
  · intro use member
    obtain ⟨index, selected⟩ := List.mem_iff_getElem?.mp member
    exact calls.spends _ (List.mem_of_getElem? (readbackAt selected))

/-- Named concrete-construction route into the existing accepted-use record.
The report is only used after local derivation and full encoded comparison. -/
theorem acceptedUseOfCheckedReceipt {R : Realization} {hash : Interpretation} {algorithms : EncodedAlgorithms}
    {native : HistoricalPrimitives} {before : State} {raw : ByteArray} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {receipts : List Receipt} {source : Occurrence}
    {receipt : Receipt} {reports : Reports}
    (original : source.Original prepared projection raw)
    (paired : (source.job, receipt) ∈ prepared.jobs.zip receipts)
    (shape : SourceReceiptShape prepared source.job receipt)
    (meaning : SourceNativeJob native (nextNativeContext raw before projection.block prepared.era) source.job receipt)
    (calls : NativeCallMeaning algorithms native before raw prepared projection reports)
    (executed : ExecutedAt R hash reports source receipt) :
    ∃ plan, AcceptedUse R.group R.decoder hash algorithms.spec source prepared projection raw receipts plan := by
  obtain ⟨plan, report, reported, _, compared, _⟩ := executed
  have verified := calls source receipt report original (native_action_meaning original.selected meaning) reported
  rw [compared.property.2] at verified
  exact ⟨plan.checked.val, original, ⟨receipt, paired, shape⟩, ⟨plan.checked, plan.built, rfl⟩,
    buildPlan_sound original.wire plan.built, checkedSdkCalls verified⟩

/-- This algebra uses the selected checked group laws. The zero-randomness
term of the old definition disappears, preserving signed reduction. -/
theorem bindingKeySignedFold (R : Realization) (commitments : List Point) (balance : Int) :
    R.group.bindingKey commitments balance =
      R.group.add (R.group.sum commitments)
        (R.group.neg (R.group.scale (scalarOfInt balance) R.group.valueBase)) := by
  unfold GroupOps.bindingKey GroupOps.commit
  rw [R.laws.scaleZero, R.laws.addIdentity]

/-- Original commitment fold, indexed rather than a multiset result. In
particular every source `cv` (even identity, repeated, or disabled) is used. -/
theorem indexedBindingKey {R : Realization} {hash : Interpretation} {source : Occurrence} {plan : Plan}
    (inputs : SourcePlan R.group hash source plan) :
    plan.commitments.length = source.component.actions.length ∧
    (∀ (index : Nat) (point : Point), plan.commitments[index]? = some point →
      ∃ (action : ActionView) (signature : Span), source.component.actions[index]? = some action ∧
        source.tail.actionSigs[index]? = some signature ∧ R.decoder action.cv = .ok (some point)) ∧
    plan.bindingKey = R.group.add (R.group.sum plan.commitments)
      (R.group.neg (R.group.scale (scalarOfInt source.tail.balance) R.group.valueBase)) := by
  refine ⟨by simpa [Plan.commitments] using inputs.actionCount, ?_, inputs.bindingKey.trans (bindingKeySignedFold R _ _)⟩
  intro index point atPoint
  cases atUse : plan.actions[index]? with
  | none => simp [Plan.commitments, atUse] at atPoint
  | some use =>
    have pointEq : use.inputs.cv = point := by simpa [Plan.commitments, atUse] using atPoint
    obtain ⟨action, signature, ha, hs, row, _⟩ := inputs.actionAt atUse
    exact ⟨action, signature, ha, hs, (R.faithful _ _).mpr (pointEq ▸ row.cv)⟩

/-- Exact extraction and paired-transcript assumptions from the existing
balance proof. The basis premise is supplied separately and visibly. -/
structure ExtractionPremises {Transcript : Type} (group : GroupOps) (primitives : Primitives) (algorithms : Algorithms)
    (source : Occurrence) (plan : Plan) (transcript : Transcript) where
  actionReturned : List AuxiliaryInputs → Prop
  bindingReturned : ZeroOpening group plan.bindingKey → Prop
  paired : Transcript → Point → Hash32 → CommitmentOpening → CommitmentOpening → Prop
  supported : KnowledgeRevision source.revision
  actionProof : algorithms.aggregateProof source.revision plan.instances source.proofBytes →
    ∃ witnesses, actionReturned witnesses ∧ OrderedActions
      (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) witnesses
  bindingSignature : algorithms.bindingSignature plan.bindingKey plan.message source.bindingSignature →
    ∃ zero, bindingReturned zero
  associate : ∀ witnesses zero, actionReturned witnesses → bindingReturned zero →
    paired transcript plan.bindingKey (Hash32.ofWireBytes32 plan.message.val plan.message.property)
      (residualOpening witnesses source.tail.balance) zero.opening
  commitmentSecurity : TranscriptNoEquivocation group paired transcript plan.bindingKey
    (Hash32.ofWireBytes32 plan.message.val plan.message.property)

def ExtractionPremises.withBases {Transcript : Type} {transcript : Transcript} {group primitives algorithms source plan}
    (extraction : ExtractionPremises group primitives algorithms source plan transcript)
    (bases : primitives.ProtocolBases group) : FiniteExtraction group primitives algorithms source plan transcript :=
  ⟨bases, extraction.actionReturned, extraction.bindingReturned, extraction.paired, extraction.supported,
    extraction.actionProof, extraction.bindingSignature, extraction.associate, extraction.commitmentSecurity⟩

/-- Use the checked readback for the exact owning job of the observed step.
All unrelated provider receipts and original-context obligations are retained. -/
theorem actionAuthorizationWith {R : Realization} {sha : Sha256.Interpretation} {hash : Interpretation}
    {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives} {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted}
    {tx : Transaction} {pool : Pool} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (coverage : ∀ source receipt, source.pool = pool → source.job.txIndex = ordinal →
      source.Original result.prepared result.commitments.projection raw →
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts →
      SourceReceiptShape result.prepared source.job receipt → ExecutedAt R hash reports source receipt) :
    ∃ (source : Occurrence) (plan : Plan), source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      AcceptedUse R.group R.decoder hash algorithms.spec source result.prepared result.commitments.projection raw result.receipts plan := by
  obtain ⟨source, receipt, original, exactPool, exactIndex, balance, within, paired, shape⟩ :=
    observed.actionAuthorizationOwner parent atTx present
  have composition := (observed.poolComposition parent).1
  have meanings := native_meanings_from_exact_shapes native raw before result.commitments.projection.block
    result.prepared result.receipts composition.accepted.exactReceiptShapes provider
  obtain ⟨plan, accepted⟩ := acceptedUseOfCheckedReceipt original paired shape
    (exact_native_meaning_at meanings paired) calls (coverage source receipt exactPool exactIndex original paired shape)
  exact ⟨source, plan, exactPool, exactIndex, balance, within, accepted⟩

private theorem orderedNets {group primitives pool} {txs : List Transaction}
    (atIndex : ∀ (ordinal : Nat) tx, txs[ordinal]? = some tx → ∃ net, PoolNet group primitives pool tx net) :
    ∃ nets, OrderedActions (PoolNet group primitives pool) txs nets := by
  induction txs with
  | nil => exact ⟨[], .nil⟩
  | cons first rest ih =>
    obtain ⟨net, head⟩ := atIndex 0 first rfl
    obtain ⟨nets, tail⟩ := ih fun ordinal tx selected => atIndex (ordinal + 1) tx (by simpa using selected)
    exact ⟨net :: nets, .cons head tail⟩

/-- Read the installed balances on the same accepted input; present pools use
only their indexed checked receipt, and extraction remains conditional. -/
theorem installedDeltasWith {Transcript : Type} {R : Realization} {sha : Sha256.Interpretation} {hash : Interpretation}
    {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives} {primitives : Primitives} {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (coverage : ReceiptCoverage R hash reports result.prepared result.commitments.projection raw result.receipts)
    (bases : primitives.ProtocolBases R.group)
    (security : ∀ source plan,
      AcceptedUse R.group R.decoder hash algorithms.spec source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (ExtractionPremises R.group primitives algorithms.spec source plan transcript)) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet R.group primitives .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet R.group primitives .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum := by
  have atIndex (pool : Pool) : ∀ (ordinal : Nat) tx,
      result.commitments.projection.block.transactions[ordinal]? = some tx →
      ∃ net, PoolNet R.group primitives pool tx net := by
    intro ordinal tx atTx
    cases projected : pool.projected tx with
    | none => exact ⟨0, .absent projected⟩
    | some bundle =>
      obtain ⟨source, plan, samePool, _, balance, _, accepted⟩ :=
        actionAuthorizationWith observed parent provider calls atTx projected
          (fun source receipt _ _ => coverage source receipt)
      obtain ⟨_, ⟨extraction⟩⟩ := security source plan accepted
      obtain ⟨witnesses, ordered, hidden⟩ := accepted.hiddenBalance R.laws (extraction.withBases bases)
      exact ⟨totalNet witnesses, .present projected samePool balance ordered hidden⟩
  obtain ⟨orchard, orchardNet⟩ := orderedNets (atIndex .orchard)
  obtain ⟨ironwood, ironwoodNet⟩ := orderedNets (atIndex .ironwood)
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  exact ⟨composition, ledger, orchard, ironwood, orchardNet, ironwoodNet,
    installed_action_deltas composition.composition orchardNet ironwoodNet⟩

end Zcash.Validation.Historical.Pallas
