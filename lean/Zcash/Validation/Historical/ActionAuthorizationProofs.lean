module

public import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Validation.Historical.ActionAuthorizationOwnership
public import Zcash.Validation.Historical.Contracts
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Transaction.SignatureDigest.V6.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Encoding.Fields Zcash.Upgrades.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger

private theorem checkedMessage_sound {hash : Interpretation} {view : TxView} {previous : List Output}
    {message : Zcash.Primitives.Blake2b256.Digest} (wire : view.Wire)
    (computed : view.checkedMessage hash previous = .ok message) :
    view.CommonMessage hash previous message := by
  cases view with
  | v5 view =>
    cases h : Zcash.Transaction.SignatureDigest.V5.digest hash view
        (V5SignatureDigest.shieldedContext previous) with
    | error err => simp [TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have exactMessage : digest.raw = message := by
        simpa [TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash _ wire digest).mp h
  | v6 view =>
    cases h : Zcash.Transaction.SignatureDigest.V6.digest hash view
        (V6SignatureDigest.shieldedContext previous) with
    | error err => simp [TxView.checkedMessage, h, Except.map, Except.mapError] at computed
    | ok digest =>
      have exactMessage : digest.raw = message := by
        simpa [TxView.checkedMessage, h, Except.map, Except.mapError] using computed
      subst message
      exact (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash _ wire digest).mp h

theorem buildPlan_sound {group decoder hash source}
    (wire : source.transaction.Wire) {checked : CheckedPlan group hash source}
    (built : buildPlan group decoder hash source = .ok checked) :
    SourcePlan group hash source checked.val :=
  match buildPlan group decoder hash source, built with
  | .ok result, rfl => ⟨result.property.1, checkedMessage_sound wire result.property.2⟩

private theorem checkedMessage_complete (hash : Interpretation) {view : TxView} {previous : List Output}
    (domain : view.DigestDomain previous) : ∃ result, view.checkedMessage hash previous = .ok result := by
  cases view with
  | v5 view =>
    obtain ⟨digest, computed⟩ := Zcash.Transaction.SignatureDigest.V5.digest_complete hash (view := view)
      (context := V5SignatureDigest.shieldedContext previous) domain
    exact ⟨digest.raw, by simp [TxView.checkedMessage, computed, Except.map, Except.mapError]⟩
  | v6 view =>
    obtain ⟨digest, computed⟩ := Zcash.Transaction.SignatureDigest.V6.digest_complete hash (view := view)
      (context := V6SignatureDigest.shieldedContext previous) domain
    exact ⟨digest.raw, by simp [TxView.checkedMessage, computed, Except.map, Except.mapError]⟩

theorem buildPlan_complete (group : GroupOps) {decoder : PointDecoder} (hash : Interpretation)
    {source : Occurrence} (wire : source.transaction.Wire)
    (domain : PlanDomain source) (truth : FaithfulPointDecoder decoder) :
    ∃ result, buildPlan group decoder hash source = .ok result ∧ SourcePlan group hash source result.val := by
  obtain ⟨_, message⟩ := checkedMessage_complete hash domain.digest
  obtain ⟨result, built⟩ := buildPlan_of_message group domain truth message
  exact ⟨result, built, buildPlan_sound wire built⟩

/-- The selected component has its own wire relation, including for the V5-shaped
front of a V6 transaction. The V5 selector is not applied to that front. -/
theorem TxView.region_wire {tx : TxView} {pool : Pool} {component : Zcash.Pools.Orchard.WireV5.View}
    (wire : tx.Wire) (region : tx.region pool = some component) :
    ∃ begin end_, Zcash.Pools.Orchard.WireV5.ViewWireSpec begin component end_ := by
  cases tx with
  | v5 view =>
    cases pool with
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨_, _, _, _, _, _, body⟩ := wire
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, orchard⟩ := body
      exact ⟨_, _, orchard⟩
    | ironwood => simp [TxView.region] at region
  | v6 view =>
    obtain ⟨_, _, middle, front, _, ironwood, _⟩ := wire
    cases pool with
    | orchard =>
      change some view.orchard = some component at region
      obtain rfl := Option.some.inj region
      obtain ⟨_, _, _, _, _, body⟩ := front
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, orchard⟩ := body
      exact ⟨_, _, orchard⟩
    | ironwood =>
      change some view.ironwood = some component at region
      obtain rfl := Option.some.inj region
      exact ⟨middle, _, ironwood⟩

theorem Occurrence.Original.tail_wire {source : Occurrence} {prepared projection raw}
    (original : source.Original prepared projection raw) :
    ∃ begin end_, Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
      source.component.actions.length begin source.tail end_ := by
  obtain ⟨_, ending, _, _, afterActions, _, tail⟩ := TxView.region_wire original.wire original.selected.region
  have present := original.selected.tail
  cases actions : source.component.actions with
  | nil => exact (Nat.not_lt_zero _ (actions ▸ original.selected.size.1)).elim
  | cons first rest => exact ⟨afterActions, ending, by simpa [actions, present] using tail⟩

theorem Occurrence.Original.signed_and_signatures {source : Occurrence} {prepared projection raw}
    (original : source.Original prepared projection raw) :
    SignedBalance source.tail.balance ∧ source.tail.actionSigs.length = source.component.actions.length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, balance, _, _, _, _, _, _, _, _, _, signatures, _⟩ :=
    original.tail_wire
  exact ⟨I64Spec_value_range balance, signatures.length_eq⟩

theorem SourcePlan.actionCount {group hash source plan} (planSource : SourcePlan group hash source plan) :
    plan.actions.length = source.component.actions.length := planSource.rows.lengths.1

theorem SourcePlan.actionAt {group hash source plan} (planSource : SourcePlan group hash source plan)
    {index : Nat} {use : ActionUse} (selected : plan.actions[index]? = some use) :
    ∃ action signature, source.component.actions[index]? = some action ∧
      source.tail.actionSigs[index]? = some signature ∧
      SourceAction plan.anchor source.tail.flags (source.pool.crossAddress source.revision source.tail.flags)
        action signature use ∧ use.inputs.instanceValues.length = instanceArity source.revision := by
  obtain ⟨action, signature, atAction, atSignature, row⟩ := planSource.rows.atIndex selected
  refine ⟨action, signature, atAction, atSignature, row, PublicInputs.instanceValues_length ?_⟩
  have restriction := row.crossAddress
  cases rev : source.revision <;> cases pool : source.pool <;>
    simp_all [PublicInputs.CircuitDomain, Pool.crossAddress]

theorem Plan.instanceAt {plan : Plan} {index : Nat} {use : ActionUse}
    (selected : plan.actions[index]? = some use) :
    plan.instances[index]? = some use.inputs.instanceValues ∧
      SourceInstance use.inputs use.inputs.instanceValues := by
  constructor
  · simp [Plan.instances, selected]
  · cases cross : use.inputs.disableCrossAddress <;>
      simp [SourceInstance, PublicInputs.instanceValues, cross]

/-- Enumerating the verifier's logical rows retains the same physical
Action and spend signature ordinal, not merely the correct row width. -/
theorem SourcePlan.instanceAt {group hash source plan} (planSource : SourcePlan group hash source plan)
    {index : Nat} {use : ActionUse} (selected : plan.actions[index]? = some use) :
    ∃ action signature row, source.component.actions[index]? = some action ∧
      source.tail.actionSigs[index]? = some signature ∧
      SourceAction plan.anchor source.tail.flags (source.pool.crossAddress source.revision source.tail.flags)
        action signature use ∧ plan.instances[index]? = some row ∧ SourceInstance use.inputs row ∧
      row.length = instanceArity source.revision := by
  obtain ⟨action, signature, atAction, atSignature, original, arity⟩ := planSource.actionAt selected
  obtain ⟨atRow, row⟩ := Plan.instanceAt selected
  exact ⟨action, signature, use.inputs.instanceValues, atAction, atSignature, original, atRow, row, arity⟩

/-- The old combined provider premise says only which pool a native result
represents. The production adapter's extra truth claim is about the bundle
and digest actually passed to Item: its accessors and private SDK row layout
correspond to the successful original-byte plan, with old tenth-row zero
padding. It supplies neither proof soundness nor any extracted witness. -/
def AdapterMeaning (group : GroupOps) (decoder : PointDecoder) (hash : Interpretation)
    (algorithms : Algorithms) (primitives : HistoricalPrimitives) (before : State) (raw : ByteArray)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) : Prop :=
  ∀ (source : Occurrence) (receipt : Receipt), source.Original prepared projection raw →
    let context := nextNativeContext raw before projection.block prepared.era
    (match source.pool with
      | .orchard => SourceOrchardVerification primitives context source.job receipt
      | .ironwood => SourceIronwoodVerification primitives context source.job receipt) →
    ∃ plan, buildPlan group decoder hash source = .ok plan ∧ Verification algorithms source plan.val

theorem native_action_meaning {primitives context prepared source receipt}
    (selected : Occurrence.Selected source prepared) (meaning : SourceNativeJob primitives context source.job receipt) :
    match source.pool with
    | .orchard => SourceOrchardVerification primitives context source.job receipt
    | .ironwood => SourceIronwoodVerification primitives context source.job receipt := by
  have exactKind := selected.kind
  have onlyJob := meaning.2
  cases pool : source.pool <;> simpa [pool, Pool.jobKind, exactKind] using onlyJob

/-- One successful, originally indexed verification use. The bundled proof,
ordered spend authorizations and binding authorization are semantic inputs;
the encoded receipt need not carry private SDK internals. -/
structure AcceptedUse (group : GroupOps) (decoder : PointDecoder) (hash : Interpretation)
    (algorithms : Algorithms) (source : Occurrence) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (raw : ByteArray)
    (receipts : List Receipt) (plan : Plan) : Prop where
  original : source.Original prepared projection raw
  owning : ∃ receipt, (source.job, receipt) ∈ prepared.jobs.zip receipts ∧ SourceReceiptShape prepared source.job receipt
  constructed : ∃ checked, buildPlan group decoder hash source = .ok checked ∧ checked.val = plan
  inputs : SourcePlan group hash source plan
  verifies : Verification algorithms source plan

/-- The exact owning verification receipt is sufficient. The caller chooses
which broader contract, if any, supplies its native meaning. -/
theorem accepted_use_of_receipt {group decoder hash algorithms primitives before source
    prepared projection raw receipts receipt}
    (original : Occurrence.Original source prepared projection raw)
    (paired : (source.job, receipt) ∈ prepared.jobs.zip receipts)
    (shape : SourceReceiptShape prepared source.job receipt)
    (meaning : SourceNativeJob primitives (nextNativeContext raw before projection.block prepared.era)
      source.job receipt)
    (adapter : AdapterMeaning group decoder hash algorithms primitives before raw prepared projection) :
    ∃ plan, AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan := by
  obtain ⟨plan, checked, verified⟩ := adapter source receipt original (native_action_meaning original.selected meaning)
  exact ⟨plan.val, original, ⟨receipt, paired, shape⟩, ⟨plan, checked, rfl⟩,
    buildPlan_sound original.wire checked, verified⟩

theorem AcceptedUse.verifiedActionAt {group decoder hash algorithms source prepared projection raw receipts plan}
    (accepted : AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan)
    {index : Nat} {use : ActionUse} (selected : plan.actions[index]? = some use) :
    ∃ action signature, source.component.actions[index]? = some action ∧
      source.tail.actionSigs[index]? = some signature ∧
      SourceAction plan.anchor source.tail.flags (source.pool.crossAddress source.revision source.tail.flags)
        action signature use ∧ use.inputs.instanceValues.length = instanceArity source.revision ∧
      algorithms.spendSignature use.inputs.rk plan.message (signature.extract raw) := by
  obtain ⟨action, signature, atAction, atSignature, row, arity⟩ := accepted.inputs.actionAt selected
  refine ⟨action, signature, atAction, atSignature, row, arity, ?_⟩
  have verified := accepted.verifies.spends use (List.mem_of_getElem? selected)
  simpa only [row.signatureAt, accepted.original.bytes] using verified

end Zcash.Validation.Historical.ActionAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Pools.Orchard.Statement
open ActionAuthorization

/-- The maintained pure/staged observation supplies the original, exact
prepared vector and ordered success; the two native truth premises supply
only the verification semantics of the owning native call. -/
theorem MixedStepObservation.actionAuthorization {group : GroupOps} {decoder : PointDecoder}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
    {primitives : HistoricalPrimitives} {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {pool : Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract primitives raw before result.commitments.projection.block
      result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms primitives before raw result.prepared
      result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : Occurrence) (plan : Plan), source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan := by
  obtain ⟨source, receipt, original, pool, ordinal, balance, within, paired, shape⟩ :=
    observed.actionAuthorizationOwner parent atTx present
  have composition := (observed.poolComposition parent).1
  have meanings := native_meanings_from_exact_shapes primitives raw before result.commitments.projection.block
    result.prepared result.receipts composition.accepted.exactReceiptShapes provider
  obtain ⟨plan, accepted⟩ := accepted_use_of_receipt original paired shape
    (exact_native_meaning_at meanings paired) adapter
  exact ⟨source, plan, pool, ordinal, balance, within, accepted⟩

end Zcash.Validation.Historical.UtxoProvenance
