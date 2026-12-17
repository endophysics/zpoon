module

public import Zcash.Chain.Historical.SaplingCompositionProofs
public import Zcash.Validation.Historical.SaplingConstructionProofs
public import Zcash.Validation.Historical.SaplingCheckProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Encoding.Fields Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256

/-- Unconditional on native crypto meanings. The actual accepted receipt
contains the exact plan including both successful operation markers. -/
structure AcceptedUse (hash : Interpretation) (result : MixedBlockValidation.Accepted) (raw : ByteArray)
    (source : Occurrence) (receipt : Receipt) (plan : Plan) : Prop where
  original : source.Original result.prepared result.commitments.projection raw
  paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts
  shape : SourceReceiptShape result.prepared source.job receipt
  inputs : SourcePlan Coordinates.group hash source plan
  observed : receipt.saplingAuthorization = some (plan.batch source)
  constructed : buildPlan Coordinates.group hash source ((plan.batch source).spends.map (·.inputs))
    ((plan.batch source).outputs.map (·.inputs)) = .ok plan

theorem Occurrence.Original.selected {source : Occurrence} {prepared projection raw}
    (o : source.Original prepared projection raw) : select projection source.job = some source := by
  have view : (projection.view.transactions[source.job.txIndex]?).bind modern = some source.transaction := by
    rw [o.original]
    cases source.transaction <;> rfl
  have b := o.balance
  have s := o.signature
  unfold Occurrence.component at b s
  unfold select
  rw [view]
  simp [o.kind, b, s, guard, bind, pure, Option.bind]

private theorem zip_hint (call : α → β → γ) (inputs : γ → δ) (hint : α → δ)
    (project : ∀ a b, inputs (call a b) = hint a) {xs : List α} {ys : List β}
    (same : xs.length = ys.length) : (xs.zipWith call ys).map inputs = xs.map hint := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys => simp [project, ih (Nat.succ.inj same)]

/-- Completeness is about constructing and comparing inputs, not about
obtaining an accepting proof. The plan exists before any receipt is supplied. -/
theorem checkOneM_constructible (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    {source : Occurrence} {prepared projection raw} (o : source.Original prepared projection raw)
    (domain : Domain Coordinates.group source) :
    ∃ p : Plan, SourcePlan Coordinates.group hash source p ∧
      buildPlan Coordinates.group hash source ((p.batch source).spends.map (·.inputs))
        ((p.batch source).outputs.map (·.inputs)) = .ok p ∧
      ∀ r : Receipt, r.job = source.job → r.saplingAuthorization = some (p.batch source) →
        Budget projection r → checkOneM (m := Id) exchange job projection r = .ok () := by
  obtain ⟨ss, os, p, built, derived⟩ := buildPlan_complete Coordinates.group hash o.wire domain
  have exactInputs : buildPlan Coordinates.group hash source ((p.batch source).spends.map (·.inputs))
      ((p.batch source).outputs.map (·.inputs)) = .ok p := by
    obtain ⟨proofs, sigs, outputs, _⟩ := Occurrence.inventory o
    have spends := zip_hint (spendCall source.transaction.bytes) SaplingSpendCall.inputs
      (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := p.spends)
      (ys := source.component.spendProofs.zip source.component.spendAuthSigs)
      (by simp [List.length_zip, proofs, sigs, derived.spends.lengths])
    have outs := zip_hint (outputCall source.transaction.bytes) SaplingOutputCall.inputs
      (fun i => i.instanceValues.map Fin.val) (fun _ _ => rfl) (xs := p.outputs)
      (ys := source.component.outputProofs) (by rw [outputs, derived.outputs.lengths])
    simp only [Plan.batch, spends, outs]
    cases hf : buildFields Coordinates.group source ss os with
    | error e => simp [buildPlan, hf, bind, Except.bind] at built
    | ok f =>
      cases ht : signingTree source with
      | error e => simp [buildPlan, hf, ht, bind, Except.bind] at built
      | ok tree =>
        have same : Plan.mk f.val (tree.eval hash) = p := by
          simpa [buildPlan, hf, ht, bind, Except.bind, pure, Except.pure] using built
        subst p
        exact buildPlan_exact f.property ht
  refine ⟨p, derived, exactInputs, ?_⟩
  intro r associated observed budget
  apply checkOneM_complete hash exchange truth job projection r budget
  simp [checkOne, associated, o.selected, observed, exactInputs, bind, Except.bind, compareBatch]

theorem AcceptedUse.operations {hash result raw source receipt plan native}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt) :
    native.queued source.job (plan.batch source) ∧ native.validated source.job (plan.batch source) := by
  have outcome := adapter _ use.observed use.shape.1.2.1
  rw [use.shape.1.1] at outcome
  exact outcome

private theorem sum_wellFormed {g : GroupOps} (laws : GroupLaws g)
    {R : α → β → Prop} (cv : β → Point) (valid : ∀ a b, R a b → (cv b).WellFormed)
    {xs : List α} {ys : List β} (rows : Rows R xs ys) : (g.sum (ys.map cv)).WellFormed := by
  induction rows with
  | nil => exact laws.identityWellFormed
  | cons h _ rest => exact laws.addClosed _ _ (valid _ _ h) rest

theorem SourcePlan.binding_wellFormed {g hash source plan}
    (derived : SourcePlan g hash source plan) (laws : GroupLaws g) : plan.bindingKey.WellFormed := by
  rw [derived.binding]
  have spends := sum_wellFormed laws SpendInputs.cv (R := SpendSource g (source.component.anchor.map Prod.fst))
    (fun _ _ h => h.cv.valid) derived.spends
  have outputs := sum_wellFormed laws OutputInputs.cv (R := OutputSource g)
    (fun _ _ h => h.cv.valid) derived.outputs
  exact laws.addClosed _ _ (laws.addClosed _ _ spends (laws.negClosed _ outputs))
    (laws.negClosed _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1))

theorem AcceptedUse.statements {hash result raw source receipt plan native alg p red}
    (use : AcceptedUse hash result raw source receipt plan) (adapter : AdapterMeaning native receipt)
    (sound : BatchSound native alg source.job (plan.batch source))
    (laws : GroupLaws Coordinates.group) (meaning : VerifierMeaning Coordinates.group alg p red) :
    Statements Coordinates.group p red raw source plan := by
  obtain ⟨queued, validated⟩ := use.operations adapter
  constructor
  · intro index i found
    obtain ⟨_, proof, signature, _, _, _, _, _, _, _, related, hp, hs, _, _, _, _, _, _, row, explicit, _⟩ :=
      use.inputs.spendAt use.original found
    obtain ⟨valid, signed⟩ := sound.spend queued validated index _ i plan.message row explicit related.rk.valid rfl rfl
    have admitted : i.Admitted Coordinates.group := ⟨related.cv.external, related.rk.external⟩
    exact ⟨proof, signature, hp, hs, admitted,
      meaning.spend i (proof.extract raw) ⟨related.cv.valid, related.rk.valid⟩ admitted valid,
      meaning.authorization _ _ _ related.rk.valid signed⟩
  · intro index i found
    obtain ⟨_, proof, _, _, _, _, _, related, hp, _, _, _, _, row, explicit⟩ := use.inputs.outputAt use.original found
    have valid := sound.output queued validated index _ i row explicit
    have admitted : i.Admitted Coordinates.group := ⟨related.cv.external, related.ephemeral.external⟩
    exact ⟨proof, hp, admitted, meaning.output i (proof.extract raw)
      ⟨related.cv.valid, related.ephemeral.valid⟩ admitted valid⟩
  · have sig := meaning.binding _ _ _ (use.inputs.binding_wellFormed laws)
      (sound.binding queued validated plan.bindingKey plan.message (use.inputs.binding_wellFormed laws) rfl rfl)
    simpa [Plan.batch, Occurrence.bindingSignature, use.original.bytes] using sig

end Zcash.Validation.Historical.SaplingAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open SaplingAuthorization
open ActionAuthorization (TxView)

/-- Applies also to the occurrence returned by `saplingAccounting`. No
claim about what a different transaction with equal field values did. -/
theorem MixedStepObservation.saplingUse {sha hash before raw receivedAt result} {source : Occurrence} {receipt : Receipt}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (original : source.Original result.prepared result.commitments.projection raw)
    (paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts)
    (shape : SourceReceiptShape result.prepared source.job receipt) :
    ∃ plan, AcceptedUse hash result raw source receipt plan := by
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have selected := original.selected
  rw [← shape.1.1] at selected
  have checked := check_member (MixedBlockValidation.finish_sapling finished) (List.of_mem_zip paired).2
  obtain ⟨plan, obs, built⟩ := checkOne_plan selected checked
  exact ⟨plan, original, paired, shape, buildPlan_sound original.wire built, obs, built⟩

/-- Principal consumer: no assumed equality to a separately reconstructed
verifier input. Both maintained executions enforce this gate before any
checked tree installation. The public accounting is for that same `result`. -/
theorem MixedStepObservation.saplingInputs {sha hash before raw receivedAt result} {ordinal : Nat}
    {tx : Transaction} {transaction : TxView}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan),
      AcceptedUse hash result raw source receipt plan ∧ source.transaction = transaction ∧
      source.job.txIndex = ordinal ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      tx.saplingBalance = (plan.batch source).balance ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, original, same, index, balance, within, paired, shape⟩ :=
    observed.saplingAuthorizationOwner parent atTx indexed present
  obtain ⟨plan, use⟩ := observed.saplingUse original paired shape
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  exact ⟨source, receipt, plan, use, same, index, within, balance, composition, ledger,
    composition.composition.installed.sapling⟩

end Zcash.Validation.Historical.UtxoProvenance

namespace Zcash.Validation.Historical.MixedBlockValidation

/-- A mismatched adapter stream cannot change the published state, even
if an earlier stage already failed. The continuation sees the exact parent. -/
theorem sapling_refusal {hash sinsemilla pedersen} {scope : Prepared} {receipts}
    (rejected : SaplingAuthorization.check hash scope.commitments.projection receipts ≠ .ok ())
    (next : State → α) :
    next (publishState scope.prepared.before (finish hash sinsemilla pedersen scope receipts)) = next scope.prepared.before := by
  cases done : finish hash sinsemilla pedersen scope receipts with
  | error _ => rfl
  | ok result =>
    obtain ⟨_, _, _, _, same, returned, _⟩ := finish_success_plans hash scope receipts result done
    have exactGate := finish_sapling done
    simp only [Accepted.commitments, same, returned] at exactGate
    exact False.elim (rejected exactGate)

end Zcash.Validation.Historical.MixedBlockValidation
