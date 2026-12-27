module

public import Zcash.Validation.Historical.RecoveryKeysProofs
public import Zcash.Chain.Historical.SaplingRecoveryProofs
import all Zcash.Chain.Historical.SaplingRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open SaplingAuthorization (componentOf)

abbrev SaplingPrimitives := Zcash.Pools.Sapling.Recovery.Primitives
abbrev IronwoodPrimitives := Zcash.Pools.Orchard.Recovery.Primitives

/-- The gate ran on the exact receipts and prepared source returned by the
    ordinary finisher. This premise also works for a terminal branch veto. -/
theorem finish_success_gate {hash sinsemilla pedersen scope receipts result profile}
    (ok : finish hash sinsemilla pedersen scope receipts profile = .ok result) :
    check result.checked.scope result.receipts profile = .ok () := by
  obtain ⟨checked, finished⟩ := finish_checked ok
  obtain ⟨_, _, _, _, binding, returned, _⟩ :=
    MixedBlockValidation.finish_success_plans hash scope receipts result finished
  simpa only [binding, returned] using checked

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {before : State}
  {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}

open Zcash.Pools.Sapling.Recovery (keyPrimitives Covers) in
/-- A V5/V6 source-bound receipt supplies the actual completion's Sapling
    outputs. `AcceptedBundle.fundingAt` consumes the selected ordinal using
    the existing remaining-obligation flow, including equal-valued duplicates. -/
theorem saplingSelected {v r} {p : SaplingPrimitives} {profile}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (checked : check result.checked.scope result.receipts profile = .ok ())
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (nonempty : (componentOf v).outputs ≠ []) (response : SaplingRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.saplingRecovery, Covers profile.sapling p t.calls) :
    SaplingRecovery.AcceptedBundle (keyPrimitives p) raw result v r ∧
      SaplingEntries p v result.prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery
        result.completion.recovered profile.sapling ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have shapes := composition.accepted.exactReceiptShapes
  have gate := (checkedPools shapes checked).1
  have ordinary := MixedBlockValidation.finish_sapling_recovery finished
  have foreign : (result.receipts.any fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) = false := by
    unfold SaplingRecovery.check at ordinary
    split at ordinary
    · contradiction
    · rename_i absent
      simpa using absent
  unfold SaplingRecovery.check at ordinary
  simp only [foreign, Bool.false_eq_true, ite_false, selected, ite_eq_right nonempty, response] at ordinary
  split at ordinary
  · next bound =>
    obtain ⟨enabled, version, branch, scheduled, boundJob, success, summary⟩ := bound
    have notEmpty : (componentOf v).outputs.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
    have rows : saplingRowsM silent r.job v result.prepared.block.rawSha256 0 (componentOf v).outputs
        r.saplingRecovery r.recoveredOutputs profile.sapling = .ok () := by
      change checkSaplingM silent ⟨result.commitments, result.checked.scope.selected, result.prepared⟩
        result.receipts profile = .ok () at gate
      simpa [checkSaplingM, foreign, selected, notEmpty, response, success, enabled, version, branch, scheduled,
        boundJob] using gate
    obtain ⟨count, outputCount, entries⟩ := saplingRows_exact covered rows
    rw [summary] at outputCount entries
    have head := SaplingRecovery.selected_iff.mp selected
    obtain ⟨tx, source, first, shape, original, same, index, within⟩ :=
      SaplingAuthorization.owner_from_outputs composition head nonempty
    obtain ⟨_, _, _, _, _, _, money, ⟨cb, cbHead, funding⟩, _⟩ := composition.original.2.2.2.2
    have sameTx : cb = tx := Option.some.inj (cbHead.symm.trans first)
    subst cb
    refine ⟨⟨head, same ▸ original.bytes, ⟨source, original, same, index, within⟩, enabled, version,
      branch, scheduled, response, SaplingRecovery.position shapes scheduled response, boundJob, success, summary,
      ⟨count, outputCount, ?_⟩, ?_, money, tx, first, shape, funding⟩, entries, composition, ledger⟩
    · intro i a found
      obtain ⟨t, o, n, trace, output, entry, _, _⟩ := entries found
      exact ⟨t, o, n, trace, output, by simpa only [Nat.zero_add] using entry⟩
    · intro i a found
      obtain ⟨t, o, n, trace, output, entry, plain, _⟩ := entries found
      exact ⟨t, o, n, trace, output, entry, plain⟩
  · contradiction

open Zcash.Pools.Sapling.Recovery (keyPrimitives KeyResidual) in
theorem saplingInstalled {v r} {p : SaplingPrimitives}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (checked : check result.checked.scope result.receipts = .ok ())
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (nonempty : (componentOf v).outputs ≠ []) (response : SaplingRecovery.responses result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, KeyResidual p.aead t.calls) :
    SaplingRecovery.AcceptedBundle (keyPrimitives p) raw result v r ∧
      SaplingEntries p v result.prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery
        result.completion.recovered ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after :=
  saplingSelected (p := p) (profile := {}) history observed checked selected nonempty response fun t h =>
    KeyResidual.covers (p := p) (residual t h)

open Zcash.Pools.Orchard.Recovery (keyPrimitives Covers) in
/-- Same V6 Action, complete SDK plaintext and installed Ironwood projection.
    No Ironwood-specific funding recipient policy is inferred or imposed. -/
theorem ironwoodSelected {v r} {p : IronwoodPrimitives} {profile}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (checked : check result.checked.scope result.receipts profile = .ok ())
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (covered : ∀ t ∈ r.ironwoodRecovery, Covers profile.ironwood p t.calls) :
    IronwoodRecovery.AcceptedBundle (keyPrimitives p) raw result v r ∧
      IronwoodEntries p v result.prepared.block.rawSha256 0 v.ironwood.actions r.ironwoodRecovery
        result.completion.ironwoodRecovered profile.ironwood ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have shapes := composition.accepted.exactReceiptShapes
  have gate := (checkedPools shapes checked).2
  have ordinary := MixedBlockValidation.finish_recovery finished
  have foreign : (result.receipts.any fun r => r.job.kind != .ironwoodCoinbaseRecovery && !r.ironwoodRecovery.isEmpty) = false := by
    unfold IronwoodRecovery.check at ordinary
    split at ordinary
    · contradiction
    · rename_i absent
      simpa using absent
  unfold IronwoodRecovery.check at ordinary
  simp only [foreign, Bool.false_eq_true, ite_false, selected, response] at ordinary
  split at ordinary
  · next bound =>
    obtain ⟨era, branch, scheduled, boundJob, success, summary⟩ := bound
    have rows : ironwoodRowsM silent r.job v result.prepared.block.rawSha256 0 v.ironwood.actions
        r.ironwoodRecovery r.recoveredOutputs profile.ironwood = .ok () := by
      change checkIronwoodM silent ⟨result.commitments, result.checked.scope.selected, result.prepared⟩
        result.receipts profile = .ok () at gate
      simpa [checkIronwoodM, foreign, selected, response, success, era, branch, scheduled, boundJob] using gate
    obtain ⟨count, outputCount, entries⟩ := ironwoodRows_exact covered rows
    rw [summary] at outputCount entries
    obtain ⟨head, nonempty⟩ := IronwoodRecovery.selected_some.mp selected
    obtain ⟨tx, bundle, source, _, first, component, shape, original, pool, ordinal, same, region, within, _⟩ :=
      IronwoodRecoveryOwnership.source_from_view composition head nonempty
    have bytes : v.bytes = raw := by
      simpa only [same, ActionAuthorization.TxView.bytes] using original.bytes
    refine ⟨⟨head, bytes, ⟨tx, bundle, first, component, shape⟩,
      ⟨source, original, pool, ordinal, same, region, within⟩, era, branch, scheduled, response,
      IronwoodRecoveryOwnership.selected_receipt_at shapes scheduled response, boundJob,
      success, summary, ⟨count, outputCount, ?_⟩, IronwoodRecoveryOwnership.observed_money_version observed⟩,
      entries, composition, ledger⟩
    intro i a found
    obtain ⟨t, o, n, trace, output, entry, _⟩ := entries found
    exact ⟨t, o, n, trace, output, by simpa only [Nat.zero_add] using entry⟩
  · contradiction

open Zcash.Pools.Orchard.Recovery (keyPrimitives KeyResidual) in
theorem ironwoodInstalled {v r} {p : IronwoodPrimitives}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (checked : check result.checked.scope result.receipts = .ok ())
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (residual : ∀ t ∈ r.ironwoodRecovery, KeyResidual p t.calls) :
    IronwoodRecovery.AcceptedBundle (keyPrimitives p) raw result v r ∧
      IronwoodEntries p v result.prepared.block.rawSha256 0 v.ironwood.actions r.ironwoodRecovery
        result.completion.ironwoodRecovered ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after :=
  ironwoodSelected (p := p) (profile := {}) history observed checked selected response fun t h => (residual t h).covers

end Zcash.Validation.Historical.RecoveryKeys

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.RecoveryKeys

/-- Cutting or switching a certified history preserves each retained edge's
    observed raw bytes, completion, parent and returned state. The local veto
    and residuals below are on that edge's own receipt, not the current tip. -/
theorem BranchHistory.saplingRecoveryKeys {sha hash sinsemilla pedersen path} {p : SaplingPrimitives}
    (history : BranchHistory sha hash sinsemilla pedersen path) {edge : Edge} (member : edge ∈ path.records)
    (checked : RecoveryKeys.check edge.result.checked.scope edge.result.receipts = .ok ())
    {v r} (selected : SaplingRecovery.selected edge.result.commitments.projection = some v)
    (nonempty : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (response : SaplingRecovery.responses edge.result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, Zcash.Pools.Sapling.Recovery.KeyResidual p.aead t.calls) :
    SaplingRecovery.AcceptedBundle (Zcash.Pools.Sapling.Recovery.keyPrimitives p) edge.source.raw edge.result v r := by
  induction history with
  | genesis => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact (saplingInstalled prior.mixed observed.sapling.observation checked selected nonempty response residual).1
    · exact ih earlier

theorem BranchHistory.ironwoodRecoveryKeys {sha hash sinsemilla pedersen path} {p : IronwoodPrimitives}
    (history : BranchHistory sha hash sinsemilla pedersen path) {edge : Edge} (member : edge ∈ path.records)
    (checked : RecoveryKeys.check edge.result.checked.scope edge.result.receipts = .ok ())
    {v r} (selected : IronwoodRecovery.selected edge.result.commitments.projection = some v)
    (response : IronwoodRecovery.responses edge.result.receipts = [r])
    (residual : ∀ t ∈ r.ironwoodRecovery, Zcash.Pools.Orchard.Recovery.KeyResidual p t.calls) :
    IronwoodRecovery.AcceptedBundle (Zcash.Pools.Orchard.Recovery.keyPrimitives p) edge.source.raw edge.result v r := by
  induction history with
  | genesis => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact (ironwoodInstalled prior.mixed observed.sapling.observation checked selected response residual).1
    · exact ih earlier

/-- Apply the concrete-key consumers to an actual edge in a successfully
    published replacement. Refusal remains atomic via the same controller. -/
theorem switch_recoveryKeys {interp : Interpreters} {checker : Checker Id} (sound : Refines interp checker)
    {c : Controller} {keys blocks} (history : Certified interp c.active)
    (success : (switchM checker c keys blocks).failure = none)
    {edge : Edge} (retained : edge ∈ (switchM checker c keys blocks).published.active.records)
    (checked : RecoveryKeys.check edge.result.checked.scope edge.result.receipts = .ok ()) :
    (∀ {v r} {p : SaplingPrimitives}, SaplingRecovery.selected edge.result.commitments.projection = some v →
      (SaplingAuthorization.componentOf v).outputs ≠ [] → SaplingRecovery.responses edge.result.receipts = [r] →
      (∀ t ∈ r.saplingRecovery, Zcash.Pools.Sapling.Recovery.KeyResidual p.aead t.calls) →
      SaplingRecovery.AcceptedBundle (Zcash.Pools.Sapling.Recovery.keyPrimitives p) edge.source.raw edge.result v r) ∧
    (∀ {v r} {p : IronwoodPrimitives}, IronwoodRecovery.selected edge.result.commitments.projection = some v →
      IronwoodRecovery.responses edge.result.receipts = [r] →
      (∀ t ∈ r.ironwoodRecovery, Zcash.Pools.Orchard.Recovery.KeyResidual p t.calls) →
      IronwoodRecovery.AcceptedBundle (Zcash.Pools.Orchard.Recovery.keyPrimitives p) edge.source.raw edge.result v r) := by
  have new := (switch_success sound history success).1
  exact ⟨fun selected nonempty response residual => new.saplingRecoveryKeys retained checked selected nonempty response residual,
    fun selected response residual => new.ironwoodRecoveryKeys retained checked selected response residual⟩

/-- Bridge the branch's terminal recovery veto to the pure checked transition.
    An arbitrary inspector does not imply the veto: the premise names the
    exact returned receipt vector, and normal exchange truth still applies. -/
theorem validateM_recoveryKeys {p : Interpreters} {backend : Backend Id} {c x} {ok : Checked c x}
    (success : validateM backend c x = .ok ok) {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨x.source.raw, 0, x.source.raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bounded : MixedBlockCommitments.Staged.ResourceBound plan)
    (st : ∀ req, Zcash.Primitives.Sha256.Batch.Truthful p.sha req (backend.sha req))
    (bt : ∀ req, Zcash.Primitives.Blake2b256.Batch.Truthful p.blake req (backend.blake req))
    (routes : ∀ scope, prepareM backend c x.source = .ok scope →
      let calls : Exchanges Id := backend.authorize scope x.receipts
      calls.blake = backend.blake ∧
      (∀ call req replies, calls.history call req = .ok replies →
        Zcash.Primitives.Blake2b256.Batch.Truthful p.blake [req] replies) ∧
      NoteTreeStaged.Truthful p.sinsemilla calls.note ∧ SaplingTreeStaged.Truthful p.pedersen calls.sapling)
    (postflight : ∀ scope, prepareM backend c x.source = .ok scope →
      RecoveryKeys.check scope ok.result.receipts = .ok ()) :
    Observed p.sha p.blake p.sinsemilla p.pedersen (recorded ok) ∧
      ∃ scope, prepareM backend c x.source = .ok scope ∧
        RecoveryKeys.finish p.blake p.sinsemilla p.pedersen scope
          (backend.authorize scope x.receipts).receipts = .ok ok.result := by
  obtain ⟨scope, ready, done⟩ := validateM_steps success
  obtain ⟨blake, history, note, sapling⟩ := routes scope ready
  have observed := staged_observed (p := p) success planned count bounded st bt routes
  dsimp only at done
  rw [blake] at done
  have finished := MixedBlockValidation.finishM_success_truthful p.blake backend.blake bt
    _ history _ note _ sapling _ _ _ _ _ done
  obtain ⟨_, _, _, _, _, returned, _⟩ := MixedBlockValidation.finish_success_plans p.blake scope _ ok.result finished
  have checked := postflight scope ready
  rw [returned] at checked
  exact ⟨observed, scope, ready, by simpa [RecoveryKeys.finish, checked, bind, Except.bind] using finished⟩

/-- A late key veto does not publish the private suffix. Its generation is
    retired, and a healthy retry checks and installs against the retained path. -/
theorem retry_after_key_veto {checker : Checker Id} {c : Controller} {keys blocks x}
    (failed : (switchM checker c keys blocks).failure ≠ none)
    {ok : Checked (switchM checker c keys blocks).published x}
    (healthy : checker (switchM checker c keys blocks).published x = .ok ok) :
    (switchM checker c keys blocks).published.active = c.active ∧
    c.generation < (switchM checker c keys blocks).published.generation ∧
    switchM checker (switchM checker c keys blocks).published [] [x] = ⟨install ok, none, 1⟩ := by
  obtain ⟨retained, retried⟩ := healthy_after_failure failed healthy
  exact ⟨retained, switch_fresh checker c keys blocks, retried⟩

end Zcash.Chain.Historical.Branch
