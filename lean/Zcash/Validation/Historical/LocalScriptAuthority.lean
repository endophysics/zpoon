module

public import Zcash.Validation.Historical.LocalScriptProofs
public import Zcash.Validation.Historical.StateInvariant
public import Zcash.Pools.Transparent.Script.VM.SigningAuthority

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Primitives.Blake2b256 (Digest)
open ScriptDigest (TxView)

variable {hash : Zcash.Primitives.Blake2b256.Interpretation} {scope : MixedBlockValidation.Prepared}

/-- The gate depends on the original transaction layout, not on the activation
alone (V4 can be in an NU5 block). -/
theorem modern_iff_version (tx : TxView) : tx.policy = .modern ↔ 5 ≤ version tx := by
  cases tx with
  | sprout v => cases v <;> simp [TxView.policy, version]
  | zip v _ => cases v <;> simp [TxView.policy, version]
  | v5 _ | v6 _ => simp [TxView.policy, version]

/-- The context of the comparator's callback checks at this reached attempt.
Output count is from the original transaction; index is the resolved spend's
ordinal, not the ordinal of the signature or key on the stack. -/
abbrev SubstitutedDemand (tx : TxView) (i : Nat) (candidate : VM.Candidate) : Prop :=
  VM.ComparatorSubstitutes (version tx) (VM.makeTrial candidate).tag i tx.supported.outputs.length

/-- No reached ECDSA event, including one in a rejected input's prefix,
can be an event on the dummy-message domain. The demand proof fixes the
actual suffix of the actual selected stack operand. -/
theorem evaluation_verifies_without_substitute {coin : Output}
    (run : VM.Evaluation (context tx i wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) (reached : VM.Event.verify trial digest valid ∈ events) :
    ¬ SubstitutedDemand tx i trial.candidate := by
  intro substitute
  have modern : (context tx i wire).policy = .modern := (modern_iff_version tx).mpr substitute.1
  have available {phase program} (located : VM.LocatedDemand (context tx i wire) phase program trial digest valid) :
      VM.modernDigestFailure (VM.makeTrial trial.candidate).tag i tx.supported.outputs.length = none := by
    obtain ⟨_, _, _, _, _, _, demand⟩ := VM.located_trial_demand located
    have allowed := VM.modern_digest_available modern demand
    rwa [demand.2.1] at allowed
  have checked := VM.evaluation_trial_location run reached
  have allowed := match checked with
    | .inl unlock => available unlock
    | .inr (.inl lock) => available lock
    | .inr (.inr ⟨_, _, _, _, redeem⟩) => available redeem
  exact (VM.comparator_substitutes_iff substitute.1).mp substitute allowed

/-- Success of the original input excludes the dummy-message domain for every
reached attempt past encoding checks. Unexecuted branches and earlier operand
failures are not subject to this demand rule. -/
theorem InputSource.no_substitute (source : InputSource hash p tx previous i wire coin events)
    (preflight : VM.DigestCandidate candidate) (reached : VM.Event.attempt candidate ∈ events) :
    ¬ SubstitutedDemand tx i candidate := by
  intro substitute
  have modern := (modern_iff_version tx).mpr substitute.1
  have prohibited := (VM.comparator_substitutes_iff substitute.1).mp substitute
  cases failure : VM.modernDigestFailure (VM.makeTrial candidate).tag i tx.supported.outputs.length with
  | none => exact prohibited failure
  | some cause =>
    have impossible := VM.evaluation_prohibited (show (context tx i wire).policy = .modern from modern)
      preflight (show VM.modernDigestFailure _ (context tx i wire).inputIndex
        (context tx i wire).outputCount = some cause from failure) source.evaluated reached
    contradiction

/-- On the separating domain the trace ends with a consensus Script error,
not a digest, an ECDSA result, or a later false-stack error. -/
theorem FailedInputSource.prohibited_cause
    (source : FailedInputSource hash p tx previous i wire coin events cause)
    (preflight : VM.DigestCandidate candidate) (reached : VM.Event.attempt candidate ∈ events)
    (substitute : SubstitutedDemand tx i candidate) :
    VM.modernDigestFailure (VM.makeTrial candidate).tag i tx.supported.outputs.length = some cause := by
  have modern := (modern_iff_version tx).mpr substitute.1
  have prohibited := (VM.comparator_substitutes_iff substitute.1).mp substitute
  cases failure : VM.modernDigestFailure (VM.makeTrial candidate).tag i tx.supported.outputs.length with
  | none => exact (prohibited failure).elim
  | some expected =>
    have terminal := VM.evaluation_prohibited (show (context tx i wire).policy = .modern from modern)
      preflight (show VM.modernDigestFailure _ (context tx i wire).inputIndex
        (context tx i wire).outputCount = some expected from failure) source.evaluated reached
    cases terminal
    rfl

/-- The NU5 epoch is taken from the validated containing block's deployment,
via the independent era selector. No signing-branch value is a caller premise. -/
theorem prepared_nu5 (prepared : MixedBlockValidation.PreparedSource sha hash state cursor receivedAt scope)
    (atNu5 : sourceEraAt state.profile.consensus (state.height + 1) = some .nu5) :
    scope.prepared.era = .nu5 := by
  have same := prepared.binding.2.2.1
  rw [eraAt_matches_source, atNu5] at same
  exact same

/-- ZIP 252's word is the contextual value; ZIP 243's raw digest API does not
need to test that word against a deployed epoch. -/
theorem nu5_branch_word : branchId .nu5 = 0xc2d6d0b4 := rfl

/-- At the specific verified event, ZIP 243 reads the site's scriptCode, the
resolved output's value, and the reached operand's raw suffix. -/
theorem InputSource.nu5_v4_digest {v : Zcash.Transaction.V4.View} {j : Nat}
    (source : InputSource hash p (.zip (.v4 v) 0xc2d6d0b4) previous i wire coin events)
    (atTrial : events[j]? = some (VM.Event.verify trial digest valid)) :
    ∃ d : Digest, d.val = digest ∧
      V4.DigestSpec hash v
        ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
      valid = p.verify trial.candidate.key trial.der digest := by
  have reached := List.mem_of_getElem? atTrial
  obtain ⟨_, resolved, d, atCoin, same, reads⟩ := source.message _ _ _ reached
  have exactCoin := Option.some.inj (atCoin.symm.trans source.spent)
  subst resolved
  exact ⟨d, same, reads, source.primitive _ reached⟩

theorem raw_v4_all_branch_words (view : Zcash.Transaction.V4.View) (ctx : Context)
    (valid : V4.ContextValid view ctx) (branch : UInt32) :
    ∃ planned, ScriptZip.plan (.v4 view) { ctx with branchId := branch } = .ok planned :=
  (ScriptZip.plan_context_iff _ _).mpr valid

/-- The original V4 view supplies the ZIP 243 layout, while the containing
block supplies the branch; the outpoint resolution supplies the value and
the reached operand supplies the exact scriptCode and raw suffix. -/
theorem nu5_v4_plan {v : Zcash.Transaction.V4.View}
    (era : scope.prepared.era = .nu5)
    (site : LocalScript.Site scope job tx coins)
    (original : scope.commitments.projection.view.transactions[job.txIndex]? = some (.v4 v))
    (resolved : job.previousOutputs[i]? = some coin)
    (suffix : trial.candidate.operand = trial.der.push trial.tag) :
    ScriptDigest.plan tx job.previousOutputs i trial = .ok (.zip (.v4 v)
      ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩) := by
  have choice := site.selected
  simp [selected, site.kind, original, TxView.ofView, era, nu5_branch_word] at choice
  subst tx
  simp [ScriptDigest.plan, suffix, resolved, ScriptDigest.target]

/-- V5 does carry a branch word. For Script admission the independently
selected NU5 epoch and the serialized branch must agree. -/
theorem nu5_v5_contextual_branch {v : Zcash.Transaction.V5.View}
    (era : scope.prepared.era = .nu5) (allowed : admitted scope.prepared (.v5 v) = true) :
    v.branchId.toNat = 0xc2d6d0b4 := by
  simp only [admitted, admittedAt, Bool.and_eq_true, beq_iff_eq, TxView.branch, era, nu5_branch_word] at allowed
  exact allowed.1

end Zcash.Validation.Historical.ScriptExecution

namespace Zcash.Validation.Historical.LocalScript

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical

variable {hash : Zcash.Primitives.Blake2b256.Interpretation}

/-- The actual rejected row's wire view and resolved output come from the
original preparation, including the parent table and the earlier block
prefix. On the comparator's substitute domain, the VM stops with the source
failure instead of verifying a substitute digest. -/
theorem produce_prohibited_cause
    (prepared : MixedBlockValidation.PreparedSource sha hash state cursor receivedAt scope)
    (prior : StateInvariant state)
    (preparation : prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (ran : produce scope job = .error (.script txIndex cause row))
    (preflight : VM.DigestCandidate candidate) (reached : VM.Event.attempt candidate ∈ row.events) :
    ∃ tx coins wire coin transaction before after spent total spentCoinbase,
      Site scope job tx coins ∧ tx.Wire ∧ txIndex = job.txIndex ∧
      scope.commitments.projection.block.transactions[job.txIndex]? = some transaction ∧
      V5SignatureDigest.PreparedContextAt state scope.commitments.projection.block scope.prepared
        job.txIndex transaction before after job.previousOutputs ∧
      SourceResolvedInputs state.profile.consensus (state.height + 1) before.utxos transaction.inputs
        spent job.previousOutputs total spentCoinbase ∧
      ScriptExecution.FailedInputSource blake primitives tx job.previousOutputs row.index wire coin row.events cause ∧
      (ScriptExecution.SubstitutedDemand tx row.index candidate →
        VM.modernDigestFailure (VM.makeTrial candidate).tag row.index tx.supported.outputs.length = some cause) := by
  obtain ⟨tx, coins, wire, coin, site, index, input, _⟩ := produce_script_error prepared ran
  have fold := (prepareBlock_success_foldInvariant _ _ _ _ prior preparation).1
  have ordinary : 0 < job.txIndex := by
    apply Nat.pos_of_ne_zero
    intro zero
    have atCoinbase := site.coinsAt
    rw [zero, V5SignatureDigest.sourcePreparedFold_coinbase_context fold] at atCoinbase
    have empty := site.previous.trans (Option.some.inj atCoinbase.symm)
    have spent := input.spent
    simp [empty] at spent
  obtain ⟨transaction, projected⟩ := prepared.commitments.projection.transaction_at site.occurrence
  obtain ⟨before, after, spent, previous, total, spentCoinbase, context, resolved⟩ :=
    V5SignatureDigest.preparedContextAt_of_fold fold ordinary projected
  have atContext : scope.prepared.scriptContexts[job.txIndex]? = some previous := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found⟩ := context
    exact found.2
  have exactPrevious := site.previous.trans (Option.some.inj (site.coinsAt.symm.trans atContext))
  exact ⟨tx, coins, wire, coin, transaction, before, after, spent, total, spentCoinbase,
    site, (site.wire prepared).1, index, projected,
    by simpa only [exactPrevious] using context, by simpa only [exactPrevious] using resolved,
    input, input.prohibited_cause preflight reached⟩

end Zcash.Validation.Historical.LocalScript
