module

public import Zcash.Chain.Historical.ScriptInstalled
public import Zcash.Chain.Historical.LocalState
public import Zcash.Validation.Historical.LocalScriptAuthority

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Upgrades.Historical Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Transaction.SignatureDigest
open Zcash.Primitives.Blake2b256 (Digest)

variable {hash : Zcash.Primitives.Blake2b256.Interpretation} {state : State}
  {events : List VM.Event}

/-- The selected word reaches the actual ZIP 243 digest used by the VM,
including the original V4 overlap. This is a readback from an accepted
input, not a theorem about a caller-supplied branch word or Script verdict. -/
theorem AcceptedInput.nu5_v4_digest {accepted : MixedBlockValidation.Accepted}
    {v : Zcash.Transaction.V4.View} {n : Nat} {trial : VM.Trial} {digest : ByteArray} {valid : Bool}
    (source : AcceptedInput sha hash p state raw receivedAt accepted ordinal dto
      (ScriptDigest.TxView.ofView accepted.prepared.era (.v4 v)) i wire previous coin events)
    (atNu5 : sourceEraAt state.profile.consensus (state.height + 1) = some .nu5)
    (atTrial : events[n]? = some (VM.Event.verify trial digest valid)) :
    ∃ d : Digest, d.val = digest ∧
      V4.DigestSpec hash v
        ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
      valid = p.verify trial.candidate.key trial.der digest := by
  have era : accepted.prepared.era = .nu5 := prepared_nu5 source.mixed.1 atNu5
  have input := source.success
  rw [era, ScriptDigest.TxView.ofView, nu5_branch_word] at input
  exact input.nu5_v4_digest atTrial

end Zcash.Validation.Historical.ScriptExecution

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Upgrades.Historical Zcash.Pools.Transparent.Script
open Zcash.Transaction.SignatureDigest Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Digest)
open UtxoProvenance (MixedExecutionHistory HistoryDerivedContext recordedBlock)

variable {p : Interpreters} {vm : VM.Primitives}

/-- Recover the authorities from an original, resolved V4 occurrence on a
retained edge. `published_input` establishes this premise for a successful
replacement, including the fresh selected suffix. No policy is inherited
from a discarded branch. -/
theorem ScriptOccurrence.nu5_v4_digest {e : Edge} {v : Zcash.Transaction.V4.View}
    (occurrence : ScriptOccurrence p e vm n dto (.v4 v) i wire)
    (atNu5 : sourceEraAt e.before.profile.consensus (e.before.height + 1) = some .nu5) :
    ∃ blocks previous coin events, MixedExecutionHistory p.sha p.blake blocks e.before ∧
      ScriptExecution.AcceptedInput p.sha p.blake vm e.before e.source.raw e.source.receivedAt e.result n dto
        (ScriptDigest.TxView.ofView e.result.prepared.era (.v4 v)) i wire previous coin events ∧
      HistoryDerivedContext p.sha p.blake (blocks.map recordedBlock) e.before e.source.raw
        e.result.commitments.projection.block e.result.commitments.projection.view n dto previous ∧
      ∀ (j : Nat) (trial : VM.Trial) digest valid,
        events[j]? = some (VM.Event.verify trial digest valid) →
        ∃ d : Digest, d.val = digest ∧
          V4.DigestSpec p.blake v
            ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
          valid = vm.verify trial.candidate.key trial.der digest := by
  obtain ⟨blocks, previous, coin, events, history, source, resolved⟩ := occurrence
  exact ⟨blocks, previous, coin, events, history, source, resolved,
    fun _ _ _ _ atTrial => source.nu5_v4_digest atNu5 atTrial⟩

/-- Read ZIP 243 authority at a verification returned by the locally selected
Script job. The receipt position is in the actual authorization schedule,
including a filtered schedule, and the spent output is derived from the
successful preparation of this edge's original block at its retained parent. -/
theorem LocalStateObserved.nu5_v4_digest {state authorization edge} {slot i j : Nat} {job : Job}
    {v : Zcash.Transaction.V4.View} {wire : Zcash.Transaction.Transparent.Wire.InputView}
    {transcript : ScriptTranscript} {row : ScriptInput} {trial : VM.Trial} {digest : ByteArray} {valid : Bool}
    (observed : LocalStateObserved p state authorization edge) (prior : StateInvariant edge.before)
    (atNu5 : sourceEraAt edge.before.profile.consensus (edge.before.height + 1) = some .nu5)
    (scheduled : (authorization.jobs edge.result.checked.scope)[slot]? = some job)
    (selected : state.owner job.kind = .scripts)
    (original : edge.result.commitments.projection.view.transactions[job.txIndex]? = some (.v4 v))
    (found : (Zcash.Transaction.Supported.View.v4 v).inputs[i]? = some wire)
    (returned : (edge.result.receipts[slot]?.bind Receipt.scriptExecution) = some transcript)
    (atInput : transcript.inputs[i]? = some row)
    (atTrial : row.events[j]? = some (VM.Event.verify trial digest valid)) :
    ∃ (coin : Output) (transaction : Transaction) (before after : Fold) (spent : UtxoTable)
        (total : Int) (spentCoinbase : Bool) (d : Digest),
      row.index = i ∧
      ScriptExecution.InputSource LocalScript.blake LocalScript.primitives (.zip (.v4 v) 0xc2d6d0b4)
        job.previousOutputs i wire coin row.events ∧
      edge.result.commitments.projection.block.transactions[job.txIndex]? = some transaction ∧
      V5SignatureDigest.PreparedContextAt edge.before edge.result.commitments.projection.block edge.result.prepared
        job.txIndex transaction before after job.previousOutputs ∧
      SourceResolvedInputs edge.before.profile.consensus (edge.before.height + 1) before.utxos transaction.inputs
        spent job.previousOutputs total spentCoinbase ∧
      d.val = digest ∧
      V4.DigestSpec LocalScript.blake v
        ⟨0xc2d6d0b4, UInt32.ofNat trial.tag.toNat, .transparent i trial.candidate.site.program coin.value⟩ d ∧
      valid = LocalScript.primitives.verify trial.candidate.key trial.der digest := by
  obtain ⟨w, source, receiptAt⟩ := observed.scriptsAt scheduled selected
  rw [receiptAt, Option.bind_some, LocalScript.Witness.receipt_execution] at returned
  have sameTranscript := Option.some.inj returned
  subst transcript
  have ordinary : 0 < job.txIndex := by
    apply Nat.pos_of_ne_zero
    intro zero
    have empty := (source.coinbase zero).1
    simp [empty] at atInput
  have prepared := observed.original
  have era : edge.result.prepared.era = .nu5 := ScriptExecution.prepared_nu5 prepared atNu5
  have preparation : prepareBlock edge.before edge.result.commitments.projection.block edge.source.receivedAt =
      .ok edge.result.prepared := by
    obtain ⟨_, _, _, actual, done, _⟩ := observed
    simpa only [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared,
      done.scope_eq] using actual
  have fold := (prepareBlock_success_foldInvariant _ _ _ _ prior preparation).1
  obtain ⟨transaction, before, after, spent, total, spentCoinbase, projected, context, resolved⟩ :=
    source.resolved prepared fold ordinary
  have siteExists := source
  obtain ⟨tx, coins, _, site, _, _⟩ := siteExists
  have choice : ScriptExecution.selected edge.result.commitments.projection edge.result.prepared job =
      some (.zip (.v4 v) 0xc2d6d0b4) := by
    simp [ScriptExecution.selected, site.kind, original, ScriptDigest.TxView.ofView, era, ScriptExecution.nu5_branch_word]
  have sameTx := Option.some.inj (site.selected.symm.trans choice)
  have framed : (ScriptDigest.TxView.zip (.v4 v) 0xc2d6d0b4).Wire :=
    sameTx ▸ (site.wire prepared).1
  obtain ⟨coin, events, signing, inputAt, input⟩ := source.input_source choice ordinary framed found
  have sameRow := Option.some.inj (atInput.symm.trans inputAt)
  subst row
  obtain ⟨d, exactDigest, signingSpec, verified⟩ := input.nu5_v4_digest atTrial
  exact ⟨coin, transaction, before, after, spent, total, spentCoinbase, d, rfl, input,
    projected, context, resolved, exactDigest, signingSpec, verified⟩

end Zcash.Chain.Historical.Branch
