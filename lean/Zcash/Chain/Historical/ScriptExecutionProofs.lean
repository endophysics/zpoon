module

public import Zcash.Chain.Historical.SigopsProofs
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Transparent.Script
open Zcash.Transaction.Transparent.Wire (InputView)
open MixedBlockValidation (Accepted)
open ActionAuthorization (TxView)
open UtxoProvenance (MixedStepObservation MixedExecutionHistory)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {state : State} {raw : ByteArray} {receivedAt : Nat} {accepted : Accepted}
  {p : VM.Primitives} {ordinal i : Nat} {dto : Transaction} {tx : TxView} {wire : InputView}

/-- The selected input retains *the same* accepted block bytes, actual
resolution, parent-selected policy, receipt location and VM transcript. -/
structure AcceptedInput (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (p : VM.Primitives) (state : State) (raw : ByteArray) (receivedAt : Nat) (accepted : Accepted)
    (ordinal : Nat) (dto : Transaction) (tx : TxView) (i : Nat) (wire : InputView)
    (previous : List Output) (coin : Output) (events : List VM.Event) : Prop where
  mixed : MixedBlockValidation.Source sha hash state ⟨raw,0,raw.size⟩ receivedAt accepted
  projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto
  original : UtxoProvenance.OriginalTransaction sha hash raw accepted.commitments.projection.view ordinal tx.supported dto
  branch : tx.branch = Zcash.Upgrades.Historical.branchId accepted.prepared.era
  allowed : admitted accepted.prepared tx = true
  prepared : accepted.prepared.scriptContexts[ordinal]? = some previous
  resolved : ∃ before after amount cb, SourceResolvedInputs state.profile.consensus (state.height + 1)
    before dto.inputs after previous amount cb
  receipt : ∃ r ∈ accepted.receipts, ∃ t, r.job.kind = .scripts ∧ r.job.txIndex = ordinal ∧
    r.job.previousOutputs = previous ∧ r.scriptExecution = some t ∧ t.job = r.job ∧
    t.version = version tx ∧ t.branch = tx.branch ∧ t.inputs[i]? = some (i,events)
  success : InputSource hash p tx previous i wire coin events

/-- Applies to pure and staged acceptance. Neither a whole-Script predicate
nor the native count-valued interpretation is among the premises. -/
theorem accepted_input (observed : MixedStepObservation sha hash state raw receivedAt accepted)
    (invariant : StateInvariant state) (truth : Truthful p accepted.receipts)
    (positive : 0 < ordinal) (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some tx.supported)
    (found : tx.supported.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw receivedAt accepted ordinal dto tx i wire previous coin events := by
  obtain ⟨_, _, src⟩ := Sigops.accepted_source observed invariant
  obtain ⟨view, previous, row, before, after, amount, cb, actual, prepared, atRow, counted, resolution⟩ :=
    src.ordinary positive projected
  have same := Option.some.inj (actual.indexed.symm.trans original)
  subst view
  have framed : tx.Wire := by cases tx <;> exact actual.exact
  obtain ⟨header, tail, eq, _, _, rows⟩ := src.replies
  obtain ⟨r, mem, kind, index, coins, _⟩ := rows.receiptAt (List.mem_of_getElem? atRow)
  have member : r ∈ accepted.receipts := by rw [eq]; exact List.mem_cons_of_mem _ mem
  have location := index.trans counted.index
  have contextEq := coins.trans counted.context
  have choice : selected accepted.commitments.projection r.job = some tx := by
    simp only [selected, kind, ite_true, location, original, Option.bind_some]
    cases tx <;> rfl
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  obtain ⟨t, coin, events, trace, job, format, branch, agrees, allowed, atInput, execution⟩ :=
    input_source (MixedBlockValidation.finish_scripts finished) truth member choice
      (by rw [location]; exact positive) framed found
  rw [contextEq] at execution
  exact ⟨_, _, _, src.mixed, projected, actual, agrees, allowed, prepared, ⟨_, _, _, _, resolution⟩,
    ⟨r, member, t, kind, location, contextEq, trace, job, format, branch, atInput⟩, execution⟩

/-- The initial-state premise is replaced by the observed history, including
actual earlier-in-block origins and historical transaction formats. -/
theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}
    (history : MixedExecutionHistory sha hash blocks state)
    (observed : MixedStepObservation sha hash state raw receivedAt accepted)
    (truth : Truthful p accepted.receipts) (positive : 0 < ordinal)
    (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some tx.supported)
    (found : tx.supported.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw receivedAt accepted ordinal dto tx i wire previous coin events ∧
      UtxoProvenance.HistoryDerivedContext sha hash (blocks.map UtxoProvenance.recordedBlock)
        state raw accepted.commitments.projection.block accepted.commitments.projection.view ordinal dto previous := by
  obtain ⟨_, _, linked⟩ := Sigops.accepted_history history observed
  obtain ⟨previous, coin, events, success⟩ :=
    accepted_input observed (UtxoProvenance.mixed_history_certified_parent history).invariant truth
      positive projected original found
  exact ⟨previous,coin,events,success,linked ordinal dto previous projected success.prepared⟩

/-- An operation result is not required to be true. It must, however, be
consumed at this precise occurrence, and use its own DER, public key and tag. -/
theorem AcceptedInput.trial {previous coin events} {event : Nat} {trial : VM.Trial} {digest : ByteArray} {result : Bool}
    (source : AcceptedInput sha hash p state raw receivedAt accepted ordinal dto tx i wire previous coin events)
    (atEvent : events[event]? = some (.verify trial digest result)) :
    ScriptDigest.DigestSpec hash tx previous i trial digest ∧
      result = p.verify trial.candidate.key trial.der digest ∧
      match tx with
      | .v5 v => V5SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v5Occurrence events event v i)
          v (ScriptDigest.v5Request i trial)
      | .v6 _ => V6SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v6Occurrence events event raw ordinal i)
          raw ordinal (ScriptDigest.v6Request i event trial) := by
  have mem := List.mem_of_getElem? atEvent
  have bound := source.success.message _ _ _ mem
  refine ⟨bound, source.success.primitive _ mem, ?_⟩
  cases tx
  · exact ⟨rfl, bound.1, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩
  · exact ⟨rfl, bound.1, rfl, rfl, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

theorem rejection_retains {scope : MixedBlockValidation.Prepared} {receipts e} (prior : State) (hash : Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (rejected : check hash scope.commitments.projection scope.prepared receipts = .error e) :
    MixedBlockValidation.publishState prior (MixedBlockValidation.finish hash sinsemilla pedersen scope receipts) = prior := by
  cases done : MixedBlockValidation.finish hash sinsemilla pedersen scope receipts with
  | error => rfl
  | ok result =>
    obtain ⟨_, _, _, _, same, returned, _⟩ := MixedBlockValidation.finish_success_plans hash scope receipts result done
    have checked := MixedBlockValidation.finish_scripts done
    simp only [Accepted.commitments, Accepted.prepared, same, returned, rejected] at checked
    contradiction

end Zcash.Validation.Historical.ScriptExecution
