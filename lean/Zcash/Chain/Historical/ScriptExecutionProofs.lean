module

public import Zcash.Chain.Historical.SigopsProofs
public import Zcash.Chain.Historical.BranchHistoryProofs
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptExecution

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Transparent.Script
open Zcash.Transaction.Transparent.Wire (InputView)
open MixedBlockValidation (Accepted)
open ScriptDigest (TxView)
open UtxoProvenance (MixedStepObservation MixedExecutionHistory)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {state : State} {raw : ByteArray} {receivedAt : Nat} {accepted : Accepted}
  {p : VM.Primitives} {ordinal i : Nat} {dto : Transaction} {tx : TxView} {wire : InputView}
  {view : Zcash.Transaction.Supported.View}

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
    t.version = version tx ∧ t.branch = tx.branch ∧ ∃ signing, t.inputs[i]? = some ⟨i,events,signing⟩
  success : InputSource hash p tx previous i wire coin events

/-- Applies to pure and staged acceptance. Neither a whole-Script predicate
nor the native count-valued interpretation is among the premises. -/
theorem accepted_input (observed : MixedStepObservation sha hash state raw receivedAt accepted)
    (invariant : StateInvariant state) (truth : Truthful p accepted.receipts)
    (positive : 0 < ordinal) (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some view)
    (found : view.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw receivedAt accepted ordinal dto
      (TxView.ofView accepted.prepared.era view) i wire previous coin events := by
  let tx := TxView.ofView accepted.prepared.era view
  obtain ⟨_, _, src⟩ := Sigops.accepted_source observed invariant
  obtain ⟨body, previous, row, before, after, amount, cb, actual, prepared, atRow, counted, resolution⟩ :=
    src.ordinary positive projected
  have same := Option.some.inj (actual.indexed.symm.trans original)
  subst body
  have supported : tx.supported = view := TxView.supported_ofView _ _
  have framed : tx.Wire := by unfold TxView.Wire; rw [supported]; exact actual.exact
  obtain ⟨header, tail, eq, _, _, rows⟩ := src.replies
  obtain ⟨r, mem, kind, index, coins, _⟩ := rows.receiptAt (List.mem_of_getElem? atRow)
  have member : r ∈ accepted.receipts := by rw [eq]; exact List.mem_cons_of_mem _ mem
  have location := index.trans counted.index
  have contextEq := coins.trans counted.context
  have choice : selected accepted.commitments.projection accepted.prepared r.job = some tx := by
    simp only [selected, kind, ite_true, location, original, Option.map_some, tx]
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  obtain ⟨t, coin, events, signing, trace, job, format, branch, agrees, allowed, atInput, execution⟩ :=
    input_source (MixedBlockValidation.finish_scripts finished) truth member choice
      (by rw [location]; exact positive) framed (by rw [supported]; exact found)
  rw [contextEq] at execution
  exact ⟨_, _, _, src.mixed, projected, by rw [TxView.supported_ofView]; exact actual, agrees,
    allowed, prepared, ⟨_, _, _, _, resolution⟩,
    ⟨r, member, t, kind, location, contextEq, trace, job, format, branch, signing, atInput⟩, execution⟩

/-- The initial-state premise is replaced by the observed history, including
actual earlier-in-block origins and historical transaction formats. -/
theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}
    (history : MixedExecutionHistory sha hash blocks state)
    (observed : MixedStepObservation sha hash state raw receivedAt accepted)
    (truth : Truthful p accepted.receipts) (positive : 0 < ordinal)
    (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some view)
    (found : view.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw receivedAt accepted ordinal dto
      (TxView.ofView accepted.prepared.era view) i wire previous coin events ∧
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
    ScriptDigest.DigestSpec hash p tx previous i trial digest ∧
      result = p.verify trial.candidate.key trial.der digest ∧
      match tx with
      | .sprout _ | .zip .. => VM.AttemptBefore trial digest result events
      | .v5 v => V5SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v5Occurrence events event v i)
          v (ScriptDigest.v5Request i trial)
      | .v6 _ => V6SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v6Occurrence events event raw ordinal i)
          raw ordinal (ScriptDigest.v6Request i event trial) := by
  have mem := List.mem_of_getElem? atEvent
  have bound := source.success.message _ _ _ mem
  refine ⟨bound, source.success.primitive _ mem, ?_⟩
  cases tx
  · exact VM.evaluation_trial_attempt source.success.evaluated mem
  · exact VM.evaluation_trial_attempt source.success.evaluated mem
  · exact ⟨rfl, bound.1, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩
  · exact ⟨rfl, bound.1, rfl, rfl, rfl, rfl, trial, digest, result, atEvent, rfl, rfl⟩

/-- Each verification is located inside the original phase, including a
redeem program obtained from the saved unlock stack. The site in the signing
context is this instruction's site, not a separately asserted scriptCode. -/
theorem AcceptedInput.instruction {previous coin events} {event : Nat} {trial : VM.Trial} {digest : ByteArray} {result : Bool}
    (source : AcceptedInput sha hash p state raw receivedAt accepted ordinal dto tx i wire previous coin events)
    (atEvent : events[event]? = some (.verify trial digest result)) :
    let ctx := context tx i wire
    let unlock := wire.scriptSig.extract tx.bytes
    VM.AttemptBefore trial digest result events ∧
    ScriptDigest.DigestSpec hash p tx previous i trial digest ∧
    ∃ (phase : VM.Phase) (code : ByteArray) (s : VM.State) (ins : Instruction),
      InstructionSpec code s.pc ins ∧ VM.Reached s ∧
      VM.TrialDemand ctx ⟨phase,code,ins.start,ins.opcode,s.ordinal⟩ trial ∧
      ((phase = .unlock ∧ code = unlock) ∨ (phase = .lock ∧ code = coin.scriptPubKey) ∨
       (phase = .redeem ∧ ∃ saved first, VM.ProgramRun ctx .unlock unlock [] first (.ok (code :: saved)))) := by
  have mem := List.mem_of_getElem? atEvent
  refine ⟨VM.evaluation_trial_attempt source.success.evaluated mem, (source.trial atEvent).1, ?_⟩
  rcases VM.evaluation_trial_location source.success.evaluated mem with h | h | ⟨redeem, saved, first, run, h⟩
  · obtain ⟨s, ins, frame, active, _, _, demand⟩ := VM.located_trial_demand h
    exact ⟨_, _, s, ins, frame, active, demand, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨s, ins, frame, active, _, _, demand⟩ := VM.located_trial_demand h
    exact ⟨_, _, s, ins, frame, active, demand, .inr (.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨s, ins, frame, active, _, _, demand⟩ := VM.located_trial_demand h
    exact ⟨_, _, s, ins, frame, active, demand, .inr (.inr ⟨rfl, saved, first, run⟩)⟩

open Zcash.Chain.Historical.Branch (Path Edge BranchHistory)

/-- A retained edge need not be the current tip. Recover the actual prefix
ending at its parent, not the current winner's UTXO table. -/
theorem retained_history {s q} {path : Path} {edge : Edge}
    (history : BranchHistory sha hash s q path) (member : edge ∈ path.records)
    (truth : Truthful p edge.result.receipts) (positive : 0 < ordinal)
    (projected : edge.result.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : edge.result.commitments.projection.view.transactions[ordinal]? = some view)
    (found : view.inputs[i]? = some wire) :
    ∃ blocks previous coin events,
      MixedExecutionHistory sha hash blocks edge.before ∧
      AcceptedInput sha hash p edge.before edge.source.raw edge.source.receivedAt edge.result ordinal dto
        (TxView.ofView edge.result.prepared.era view) i wire previous coin events ∧
      UtxoProvenance.HistoryDerivedContext sha hash (blocks.map UtxoProvenance.recordedBlock)
        edge.before edge.source.raw edge.result.commitments.projection.block
        edge.result.commitments.projection.view ordinal dto previous := by
  induction history with
  | genesis _ => simp at member
  | step prior observed ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · obtain ⟨previous, coin, events, success, context⟩ :=
        accepted_history prior.mixed observed.note.observation truth positive projected original found
      exact ⟨_, previous, coin, events, prior.mixed, success, context⟩
    · exact ih earlier

/-- The locally evaluated BLAKE step has the same input theorem, without
a BLAKE exchange hypothesis. SHA and ECDSA meanings remain explicit. -/
theorem concrete_input {blocks}
    (history : MixedExecutionHistory sha Blake2b256.Model.hash blocks state)
    (step : ConcreteBlake.Step sha state raw receivedAt accepted)
    (truth : Truthful p accepted.receipts) (positive : 0 < ordinal)
    (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some view)
    (found : view.inputs[i]? = some wire) :
    ∃ previous coin events,
      AcceptedInput sha Blake2b256.Model.hash p state raw receivedAt accepted ordinal dto
        (TxView.ofView accepted.prepared.era view) i wire previous coin events ∧
      UtxoProvenance.HistoryDerivedContext sha Blake2b256.Model.hash (blocks.map UtxoProvenance.recordedBlock)
        state raw accepted.commitments.projection.block accepted.commitments.projection.view ordinal dto previous :=
  accepted_history history step.mixed truth positive projected original found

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
