module

public import Zcash.Chain.Historical.ScriptExecutionProofs

public section

namespace Downstream.ScriptExecution
open Zcash.Validation.Historical Zcash.Primitives Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical.ScriptExecution
open Zcash.Transaction.Transparent.Wire (InputView)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {p : VM.Primitives}
  {state : State} {raw : ByteArray} {time ordinal i : Nat} {accepted : MixedBlockValidation.Accepted}
  {dto : Transaction} {wire : InputView} {blocks : List CheckedHistory.AcceptedOccurrence}

/-- Read any actual verification on a V5 input, without postulating one on
programs which do not need a signature. The public key comes from the stack. -/
theorem v5 {view : Zcash.Transaction.V5.View}
    (history : UtxoProvenance.MixedExecutionHistory sha hash blocks state)
    (observation : UtxoProvenance.MixedStepObservation sha hash state raw time accepted)
    (truth : Truthful p accepted.receipts) (ordinary : 0 < ordinal)
    (tx : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some (.v5 view))
    (input : (ScriptDigest.TxView.v5 view).supported.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw time accepted ordinal dto (.v5 view) i wire previous coin events ∧
      ∀ (n : Nat) trial digest result, events[n]? = some (.verify trial digest result) →
        ScriptDigest.DigestSpec hash p (.v5 view) previous i trial digest ∧
        result = p.verify trial.candidate.key trial.der digest ∧
        V5SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v5Occurrence events n view i) view
          (ScriptDigest.v5Request i trial) := by
  obtain ⟨previous,coin,events,source,_⟩ :=
    accepted_history history observation truth ordinary tx original input
  exact ⟨_,_,_,source,fun _ _ _ _ found => source.trial found⟩

/-- V6 also binds the ordinal of the operation to the request identifier. -/
theorem v6 {view : Zcash.Transaction.V6.View}
    (history : UtxoProvenance.MixedExecutionHistory sha hash blocks state)
    (observation : UtxoProvenance.MixedStepObservation sha hash state raw time accepted)
    (truth : Truthful p accepted.receipts) (ordinary : 0 < ordinal)
    (tx : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some (.v6 view))
    (input : (ScriptDigest.TxView.v6 view).supported.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput sha hash p state raw time accepted ordinal dto (.v6 view) i wire previous coin events ∧
      ∀ (n : Nat) trial digest result, events[n]? = some (.verify trial digest result) →
        ScriptDigest.DigestSpec hash p (.v6 view) previous i trial digest ∧
        result = p.verify trial.candidate.key trial.der digest ∧
        V6SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v6Occurrence events n raw ordinal i)
          raw ordinal (ScriptDigest.v6Request i n trial) := by
  obtain ⟨previous,coin,events,source,_⟩ :=
    accepted_history history observation truth ordinary tx original input
  exact ⟨_,_,_,source,fun _ _ _ _ found => source.trial found⟩

private def afterHash : VM.Plan Unit → Option VM.Trial
  | .attempt _ (.verify trial _) => some trial
  | _ => none

/-- This selector takes only a primitive hash and the original program.
It does not inspect a transcript, a verification answer or a message. -/
def selectTrial (hash160 : ByteArray → ByteArray) : VM.Plan Unit → Option VM.Trial
  | .hash _ .hash160 key resume => afterHash (resume (hash160 key))
  | _ => none

private theorem next_trial {plan : VM.Plan Unit} {events}
    (run : VM.Runs plan events (.ok ())) (calls : (afterHash plan).isSome = true) :
    ∃ trial digest result, events[1]? = some (.verify trial digest result) := by
  cases plan with
  | attempt candidate next =>
    cases next <;> try contradiction
    cases run with
    | attempt tail => cases tail; exact ⟨_, _, _, rfl⟩
  | _ => contradiction

private theorem reached {plan : VM.Plan Unit} {events}
    (run : VM.Runs plan events (.ok ())) (meaning : ∀ e ∈ events, VM.Meaning p e)
    (calls : (selectTrial (fun key => (p.hash .hash160 key).val) plan).isSome = true) :
    ∃ trial digest result, events[2]? = some (.verify trial digest result) := by
  cases plan with
  | hash site algorithm key resume =>
    cases algorithm <;> try contradiction
    cases run with
    | hash _ tail =>
      have valid := meaning _ List.mem_cons_self
      simp only [VM.Meaning] at valid
      subst_vars
      exact next_trial tail calls
  | _ => contradiction

/-- The selected source scripts demand a check after HASH160. Acceptance
supplies the actual event, its digest association and its faithful request. -/
theorem selected_history {tx : ScriptDigest.TxView}
    (history : UtxoProvenance.MixedExecutionHistory sha hash blocks state)
    (observation : UtxoProvenance.MixedStepObservation sha hash state raw time accepted)
    (truth : Truthful p accepted.receipts) (ordinary : 0 < ordinal)
    (projected : accepted.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : accepted.commitments.projection.view.transactions[ordinal]? = some tx.supported)
    (chosen : ScriptDigest.TxView.ofView accepted.prepared.era tx.supported = tx)
    (input : tx.supported.inputs[i]? = some wire)
    (calls : ∀ previous coin, accepted.prepared.scriptContexts[ordinal]? = some previous →
      previous[i]? = some coin →
      (selectTrial (fun key => (p.hash .hash160 key).val) (program tx i wire coin)).isSome = true) :
    ∃ previous coin events trial digest result,
      AcceptedInput sha hash p state raw time accepted ordinal dto tx i wire previous coin events ∧
      events[2]? = some (.verify trial digest result) ∧
      ScriptDigest.DigestSpec hash p tx previous i trial digest ∧
      result = p.verify trial.candidate.key trial.der digest ∧
      match tx with
      | .sprout _ | .zip .. => VM.AttemptBefore trial digest result events
      | .v5 v => V5SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v5Occurrence events 2 v i)
          v (ScriptDigest.v5Request i trial)
      | .v6 _ => V6SignatureDigest.FaithfulTransparentRequest (ScriptDigest.v6Occurrence events 2 raw ordinal i)
          raw ordinal (ScriptDigest.v6Request i 2 trial) := by
  obtain ⟨previous, coin, events, source, _⟩ :=
    accepted_history history observation truth ordinary projected original input
  rw [chosen] at source
  have run : VM.Runs (program tx i wire coin) events (.ok ()) :=
    (VM.execute_iff _ _ _ _ _).mpr source.success.evaluated
  obtain ⟨trial, digest, result, found⟩ :=
    reached run source.success.primitive (calls previous coin source.prepared source.success.spent)
  refine ⟨previous, coin, events, trial, digest, result, source, found, ?_⟩
  have faithful := source.trial found
  cases tx <;> exact faithful

 
end Downstream.ScriptExecution
