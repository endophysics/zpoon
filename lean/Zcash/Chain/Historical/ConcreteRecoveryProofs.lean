module

public import Zcash.Chain.Historical.SaplingRecoveryProofs
public import Zcash.Validation.Historical.ConcreteRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingRecovery

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open MixedBlockValidation (Accepted SaplingConcreteRows finishConcreteRecovery)
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf)

/-- On the same installed result, the source-bound historical funding
consequence and every selected Sapling output's concrete recovery relation
hold together. Hash-provider truth is not a premise. The historical source
composition and non-hash primitive meanings remain explicit. -/
theorem concrete_funding {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {v : TxView} {r : Receipt}
    {p : Recovery.Primitives} {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla}
    {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (finished : finishConcreteRecovery hash sinsemilla pedersen scope receipts = .ok result)
    (selected : selected scope.commitments.projection = some v)
    (response : responses receipts = [r])
    (nonempty : (componentOf v).outputs ≠ [])
    (truth : ∀ t ∈ r.saplingRecovery, Recovery.NonHashTruthful p t.calls) :
    SaplingConcreteRows p v (componentOf v).outputs r.saplingRecovery ∧
      r.recoveredOutputs = result.completion.recovered ∧
      ∃ tx, result.prepared.block.transactions.head? = some tx ∧
        SourceFundingSatisfied result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy tx result.completion.recovered := by
  have rows := MixedBlockValidation.finishConcreteRecovery_sapling finished selected response truth
  have pureFinish := (MixedBlockValidation.finishConcreteRecovery_checked finished).2
  obtain ⟨_, _, _, _, same, returned, _⟩ :=
    MixedBlockValidation.finish_success_plans hash scope receipts result pureFinish
  have selected' : SaplingRecovery.selected result.commitments.projection = some v := by
    simpa only [MixedBlockValidation.Accepted.commitments, same] using selected
  have response' : responses result.receipts = [r] := by simpa only [returned] using response
  have gate := MixedBlockValidation.finish_sapling_recovery pureFinish
  have summary : r.recoveredOutputs = result.completion.recovered := by
    simp only [SaplingRecovery.check, selected', ite_eq_right nonempty] at gate
    split at gate
    · contradiction
    · rw [response'] at gate
      simp only at gate
      split at gate
      · next bound => exact bound.2.2.2.2.2.2
      · contradiction
  obtain ⟨composition, _⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, _, _, ⟨cb, cbHead, funding⟩, _⟩ := composition.original.2.2.2.2
  exact ⟨rows, summary, cb, cbHead, funding⟩

end Zcash.Validation.Historical.SaplingRecovery
