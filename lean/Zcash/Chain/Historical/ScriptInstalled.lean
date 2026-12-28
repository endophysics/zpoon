module

public import Zcash.Chain.Historical.ScriptLocalProofs
public import Zcash.Validation.Historical.ScriptEcdsaProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptLocal

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Transparent.Script
open Zcash.Transaction.Transparent.Wire (InputView)
open UtxoProvenance (MixedExecutionHistory HistoryDerivedContext recordedBlock)
open ScriptExecution (AcceptedInput)
open MixedBlockValidation (Accepted)

/-- The selected SHA/BLAKE replay uses the enriched receipts checked by the
staged finisher. In particular there is no independently supplied VM table. -/
theorem concrete_history {blocks state raw time result ordinal dto i wire}
    {view : Zcash.Transaction.Supported.View}
    (prior : MixedExecutionHistory Sha256.Model.hash Blake2b256.Model.hash blocks state)
    (installed : ConcreteSha.Installed state raw time result) (guarded : combined.check result.receipts = true)
    (ordinary : 0 < ordinal) (projected : result.commitments.projection.block.transactions[ordinal]? = some dto)
    (original : result.commitments.projection.view.transactions[ordinal]? = some view)
    (found : view.inputs[i]? = some wire) :
    ∃ previous coin events, AcceptedInput Sha256.Model.hash Blake2b256.Model.hash primitives state raw time result
      ordinal dto (ScriptDigest.TxView.ofView result.prepared.era view) i wire previous coin events ∧
      HistoryDerivedContext Sha256.Model.hash Blake2b256.Model.hash (blocks.map recordedBlock)
        state raw result.commitments.projection.block result.commitments.projection.view ordinal dto previous :=
  ScriptExecution.concrete_input prior installed.step (combined_truth guarded) ordinary projected original found

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {before : State} {raw : ByteArray}
  {time ordinal i n : Nat} {result : Accepted} {dto : Transaction} {tx : ScriptDigest.TxView} {wire : InputView}
  {previous : List Output} {coin : Output} {events : List VM.Event}

/-- One occurrence, including the negative trials which need not reject
this input. The right side uses the represented group, not native success. -/
theorem reached_verification (input : AcceptedInput sha hash primitives before raw time result ordinal dto tx i wire
      previous coin events) {trial : VM.Trial} {digest : ByteArray} {b : Bool}
    (atTrial : events[n]? = some (.verify trial digest b)) :
    ScriptDigest.DigestSpec hash primitives tx previous i trial digest ∧
      (b = true ↔ ScriptEcdsa.Valid trial.candidate.key trial.der digest) ∧
      (b = false ↔ ¬ ScriptEcdsa.Valid trial.candidate.key trial.der digest) := by
  have reached := input.trial atTrial
  exact ⟨reached.1, by rw [reached.2.1]; exact ScriptEcdsa.verify_iff,
    by rw [reached.2.1]; exact ScriptEcdsa.verify_false_iff⟩

theorem reached_hash (input : AcceptedInput sha hash primitives before raw time result ordinal dto tx i wire
      previous coin events) {site : VM.Site} {a : VM.Algorithm} {bytes output : ByteArray}
    (atHash : events[n]? = some (.hash site a bytes output)) : output = ScriptHashes.model a bytes := by
  have computed := input.success.primitive _ (List.mem_of_getElem? atHash)
  exact (eq_of_beq ((ScriptHashes.hash_event_meaning_iff _ _ _ _ _).mp computed)).trans
    (ScriptHashes.hash_eq_model a bytes)

end Zcash.Validation.Historical.ScriptLocal
