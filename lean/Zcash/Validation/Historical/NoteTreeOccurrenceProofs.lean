module

public import Zcash.Chain.Historical.PoolCompositionProofs
public import Zcash.Validation.Historical.NoteTreeReadbackProofs

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeOccurrences

open Zcash.Chain.Historical.PoolLedger

/-- Read the commitment at the Action's own ordinal in the prepared events.
The event and its complete transaction-role certificate are obtained together
from `eventsAt`; equal commitments in other transactions cannot supply them. -/
theorem fromOriginal_eventAt {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    {pool : Pool} {parentCount localIndex : Nat} {occurrence : Occurrence}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    (found : (fromOriginal pool parentCount result.commitments.projection)[localIndex]? = some occurrence) :
    ∃ (events : List PoolStateEffects.SourcePoolOccurrenceEvents)
      (event : PoolStateEffects.SourcePoolOccurrenceEvents),
      PoolStateEffects.SourcePoolEventReadback result.prepared events ∧
      events[occurrence.transactionIndex]? = some event ∧
      event.transactionIndex = occurrence.transactionIndex ∧
      (eventCommitments pool event)[occurrence.actionIndex]? = some occurrence.value := by
  obtain ⟨tail, action, site, _, _, _, value, _⟩ := fromOriginal_at found
  have ⟨_, _, selectedTx, _, _⟩ := site
  have lengths : result.commitments.projection.view.transactions.length =
      result.commitments.projection.block.transactions.length :=
    composition.original.1.commitments.projection.occurrence_lengths
  have within : occurrence.transactionIndex < result.commitments.projection.block.transactions.length :=
    lengths ▸ (List.getElem?_eq_some_iff.mp selectedTx).1
  obtain ⟨view, plan, events, atView, eqView, roles, readback, atEvent⟩ :=
    composition.eventsAt (List.getElem?_eq_getElem within)
  cases indexed : (PoolStateEffects.sourcePoolOccurrences occurrence.transactionIndex
      [result.commitments.projection.block.transactions[occurrence.transactionIndex]]).head? with
  | none => simp [PoolStateEffects.sourcePoolOccurrences] at indexed
  | some event =>
      have ordinal : event.transactionIndex = occurrence.transactionIndex := by
        simp [PoolStateEffects.sourcePoolOccurrences] at indexed
        rw [← indexed]
      refine ⟨events, event, readback, atEvent.trans indexed, ordinal, ?_⟩
      rw [value]
      exact site.event_at (eqView.symm ▸ atView) roles indexed

end Zcash.Validation.Historical.NoteTreeOccurrences
