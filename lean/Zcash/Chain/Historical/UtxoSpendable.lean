module

public import Zcash.Chain.Historical.UtxoBytesProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Network.Historical (Consensus)
open Zcash.Primitives.Historical (Block HistoricalPrimitives)

/-- A retained segment may inherit coins at its cut. A later live coin is
otherwise an admitted output of an actual transaction in that segment. -/
theorem spendable_live {consensus : Consensus} {height : Nat} {initial final : Trace}
    {blocks : List RecordedBlock} (segment : HistorySegment consensus height initial blocks final)
    (cut : ∀ origin, Live initial origin → SourceSpendable origin.coin.output) :
    ∀ origin, Live final origin → SourceSpendable origin.coin.output := by
  induction segment with
  | empty => exact cut
  | cons _ first _ ih =>
    apply ih
    intro origin live
    obtain old | ⟨_, _, _, made⟩ := first.live_origin live
    · exact cut _ old
    · exact made.fields.2.1

/-- No imported coin-size hypothesis at a genesis-derived parent. -/
theorem spendable_live_of_empty {consensus : Consensus} {blocks : List RecordedBlock} {events : Trace}
    (history : HistoryTrace consensus blocks events) :
    ∀ origin, Live events origin → SourceSpendable origin.coin.output :=
  spendable_live history (by intro _ live; cases live)

/-- The selected history and actual candidate preparation share the same
trace. No bound on a caller-supplied list of previous scripts is required. -/
theorem checked_prepared_spendable {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {parent : State} {block : Block} {receivedAt : Nat} {prepared : Prepared}
    (history : CheckedHistory.ExecutionHistory hash primitives blocks parent)
    (preparedOk : prepareBlock parent block receivedAt = .ok prepared) :
    ∃ initial, PreparedTrace initial parent block prepared ∧
      ∀ origin, Live initial origin → SourceSpendable origin.coin.output := by
  obtain ⟨initial, recorded, inventory⟩ := (checked_history_inventory history).1
  have invariant := (checked_history_projected history).2.1
  exact ⟨initial, (prepare_history_trace invariant inventory preparedOk).1, spendable_live_of_empty recorded⟩

end Zcash.Validation.Historical.UtxoProvenance
