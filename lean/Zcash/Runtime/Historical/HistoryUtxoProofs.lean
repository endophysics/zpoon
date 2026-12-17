module

public import Zcash.Runtime.Historical.History
public import Zcash.Chain.Historical.UtxoProvenanceProofs

public section

namespace Zcash.Runtime.Historical.History

open Zcash.Primitives.Historical (Block HistoricalPrimitives Receipt FaithfulBlockProjection)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance

/-- The actual publication branch keeps the parent and its exact inventory on
failure. Receipt-coverage failure retains only the original preparation. Any
subsequent checked success extends the parent sequence exactly once. -/
theorem failed_publish_continues_inventory {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {before after : State} {attempt prepared : Prepared} {block : Block} {receivedAt : Nat}
    {receipts : List Receipt} {raw : ByteArray} (error : FinalizeError)
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (accepted : CheckedHistory.finalize hash prepared receipts = .ok after)
    (projection : FaithfulBlockProjection primitives raw block)
    (native : CheckedHistory.RemainingNativeContract primitives raw prepared receipts) :
    (publish before attempt (.error error)).1 = .ready before (match error with
      | .checked (.rejected .receipt) => some attempt
      | _ => none) ∧
    HistoricalInventory (blocks.map recordedBlock) before ∧
    HistoricalInventory (blocks.map recordedBlock ++ [⟨raw, block, before.height + 1⟩]) after := by
  have continued := CheckedHistory.ExecutionHistory.step raw blocks before block receivedAt prepared receipts after
    parent preparation accepted projection native
  exact ⟨publish_failure before attempt error, (checked_history_inventory parent).1,
    by simpa [List.map_append, recordedBlock] using (checked_history_inventory continued).1⟩

end Zcash.Runtime.Historical.History
