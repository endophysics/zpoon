module

public import Zcash.Chain.Historical.SproutJoinSplit

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

/-- The locally checked equation refers to the same installed occurrence as
its source, preparation, scheduled transaction and returned state. In
particular, no native meaning is required for a replaced proof job. -/
theorem CheckedJoinSplit.originalGroth16 {sha blake before cursor time accepted tx row}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (verified : row.LocalGroth16) : row.OriginalGroth16 tx.authorization cursor.bytes := by
  obtain ⟨_, ok, txMem⟩ := checked.inventory
  exact JoinSplitPlan.originalGroth16_of_plan source.prepared.commitments.projection
    (JoinSplitPlan.check_success ok).1 txMem checked.row verified

end Zcash.Validation.Historical.MixedBlockValidation
