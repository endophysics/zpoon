module

public import Zcash.Experimental.NU8.Selection.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection

-- Independent arithmetic statement: the historical prefix is counted once,
-- and each checked modern header contributes once, in unbounded naturals.
theorem source_add_once {past xs total w} {e : Zcash.Chain.Historical.Branch.Input}
    (prior : SourceTotal past xs total) (header : Contribution e w) :
    SourceTotal past (e :: xs) (total + w) := by
  exact .step prior header

end Zcash.Experimental.NU8.Selection
