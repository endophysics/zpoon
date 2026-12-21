module

public import Zcash.Header.Historical.Proofs

@[expose] public section

namespace Zcash.Header.Historical
open Zcash.Network.Historical

/-- The selected H480 and public NU7 schedules are late enough to exclude
both the short-threshold case and truncation of the older median. This is
not a theorem about an arbitrary supplied array or the native arithmetic. -/
theorem nu7_full_window (co : Consensus) (ctx : DifficultyContext)
    (active : sourceNu7ActiveAt co (ctx.parentHeight + 1) = true)
    (late : 113 ≤ ctx.parentHeight + 1) (sized : ctx.WellSized) :
    ctx.ancestors.length = averagingWindowAt co (ctx.parentHeight + 1) + medianTimeWindow ∧
    (SourceDifficultyLimit co ctx ↔
      co.pow.noRetargeting = true ∨ SourceMinimumDifficultyGap co ctx) := by
  have size : ctx.ancestors.length = 113 := by
    change ctx.ancestors.length = min (ctx.parentHeight + 1) 113 at sized
    exact sized.trans (Nat.min_eq_right late)
  have width : sourceAveragingWindow co (ctx.parentHeight + 1) = 102 := by
    unfold sourceAveragingWindow
    rw [active]
    rfl
  rw [averagingWindowAt_refines_source, width, size]
  constructor
  · rfl
  · unfold SourceDifficultyLimit
    rw [size, width]
    simp

end Zcash.Header.Historical
