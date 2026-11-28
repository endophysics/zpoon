import Tests.HistoricalDifficultyMutationFixtures
import Zcash.Header.Historical.Exec

namespace Tests.HistoricalDifficultyMutationControls

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! The source witness is built through `SourceRetarget`, rather than the
production refinement theorem. The executable anchor is a separate concrete
calculation over the same supplied chronological context. -/
theorem source_difficulty_positive :
    SourceDifficulty difficultyConsensus difficultyContext (some correctBits) := by
  apply source_difficulty_from_adjusted
  unfold SourceAdjustedTarget
  dsimp [difficultyPow]
  refine ⟨-1, damping_minus_one, ?_⟩
  exact Or.inr ⟨by decide, by decide, by decide⟩

theorem execution_target_positive :
    expectedBitsAt difficultyConsensus 27 difficultyHeaders 2_272 = some correctBits := by
  decide +kernel

end Tests.HistoricalDifficultyMutationControls
