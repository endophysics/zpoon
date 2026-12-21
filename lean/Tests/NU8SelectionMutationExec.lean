module

public import Zcash.Experimental.NU8.Selection.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical.Selection (choose Dominates)

-- These are component-level laws over supplied eligible tips, not assertions
-- that either tip is an accepted chain. The production winner is exercised.
theorem earlier_equal_work (s : Book) (early late : Tip)
    (eligibleTips : eligible s = [late, early])
    (lateWork : score late = 8) (earlyWork : score early = 8)
    (lateRank : late.rank = 7) (earlyRank : early.rank = 2) :
    winner s = some early := by
  simp [winner, eligibleTips, choose, Dominates, lateWork, earlyWork, lateRank, earlyRank]

theorem heavier_not_omitted (s : Book) (heavy light : Tip)
    (eligibleTips : eligible s = [heavy, light])
    (heavyWork : score heavy = 10) (lightWork : score light = 9) :
    winner s = some heavy := by
  simp [winner, eligibleTips, choose, Dominates, heavyWork, lightWork]

end Zcash.Experimental.NU8.Selection
