module

public import Zcash.Experimental.NU8.Selection.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical

-- Supplied paths, not a reachability claim. All modern coordinates except
-- FDLDF and the original sequence are identical.
theorem fdldf_separates (p q : Path) (s : State)
    (hp : p.image.phase = .modern s)
    (hq : q.image.phase = .modern {s with fdldf := s.fdldf + 1})
    (same : sequence p = sequence q) : ¬ Matches p q := by
  simp [Matches, hp, hq, RetainedCore.Phase.ConsensusEq, Acceptance.ConsensusEq,
    Branch.SproutEq, Branch.NotePoolEq, same] <;> omega

end Zcash.Experimental.NU8.Selection
