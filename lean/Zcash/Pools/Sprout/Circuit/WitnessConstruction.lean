module

public import Zcash.Pools.Sprout.Circuit.Correspondence

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

/-- The witness on the right is fixed *before* selecting an assignment. The
reverse implication accepts any satisfying auxiliary vector, not just the
one produced by the recorded allocation callbacks. -/
theorem represents_iff {artifact : Artifact.Validated} (checked : check artifact = true)
    (p : PublicInputs) (w : Witness) :
    Holds p w ↔ ∃ a : Assignment, Satisfied artifact.system a ∧
      a.publicInputs = primary p ∧ project a = w := by
  constructor
  · intro valid
    exact ⟨produce p w, complete checked valid⟩
  · rintro ⟨a, sat, ports, rfl⟩
    exact sound checked sat ports

end Zcash.Pools.Sprout.Circuit.JoinSplit
