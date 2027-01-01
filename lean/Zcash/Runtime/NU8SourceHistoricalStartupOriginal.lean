import Zcash.Runtime.NU8SourceHistoricalStartup
import Zcash.Runtime.NU8SourceHistoricalFinish

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Runtime.Historical
open Zcash.Runtime.NU8Prefix

/-- The expected state at each historical file position. Each transition
comes from the original occurrence and independent deterministic rules;
there is no accepted value, compatibility packet or execution history. -/
structure OriginalPrefix (setup : ReplaySetup) (lines : Nat → String)
    (sdk : JoinSplitPlan.Ed25519Deployment) (sapling : SaplingGroth16.Keys)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) where
  state : Nat → State
  genesis : state 0 = setup.initial
  next : ∀ i, i < setup.last → ∃ x scope sprout completion,
    AdvanceWire (lines (i + 1)) i x ∧
    OriginalEdge sdk sapling phgr groth (state i) x scope sprout completion (state (i+1)) ∧
    StagedBounds x

/-- Supply the source part of raw startup. The prefix invariant concerns
just the original state at the reached generation; the actual worker retains
its own checked edge sequence. Backend turns remain separate. -/
def OriginalPrefix.bind {setup lines sdk sapling phgr groth m}
    (original : OriginalPrefix setup lines sdk sapling phgr groth)
    (profile : LocalProfile m setup.providers sdk sapling phgr groth)
    (recovery : m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives) :
    PrefixSource setup m lines sdk sapling phgr groth where
  parent := fun c => c.active.state = original.state c.generation
  genesis := original.genesis.symm
  next := by
    intro c parent room
    obtain ⟨x, scope, sprout, completion, wire, source, bounds⟩ := original.next c.generation room
    rw [← parent] at source
    obtain ⟨result, _, after, valid⟩ := source.allowed (c := c) profile recovery
    exact ⟨x, scope, result, wire, valid, bounds, after⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical
