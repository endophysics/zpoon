module

public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Header.Compact

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Zcash.Validation.Historical Zcash.Header.Compact

/-- The genesis header is retained at the root, independently of its stored score. -/
def GenesisWork (state : State) (work : Nat) : Prop :=
  ∃ bits, state.headers[0]?.map (·.nBits) = some bits ∧ SourceCompactWork bits work

/-- Each contribution is taken from the accepted candidate's actual header. -/
def EdgeWork (edge : Branch.Edge) (work : Nat) : Prop :=
  SourceCompactWork edge.result.prepared.block.nBits work

/-- Chronological addition, represented over the retained newest-first spine.
The final state's stored score does not occur in this relation. -/
inductive SourceTotal : Branch.Path → Nat → Prop where
  | genesis : GenesisWork state work → SourceTotal ⟨state, []⟩ work
  | step : SourceTotal ⟨edge.before, records⟩ total → EdgeWork edge work →
      SourceTotal ⟨state, edge :: records⟩ (total + work)

end Zcash.Chain.Historical.Selection
