module

public import Zcash.Chain.Historical.SeedSpec

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Network.Historical Zcash.Validation.Historical

/-- The selected deployment, not the contents of the candidate branch, sets the budget. -/
def seed (c : Consensus) : Int :=
  match c.nu7 with
  | none => 0
  | some params => params.initialNsmValueBalance

/-- A scheduled cutoff without parameters does not issue a seed. When parameters
are selected, the checkpoint must strictly precede storage of the credit. -/
def Window (c : Consensus) (k : Nat) : Prop :=
  c.nu7 = none ∨ ∃ a, c.activations.nu7 = some a ∧ k < a

/-- A witness for the *particular* prefix and the exact extension ending at `tip`.
The state at the split, not merely its height or digest, connects the two traces.
Raw projection/meaning is attached by `SourceTrace` or observed branch execution. -/
structure Certificate (start : State) (xs : List Entry) (tip : State) (k : Nat) : Prop where
  origin : Origin start
  cut : ∃ middle, Trace start (xs.take k) middle ∧ middle.height = k ∧ Trace middle (xs.drop k) tip
  window : Window tip.profile.consensus k
  capacity : seed tip.profile.consensus ≤ (losses (xs.take k)).sum

/-- A deployment may additionally identify its seed with *all* earlier unclaims.
Excess capacity suffices for the bound and does not change the selected parameter. -/
def Exact (start : State) (xs : List Entry) (tip : State) (k : Nat) : Prop :=
  Certificate start xs tip k ∧ seed tip.profile.consensus = (losses (xs.take k)).sum

end Zcash.Chain.Historical.Seed
