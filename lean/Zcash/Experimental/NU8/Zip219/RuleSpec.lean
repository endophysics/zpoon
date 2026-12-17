module

public import Zcash.Experimental.NU8.Zip219.Facts
public import Zcash.Upgrades.Historical

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical

/-- The historical profile and worker encode scheduled heights as u32. This
is not the transaction expiry-height threshold or a sentinel for `none`. -/
def schedule (a : Activations) : List (Option Nat) :=
  [a.overwinter, a.sapling, a.blossom, a.heartwood, a.canopy, a.nu5, a.nu6,
   a.nu6_1, a.nu6_2, a.nu6_3, a.nu7, a.nu8]

def Deployment (p : Profile) : Prop :=
  validDeployment p = true ∧
  (∀ a ∈ schedule p.consensus.activations, ∀ h, a = some h → h < 2^32) ∧
  p.consensus.subsidy.maxMoney < 2^63

def Successor (cut : CandidateContext) : Prop :=
  cut.height = cut.parent.height + 1 ∧ cut.height < 2^32

/-- The parent is a supplied cut, not evidence that a prefix has been accepted. -/
def Applies (p : Profile) (cut : CandidateContext) : Prop :=
  ∃ first, p.consensus.activations.nu8 = some first ∧ first ≤ cut.parent.height + 1

def Context (p : Profile) (cut : CandidateContext) (active : Bool) : Prop :=
  Deployment p ∧ Successor cut ∧ (active = true ↔ Applies p cut)

/-- ZIP 219, Consensus rules. Neither wallet input provenance nor the
recipient of an ordinary Output is part of this implication. -/
def Permitted (active : Bool) (f : Facts) : Prop :=
  active = true → 0 ≤ f.balance ∧ (f.coinbase = true → f.outputs = 0)

end Zcash.Experimental.NU8.Zip219
