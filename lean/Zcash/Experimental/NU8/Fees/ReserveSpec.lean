module

public import Zcash.Accounting.Historical.Spec
public import Zcash.Accounting.Historical.Nsm

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Network.Historical Zcash.Accounting.Historical Zcash.Validation.Historical

structure Reserve where
  scheduled : Int
  subsidy : Int
  base : NsmChange
  child : Int

/-- The caller supplies the materialized parent strictly after NU7 activation. -/
def ReserveDeployment (co : Consensus) (height : Nat) : Prop :=
  validNu7Parameters co = true ∧
  (match co.nu7, co.activations.nu7 with
   | some _, some activation => activation < height
   | _, _ => False)

instance (co : Consensus) (height : Nat) : Decidable (ReserveDeployment co height) := by
  unfold ReserveDeployment
  cases co.nu7 <;> cases co.activations.nu7 <;> infer_instance

/-- All inherited stages precede the voluntary credit. The total voluntary
credit has no independent upper bound: its bound follows from the final range. -/
def ReserveSource (co : Consensus) (height : Nat) (parent fees voluntary : Int)
    (r : Reserve) : Prop :=
  ReserveDeployment co height ∧
  SourceNsmTransition co.subsidy.maxMoney fees parent (nsmFractionNumerator co)
    (sourceNsmReissuanceActive co height) r.base ∧
  r.scheduled = sourceBlockSubsidy co height ∧
  NsmMoneyRange co.subsidy.maxMoney r.scheduled ∧
  r.subsidy = r.scheduled + r.base.additionalSubsidy ∧
  NsmMoneyRange co.subsidy.maxMoney r.subsidy ∧
  0 ≤ voluntary ∧
  r.child = r.base.childReserve + voluntary ∧
  NsmSignedRange co.subsidy.maxMoney r.child ∧
  NsmMoneyRange co.subsidy.maxMoney r.child

end Zcash.Experimental.NU8.Fees
