module

public import Zcash.Experimental.NU8.Fees.ReserveSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Network.Historical Zcash.Accounting.Historical Zcash.Validation.Historical

def reserve (co : Consensus) (height : Nat) (parent fees voluntary : Int) : Option Reserve := do
  if ¬ ReserveDeployment co height then none else do
    let base ← checkedNsmTransition co.subsidy.maxMoney fees parent (nsmFractionNumerator co)
      (sourceNsmReissuanceActive co height)
    let scheduled := sourceBlockSubsidy co height
    let subsidy := scheduled + base.additionalSubsidy
    let child := base.childReserve + voluntary
    if NsmMoneyRange co.subsidy.maxMoney scheduled ∧
        NsmMoneyRange co.subsidy.maxMoney subsidy ∧ 0 ≤ voluntary ∧
        NsmSignedRange co.subsidy.maxMoney child ∧ NsmMoneyRange co.subsidy.maxMoney child then
      some ⟨scheduled, subsidy, base, child⟩
    else none

end Zcash.Experimental.NU8.Fees
