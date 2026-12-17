module

public import Zcash.Accounting.Amount
public import Zcash.Transaction.ContextSpec

@[expose] public section

namespace Zcash.Accounting

open Zcash.Network Zcash.Transaction.Context

structure AccountingInput where
  network : UInt8
  height : UInt32
  fees : Int
  subsidy : Int
  deferred : Int
  transparent : List Int
  sapling : Int
  orchard : Int
  ironwood : Int
deriving Repr, DecidableEq

/-- Ordered nonnegative transparent-output accumulation, including every prefix range check. -/
def TransparentStages (accumulator : Int) : List Int → Int → Prop
  | [], total => ValidAmount false accumulator ∧ total = accumulator
  | value :: remaining, total =>
      ValidAmount false accumulator ∧ ValidAmount false value ∧
        ValidAmount false (accumulator + value) ∧
          TransparentStages (accumulator + value) remaining total

def nsmFeeContribution (network : Network) (height : UInt32) (fees : Int) : Int :=
  if UpgradeAtLeast (selectUpgrade network height) .nu7 then fees * 6 / 10 else 0

/-- Ordered signed value-pool arithmetic, including the separate Ironwood balance. -/
def OutputStages (input : AccountingInput) (transparentTotal outputTotal : Int) : Prop :=
  TransparentStages 0 input.transparent transparentTotal ∧
    ValidAmount false transparentTotal ∧ ValidAmount true transparentTotal ∧
      ValidAmount true input.sapling ∧ ValidAmount true input.orchard ∧
        ValidAmount true input.ironwood ∧ ValidAmount true input.deferred ∧
          ValidAmount true (transparentTotal - input.sapling) ∧
            ValidAmount true (transparentTotal - input.sapling - input.orchard) ∧
              ValidAmount true (transparentTotal - input.sapling - input.orchard - input.ironwood) ∧
                ValidAmount true
                  (transparentTotal - input.sapling - input.orchard - input.ironwood + input.deferred) ∧
                  outputTotal =
                    transparentTotal - input.sapling - input.orchard - input.ironwood + input.deferred

/-- Ordered nonnegative fee and subsidy stages, with the NU7 fee contribution applied once. -/
def InputStages (input : AccountingInput) (network : Network)
    (claimableFees inputTotal : Int) : Prop :=
  ValidAmount false input.fees ∧ ValidAmount false input.subsidy ∧
    ValidAmount false (nsmFeeContribution network input.height input.fees) ∧
      ValidAmount false (input.fees - nsmFeeContribution network input.height input.fees) ∧
        claimableFees = input.fees - nsmFeeContribution network input.height input.fees ∧
          ValidAmount false (input.subsidy + claimableFees) ∧
            inputTotal = input.subsidy + claimableFees

/-- The semantic trace behind `accountingTotals`, independent of its option control flow. -/
def AccountingTotalsSpec (input : AccountingInput) (outputTotal inputTotal : Int) : Prop :=
  ∃ network transparentTotal claimableFees,
    networkOfRaw input.network = some network ∧ ValidContextHeight input.height ∧
      OutputStages input transparentTotal outputTotal ∧
        InputStages input network claimableFees inputTotal

/-- Full isolated Zebra-compatible accounting predicate for the declared projection. -/
def AccountingSpec (input : AccountingInput) : Prop :=
  ∃ network outputTotal inputTotal,
    networkOfRaw input.network = some network ∧ ValidContextHeight input.height ∧
      UpgradeAtLeast (selectUpgrade network input.height) .canopy ∧
        AccountingTotalsSpec input outputTotal inputTotal ∧
          (if UpgradeAtLeast (selectUpgrade network input.height) .nu6 then
            outputTotal = inputTotal
          else
            outputTotal ≤ inputTotal)

end Zcash.Accounting
