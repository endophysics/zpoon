module

public import Zcash.Accounting.Arithmetic
public import Zcash.Transaction.ContextExec
public import Zcash.Accounting.Spec

@[expose] public section

namespace Zcash.Accounting

open Zcash.Network Zcash.Transaction.Context

def sumTransparentFrom : Int → List Int → Option Int
  | accumulator, [] => checkedAmount false accumulator
  | accumulator, value :: remaining =>
      match checkedAdd false accumulator value with
      | none => none
      | some next => sumTransparentFrom next remaining

def sumTransparent (values : List Int) : Option Int :=
  sumTransparentFrom 0 values

/-- Compute the checked output and input totals of the accounting projection. -/
def accountingTotals (input : AccountingInput) : Option (Int × Int) :=
  match networkOfRaw input.network with
  | none => none
  | some network =>
      if ValidContextHeight input.height then
        match sumTransparent input.transparent with
        | none => none
        | some transparentTotal =>
            match checkedSub true transparentTotal input.sapling with
            | none => none
            | some afterSapling =>
                match checkedSub true afterSapling input.orchard with
                | none => none
                | some afterOrchard =>
                    match checkedSub true afterOrchard input.ironwood with
                    | none => none
                    | some afterIronwood =>
                        match checkedAdd true afterIronwood input.deferred with
                        | none => none
                        | some outputTotal =>
                            match checkedAmount false input.fees with
                            | none => none
                            | some fees =>
                                let contribution := nsmFeeContribution network input.height fees
                                match checkedSub false fees contribution with
                                | none => none
                                | some claimableFees =>
                                    match checkedAdd false input.subsidy claimableFees with
                                    | none => none
                                    | some inputTotal => some (outputTotal, inputTotal)
      else
        none

/- Contextual accounting classification is operation-scoped: selected network, bounded
height, and Canopy support precede the existing amount arithmetic. -/

/-- Isolated accounting decision for the supported Canopy-and-later default networks. -/
def checkAccounting (input : AccountingInput) : CheckOutcome :=
  match networkOfRaw input.network with
  | none => .unsupported
  | some network =>
      if ValidContextHeight input.height then
        if UpgradeAtLeast (selectUpgrade network input.height) .canopy then
          match accountingTotals input with
          | none => .reject
          | some (outputTotal, inputTotal) =>
              if UpgradeAtLeast (selectUpgrade network input.height) .nu6 then
                if outputTotal = inputTotal then .accept else .reject
              else if outputTotal ≤ inputTotal then .accept else .reject
        else
          .unsupported
      else
        .reject

end Zcash.Accounting
