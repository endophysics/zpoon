module

public import Zcash.Accounting.Historical.Spec

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Network.Historical Zcash.Validation.Historical

/-- Proof-level interpretation of scheduled issuance: genesis is initialized
with zero issuance even when the unmodified subsidy function is nonzero there. -/
def modeledIssuance (c : Consensus) : Nat → Int
  | 0 => 0
  | h + 1 => sourceBlockSubsidy c (h + 1)

/-- Inclusive sum over heights zero through `height`. -/
def inclusiveSchedule (amount : Nat → Int) (height : Nat) : Int :=
  ((List.range (height + 1)).map amount).sum

end Zcash.Chain.Historical.Seed
