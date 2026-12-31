module

public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types

/-- A skipped output is determined solely by the source's syntactic exclusion
rule. Neither a lost key nor an unfulfilled script condition is counted here. -/
def skippedOutputContribution (output : Output) : Int :=
  letI : Decidable (SourceSpendable output) := by unfold SourceSpendable; infer_instance
  if SourceSpendable output then 0 else output.value

/-- Multiplicity is preserved: distinct original output occurrences with the
same amount or script contribute separately if excluded. -/
def skippedOutputsValue : List Output → Int
  | [] => 0
  | output :: outputs => skippedOutputContribution output + skippedOutputsValue outputs

end Zcash.Validation.Historical
