module

public import Zcash.Exec

public section

namespace Consumer

open Zcash.Network.Historical (Consensus)
open Zcash.Header.Historical (DifficultyInput)
open Zcash.Validation.Historical (HeaderRecord)

/-- Compute on the caller's chronological cache without a subprocess or SDK.
None is a calculation failure, not a statement that a provider is unavailable. -/
def candidateDifficulty (consensus : Consensus) (parentHeight : Nat)
    (parents : Array HeaderRecord) (candidateTime : Nat) : Option Nat :=
  let input : DifficultyInput := ⟨parentHeight, parents, candidateTime⟩
  input.calculate consensus

end Consumer
