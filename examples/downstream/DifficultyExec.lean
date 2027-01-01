module

public import Zcash.Chain.Historical.DifficultyAuthority

public section

namespace Consumer

open Zcash.Network.Historical (Consensus)
open Zcash.Header.Historical (DifficultyInput SourceDifficulty)
open Zcash.Validation.Historical (HeaderRecord)
open Zcash.Chain.Historical.Branch

/-- Compute on the caller's chronological cache without a subprocess or SDK.
None is a calculation failure, not a statement that a provider is unavailable. -/
def candidateDifficulty (consensus : Consensus) (parentHeight : Nat)
    (parents : Array HeaderRecord) (candidateTime : Nat) : Option Nat :=
  let input : DifficultyInput := ⟨parentHeight, parents, candidateTime⟩
  input.calculate consensus

/-- Report the selected and parameter-aligned comparator bits separately.
    These are calculations on a supplied cache, not native verdicts. -/
def compareCandidateDifficulty (consensus : Consensus) (input : DifficultyInput) :
    Option Nat × Option Nat :=
  (input.calculate consensus, input.zebraBits consensus)

/-- A retained local installation exposes the independent source threshold
    on the full chronology, even when the candidate and comparator disagree.
    The second fact carries the identical profile and the exact installed
    header into the next call or a subsequent replacement suffix. -/
theorem installedDifficulty {p mode authorization edge profile history}
    (checked : LocalStateObserved p mode authorization edge)
    (prior : RetainedDifficulty profile edge.before history) :
    let block := edge.result.commitments.projection.block
    SourceDifficulty profile.consensus ⟨edge.before.height, history, block.time⟩ (some block.nBits) ∧
    RetainedDifficulty profile edge.after (history ++ [difficultyRecord block]) :=
  checked.difficultyStep prior

/-- Reuse the deployed difficulty authority across the actual rewind and
    freshly selected suffix; no replacement-supplied cache or policy is read. -/
theorem replacementDifficulty {p mode authorization profile path generation handles cut fresh tip}
    (prior : LocalDifficultyPath p mode authorization profile path)
    (rewound : rewind generation path handles = .ok cut)
    (suffix : Suffix cut fresh tip)
    (checked : ∀ edge ∈ fresh, LocalStateObserved p mode authorization edge) :
    ∃ history, RetainedDifficulty profile tip.state history :=
  (prior.replace rewound suffix checked).retained

end Consumer
