module

public import Zcash.Header.Historical.Arithmetic
public import Zcash.Header.Historical.Context

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord)
open Zcash.Header.Compact (decodeCompact encodeCompact)

/-- Upper median of the timestamps at the tip of a chronological context.
Missing early ancestors shorten the sample; timestamps need not be ordered. -/
def SourceMedianTime (ancestors : List HeaderRecord) (time : Nat) : Prop :=
  SourceMedian ((recent ancestors medianTimeWindow).map HeaderRecord.time) time

/-- ZIP 218 selects all difficulty parameters using the candidate height. -/
def sourceTargetSpacing (consensus : Consensus) (height : Nat) : Nat :=
  if sourceNu7ActiveAt consensus height then postNu7TargetSpacing
  else if sourceActiveAt consensus.activations.blossom height then consensus.pow.postBlossomSpacing
  else consensus.pow.preBlossomSpacing

def sourceAveragingWindow (consensus : Consensus) (height : Nat) : Nat :=
  if sourceNu7ActiveAt consensus height then postNu7AveragingWindow
  else consensus.pow.averagingWindow

/-- The configured min-difficulty field represents Testnet semantics. ZIP 259
changes only its NU7 delay to the fixed 450 seconds; absent means Mainnet and
therefore no shortcut. `noRetargeting` is handled before this rule. -/
def sourceTestnetMinimumDifficultyDelay (consensus : Consensus) (height : Nat) : Option Nat :=
  match consensus.pow.minDifficultyAfterParentHeight with
  | none => none
  | some _ =>
      some (if sourceNu7ActiveAt consensus height then 450
        else sourceTargetSpacing consensus height * 6)

/-- One eligible Testnet parent and a gap strictly exceeding the
candidate-height delay. A schedule without a qualifying parent is not enough. -/
def SourceMinimumDifficultyGap (consensus : Consensus) (context : DifficultyContext) : Prop :=
  ∃ start delay parent,
    consensus.pow.minDifficultyAfterParentHeight = some start ∧
    sourceTestnetMinimumDifficultyDelay consensus (context.parentHeight + 1) = some delay ∧
    context.ancestors.getLast? = some parent ∧ start ≤ context.parentHeight ∧
    parent.time + delay < context.candidateTime

/-- The three grounds for the limit need no order: each prescribes the same
target. In a well-sized context the length condition specifies the threshold
at the early heights, not merely the mean of an undersized target sample. -/
def SourceDifficultyLimit (consensus : Consensus) (context : DifficultyContext) : Prop :=
  consensus.pow.noRetargeting = true ∨
    context.ancestors.length ≤ sourceAveragingWindow consensus (context.parentHeight + 1) ∨
    SourceMinimumDifficultyGap consensus context

/-- Every member contributes its decoded target, including repeated values
from different heights. Invalid encodings are a separate retarget outcome. -/
def SourceTargetSum (sample : List HeaderRecord) (total : Nat) : Prop :=
  (∀ header ∈ sample, (decodeCompact header.nBits).isSome) ∧
    total = (sample.map fun header => (decodeCompact header.nBits).getD 0).sum

/-- DigiShield on supplied median endpoints. The quotient/remainder relation
fixes the signed damping, and the two integer divisions precede multiplication.
The compact encoder also specifies failure for unrepresentable targets. -/
def SourceAdjustedTarget (pow : Pow) (window spacing total parentMedian olderMedian : Nat)
    (result : Option Nat) : Prop :=
  let ideal : Int := (window * spacing : Nat)
  let actual : Int := (parentMedian : Int) - olderMedian
  ∃ damping, SourceTruncQuotient (actual - ideal) 4 damping ∧
    let lower := (ideal * (100 - pow.maxAdjustUp)) / 100
    let upper := (ideal * (100 + pow.maxAdjustDown)) / 100
    let bounded := max lower (min upper (ideal + damping))
    ((ideal ≤ 0 ∨ bounded ≤ 0) ∧ result = none) ∨
      (0 < ideal ∧ 0 < bounded ∧
        result = encodeCompact (min pow.powLimit ((total / window) / ideal.toNat * bounded.toNat)))

/-- The target sample is a suffix of exactly the candidate's selected window.
The older median ends immediately before that sample; the later one ends at
the parent. Neither median is a statement about timestamp monotonicity. -/
def SourceRetarget (consensus : Consensus) (context : DifficultyContext)
    (result : Option Nat) : Prop :=
  let height := context.parentHeight + 1
  let window := sourceAveragingWindow consensus height
  ∃ older sample, RetargetAncestors context.ancestors window older sample ∧
    (((∃ header ∈ sample, decodeCompact header.nBits = none) ∧ result = none) ∨
      ∃ total parentMedian olderMedian, SourceTargetSum sample total ∧
        SourceMedianTime context.ancestors parentMedian ∧ SourceMedianTime older olderMedian ∧
        SourceAdjustedTarget consensus.pow window (sourceTargetSpacing consensus height)
          total parentMedian olderMedian result)

/-- Expected compact difficulty on supplied chronological ancestors. This is
not an ancestry certificate or deployment admission: a scheduled successor
without valid parameters is rejected by the separate deployment rules.
It is a total relation on supplied inputs, including malformed targets and
nonpositive retarget spans, which can yield `none`. -/
inductive SourceDifficulty (consensus : Consensus) (context : DifficultyContext) : Option Nat → Prop
  | limit : SourceDifficultyLimit consensus context →
      SourceDifficulty consensus context (encodeCompact consensus.pow.powLimit)
  | retarget {result} : ¬ SourceDifficultyLimit consensus context →
      SourceRetarget consensus context result → SourceDifficulty consensus context result

end Zcash.Header.Historical
