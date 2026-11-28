import Zcash.Header.Historical.Exec
import Zcash.Header.Historical.Spec

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord)

/-- The checked deployment selector has the same truth conditions as the
independently stated source applicability predicate. -/
theorem nu7ActiveAt_matches_source (consensus : Consensus) (height : Nat) :
    nu7ActiveAt consensus height = sourceNu7ActiveAt consensus height := by
  cases parameters : consensus.nu7 <;> cases scheduled : consensus.activations.nu7 <;>
    simp [nu7ActiveAt, sourceNu7ActiveAt, activeAt, parameters, scheduled]

theorem targetSpacingAt_refines_source (consensus : Consensus) (height : Nat) :
    (targetSpacingAt consensus height).seconds = sourceTargetSpacing consensus height := by
  simp only [targetSpacingAt, sourceTargetSpacing, nu7ActiveAt_matches_source]
  split <;> rfl

theorem averagingWindowAt_refines_source (consensus : Consensus) (height : Nat) :
    averagingWindowAt consensus height = sourceAveragingWindow consensus height := by
  simp [averagingWindowAt, sourceAveragingWindow, nu7ActiveAt_matches_source]

theorem testnetMinimumDifficultyDelayAt_refines_source (consensus : Consensus) (height : Nat) :
    testnetMinimumDifficultyDelayAt consensus height =
      sourceTestnetMinimumDifficultyDelay consensus height := by
  cases minimum : consensus.pow.minDifficultyAfterParentHeight with
  | none =>
      simp [testnetMinimumDifficultyDelayAt, sourceTestnetMinimumDifficultyDelay, minimum]
  | some _ =>
      simp only [testnetMinimumDifficultyDelayAt, sourceTestnetMinimumDifficultyDelay, minimum]
      rw [nu7ActiveAt_matches_source, targetSpacingAt_refines_source] <;> rfl

/-- The executable candidate-height retarget refines the independently spelled
source arithmetic and ordering. -/
theorem expectedBits_matches_source (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat) :
    expectedBitsAt consensus parentHeight headers candidateTime =
      sourceExpectedBits consensus parentHeight headers candidateTime := by
  simp only [expectedBitsAt, sourceExpectedBits]
  rw [averagingWindowAt_refines_source, targetSpacingAt_refines_source,
    testnetMinimumDifficultyDelayAt_refines_source] <;> rfl

/-- The largest candidate window has exactly the 102 headers required for its
mean plus the independent eleven-header older median context. -/
theorem historicalHeaderCapacity_value : historicalHeaderCapacity = 113 := rfl

theorem postNu7Window_has_older_median_context :
    postNu7AveragingWindow < historicalHeaderCapacity := by
  decide

/-- Header retention never exceeds the derived capacity when its input already
obeys the bound. This invariant therefore keeps a full NU7 context even before
activation. -/
theorem retainHeaders_size_le_capacity (headers : Array HeaderRecord) (next : HeaderRecord)
    (bounded : headers.size ≤ historicalHeaderCapacity) :
    (retainHeaders headers next).size ≤ historicalHeaderCapacity := by
  have positive : 0 < historicalHeaderCapacity := by decide
  unfold retainHeaders
  split
  · simp only [Array.size_push]
    omega
  · simp only [Array.size_push, Array.size_extract_of_le (Nat.le_refl headers.size)]
    omega

/-- The accepted state retains exactly the available ancestors, saturating
only at the consensus context capacity. -/
theorem retainHeaders_size_eq (headers : Array HeaderRecord) (next : HeaderRecord) (height : Nat)
    (complete : headers.size = min (height + 1) historicalHeaderCapacity) :
    (retainHeaders headers next).size = min (height + 2) historicalHeaderCapacity := by
  have positive : 0 < historicalHeaderCapacity := by decide
  unfold retainHeaders
  split
  · simp only [Array.size_push]
    omega
  · simp only [Array.size_push, Array.size_extract_of_le (Nat.le_refl headers.size)]
    omega

end Zcash.Header.Historical
