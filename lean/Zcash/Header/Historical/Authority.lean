module

public import Zcash.Header.Historical.Proofs

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)
open Zcash.Header.Compact (decodeCompact encodeCompact)

/-- The selected original SDK walks back one index for each target, and
returns the limit if there is no index before the target sample. This is the
pre-NU7 `GetNextWorkRequired` at 6d856869, not a model of later Regtest flags.
The caller supplies the same schedule, limit, and difficulty parameters. -/
def DifficultyInput.originalSdkBits (input : DifficultyInput) (consensus : Consensus) : Option Nat :=
  let pow := consensus.pow
  let spacing := if activeAt consensus.activations.blossom (input.parentHeight + 1)
    then pow.postBlossomSpacing else pow.preBlossomSpacing
  let limit := encodeCompact pow.powLimit
  match input.headers[input.headers.size - 1]? with
  | none => limit
  | some parent =>
    let late := match pow.minDifficultyAfterParentHeight with
      | none => false
      | some start => start ≤ input.parentHeight && parent.time + spacing * 6 < input.candidateTime
    if late then limit
    else if input.headers.size ≤ pow.averagingWindow then limit
    else retargetBits pow pow.averagingWindow ⟨spacing⟩ input.headers

/-- Model of Zebra's quotient/remainder accumulation. Unbounded `Nat` is used
for the mathematical result; the Rust accumulator uses U256. -/
def zebraMeanParts (window : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | target :: rest =>
    let (quotients, remainders) := zebraMeanParts window rest
    (target / window + quotients, target % window + remainders)

def zebraMean (window : Nat) (targets : List Nat) : Nat :=
  let (quotients, remainders) := zebraMeanParts window targets
  quotients + remainders / window

private theorem zebraMeanParts_sum (window : Nat) (targets : List Nat) :
    (zebraMeanParts window targets).2 + (zebraMeanParts window targets).1 * window = targets.sum := by
  induction targets with
  | nil => simp [zebraMeanParts]
  | cons target rest ih =>
    cases h : zebraMeanParts window rest with
    | mk quotients remainders =>
      simp only [h, List.sum_cons, zebraMeanParts, Nat.add_mul] at ih ⊢
      have targetParts : target % window + target / window * window = target := by
        simpa [Nat.mul_comm] using Nat.mod_add_div target window
      omega

/-- Zebra carries remainders before taking the floor; there is no rounding of
individual terms beyond the quotient/remainder split. -/
theorem zebraMean_eq (window : Nat) (targets : List Nat) (positive : 0 < window) :
    zebraMean window targets = targets.sum / window := by
  have sum := zebraMeanParts_sum window targets
  cases parts : zebraMeanParts window targets with
  | mk quotients remainders =>
    simp only [parts] at sum
    rw [← sum]
    simp [zebraMean, parts, Nat.mul_comm quotients window, Nat.add_mul_div_left _ _ positive, Nat.add_comm]

def zebraAdjustedBits (pow : Pow) (window spacing mean newer older : Nat) : Option Nat :=
  let span : Int := (window * spacing : Nat)
  let actual : Int := (newer : Int) - older
  let damped := span + truncDiv (actual - span) 4
  let lower := span * (100 - pow.maxAdjustUp) / 100
  let upper := span * (100 + pow.maxAdjustDown) / 100
  let bounded := max lower (min upper damped)
  if span ≤ 0 || bounded ≤ 0 then none
  else encodeCompact (min pow.powLimit (mean / span.toNat * bounded.toNat))

def zebraOlderMedian (window : Nat) (headers : Array HeaderRecord) (newest : List HeaderRecord) : Nat :=
  if window < headers.size then median (((newest.drop window).take medianTimeWindow).map HeaderRecord.time)
  else (headers[0]?.map HeaderRecord.time).getD 0

def DifficultyInput.zebraThreshold (input : DifficultyInput) (consensus : Consensus) : Option Nat :=
  let height := input.parentHeight + 1
  let window := averagingWindowAt consensus height
  let spacing := (targetSpacingAt consensus height).seconds
  let newest := input.headers.toList.reverse
  let mean := if height ≤ window ∨ input.headers.size < window then some consensus.pow.powLimit
    else ((newest.take window).mapM (fun header => decodeCompact header.nBits)).map (zebraMean window)
  mean.bind fun target => zebraAdjustedBits consensus.pow window spacing target
    (median ((newest.take medianTimeWindow).map HeaderRecord.time))
    (zebraOlderMedian window input.headers newest)

/-- Parameter-aligned model of pinned Zebra `AdjustedDifficulty`. The fixed
network case represents actual Regtest; an accelerated configured Testnet is
not fixed. Against native code the input parameters must be the same (in
particular 16/32 adjustment bounds), ancestors are nonempty, and decoded
native target/timestamp arithmetic must be defined. `none` is model failure,
not a claim about a Rust panic or a response from a native process. The model
is for comparison only; the candidate checker uses `calculate`. -/
def DifficultyInput.zebraBits (input : DifficultyInput) (consensus : Consensus) : Option Nat :=
  if consensus.pow.noRetargeting then encodeCompact consensus.pow.powLimit
  else match input.headers[input.headers.size - 1]? with
  | none => none
  | some parent =>
    if testnetMinimumDifficultyAt consensus input.parentHeight parent.time input.candidateTime then
      encodeCompact consensus.pow.powLimit
    else input.zebraThreshold consensus

/-- The exact equality test in the short case: Zebra adjusts the limit mean
using the upper median at the parent and the oldest retained time. The final
compact encoding is essential: distinct expanded integers may encode alike. -/
def DifficultyInput.zebraShortBits (input : DifficultyInput) (consensus : Consensus) : Option Nat :=
  let height := input.parentHeight + 1
  zebraAdjustedBits consensus.pow (averagingWindowAt consensus height)
    (targetSpacingAt consensus height).seconds consensus.pow.powLimit (medianTimePast input.headers)
    ((input.headers[0]?.map HeaderRecord.time).getD 0)

private theorem zebraOlderMedian_eq (window : Nat) (headers : Array HeaderRecord)
    (long : window < headers.size) :
    zebraOlderMedian window headers headers.toList.reverse = medianAt headers (headers.size - window - 1) := by
  simp only [zebraOlderMedian, long, ite_true, medianAt, List.drop_reverse, Array.length_toList]
  rw [show headers.size - window - 1 + 1 = headers.size - window by omega]

private theorem DifficultyInput.zebraThreshold_eq_retarget (input : DifficultyInput) (consensus : Consensus)
    (height : averagingWindowAt consensus (input.parentHeight + 1) < input.parentHeight + 1)
    (long : averagingWindowAt consensus (input.parentHeight + 1) < input.headers.size)
    (positive : 0 < averagingWindowAt consensus (input.parentHeight + 1)) :
    input.zebraThreshold consensus = retargetBits consensus.pow
      (averagingWindowAt consensus (input.parentHeight + 1))
      (targetSpacingAt consensus (input.parentHeight + 1)) input.headers := by
  simp only [DifficultyInput.zebraThreshold, Nat.not_le_of_lt height,
    Nat.not_lt_of_ge (Nat.le_of_lt long), or_self, ite_false, zebraOlderMedian_eq _ _ long, retargetBits]
  cases (input.headers.toList.reverse.take (averagingWindowAt consensus (input.parentHeight + 1))).mapM
      (fun header => decodeCompact header.nBits) with
  | none => rfl
  | some values => simp [zebraMean_eq _ _ positive, zebraAdjustedBits, adjustedTargetBits, medianTimePast]

/-- Source short history is a limit outcome even when the candidate would not
qualify for any Testnet minimum-difficulty exception. -/
theorem DifficultyInput.calculate_short (input : DifficultyInput) (profile : Profile)
    (valid : validDeployment profile = true) (sized : input.sourceContext.WellSized)
    (short : input.parentHeight + 1 ≤ averagingWindowAt profile.consensus (input.parentHeight + 1)) :
    input.calculate profile.consensus = encodeCompact profile.consensus.pow.powLimit := by
  have fits := validDeployment_sourceAveragingWindow_fits_capacity profile (input.parentHeight + 1) valid
  have bound : sourceAveragingWindow profile.consensus (input.parentHeight + 1) < historicalHeaderCapacity := by
    have positive : 0 < medianTimeWindow := by decide
    omega
  apply input.calculate_complete
  apply SourceDifficulty.limit
  exact Or.inr (Or.inl ((difficultyShortHistory_iff_height _ _ sized bound).mpr
    (by simpa [DifficultyInput.sourceContext, averagingWindowAt_refines_source] using short)))

/-- At the inherited original-SDK pin the last target by itself is insufficient:
retargeting needs at least one older index, but not eleven older indexes.
The equality is for a shared aligned profile and represented inputs, below NU7,
with retargeting enabled. It is not a native-verdict equivalence. -/
theorem DifficultyInput.calculate_eq_originalSdk (input : DifficultyInput) (consensus : Consensus)
    (legacy : nu7ActiveAt consensus (input.parentHeight + 1) = false)
    (retarget : consensus.pow.noRetargeting = false) :
    input.calculate consensus = input.originalSdkBits consensus := by
  simp only [DifficultyInput.calculate, expectedBitsAt, DifficultyInput.originalSdkBits, retarget,
    Bool.false_eq_true, ite_false, averagingWindowAt, targetSpacingAt, legacy]
  cases input.headers[input.headers.size - 1]? with
  | none => rfl
  | some parent =>
    cases start : consensus.pow.minDifficultyAfterParentHeight <;>
      simp [testnetMinimumDifficultyAt, testnetMinimumDifficultyDelayAt, start, targetSpacingAt, spacingAt, legacy]

private theorem DifficultyInput.cache_domain (input : DifficultyInput) (profile : Profile)
    (valid : validDeployment profile = true) (sized : input.sourceContext.WellSized) :
    (input.headers.size ≤ averagingWindowAt profile.consensus (input.parentHeight + 1) ↔
      input.parentHeight + 1 ≤ averagingWindowAt profile.consensus (input.parentHeight + 1)) ∧
    0 < averagingWindowAt profile.consensus (input.parentHeight + 1) := by
  have fits := validDeployment_sourceAveragingWindow_fits_capacity profile (input.parentHeight + 1) valid
  have positiveMedian : 0 < medianTimeWindow := by decide
  have lt : sourceAveragingWindow profile.consensus (input.parentHeight + 1) < historicalHeaderCapacity := by omega
  refine ⟨?_, ?_⟩
  · simpa [DifficultyInput.sourceContext, averagingWindowAt_refines_source] using
      difficultyShortHistory_iff_height input.sourceContext _ sized lt
  · have legacy : profile.consensus.pow.averagingWindow = 17 := by
      simp only [validDeployment, Bool.and_eq_true, decide_eq_true_eq] at valid
      omega
    unfold averagingWindowAt
    split <;> simp [legacy, postNu7AveragingWindow]

private theorem DifficultyInput.parent_present (input : DifficultyInput) (sized : input.sourceContext.WellSized) :
    ∃ parent, input.headers[input.headers.size - 1]? = some parent := by
  have size : input.headers.size = min (input.parentHeight + 1) historicalHeaderCapacity := by
    simpa [DifficultyContext.WellSized, DifficultyInput.sourceContext] using sized
  have cap : 0 < historicalHeaderCapacity := by decide
  have index : input.headers.size - 1 < input.headers.size := by omega
  exact ⟨input.headers[input.headers.size - 1], Array.getElem?_eq_getElem index⟩

/-- The selected older time sample has as many records as exist before the
target suffix, up to eleven. The deployment capacity cannot itself shorten it. -/
theorem DifficultyInput.olderSample_length (input : DifficultyInput) (profile : Profile)
    (valid : validDeployment profile = true) (sized : input.sourceContext.WellSized) :
    let window := averagingWindowAt profile.consensus (input.parentHeight + 1)
    (((input.headers.toList.reverse.drop window).take medianTimeWindow).length) =
      min (input.parentHeight + 1 - window) medianTimeWindow := by
  let window := averagingWindowAt profile.consensus (input.parentHeight + 1)
  have fits : window + medianTimeWindow ≤ historicalHeaderCapacity := by
    simpa [window, averagingWindowAt_refines_source] using
      validDeployment_sourceAveragingWindow_fits_capacity profile (input.parentHeight + 1) valid
  have size : input.headers.size = min (input.parentHeight + 1) historicalHeaderCapacity := by
    simpa [DifficultyContext.WellSized, DifficultyInput.sourceContext] using sized
  change (((input.headers.toList.reverse.drop window).take medianTimeWindow).length) = _
  simp only [List.length_take, List.length_drop, List.length_reverse, Array.length_toList, size]
  omega

/-- Above the window (including a shortened but nonempty older sample) both
use the identical retarget. At or below it they agree precisely on fixed or
minimum-difficulty branches, or if adjusting the limit mean still encodes
to the limit. This predicate does not require successful computation. -/
def DifficultyInput.ZebraAgreementDomain (input : DifficultyInput) (consensus : Consensus) : Prop :=
  averagingWindowAt consensus (input.parentHeight + 1) < input.parentHeight + 1 ∨
  consensus.pow.noRetargeting = true ∨
  (∃ parent, input.headers[input.headers.size - 1]? = some parent ∧
    testnetMinimumDifficultyAt consensus input.parentHeight parent.time input.candidateTime = true) ∨
  input.zebraShortBits consensus = encodeCompact consensus.pow.powLimit

/-- Exact compact-result agreement on a validated, well-sized deployment cache. -/
theorem DifficultyInput.calculate_eq_zebra_iff (input : DifficultyInput) (profile : Profile)
    (valid : validDeployment profile = true) (sized : input.sourceContext.WellSized) :
    input.calculate profile.consensus = input.zebraBits profile.consensus ↔
      input.ZebraAgreementDomain profile.consensus := by
  unfold DifficultyInput.ZebraAgreementDomain
  obtain ⟨sizeDomain, positive⟩ := input.cache_domain profile valid sized
  obtain ⟨parent, selected⟩ := input.parent_present sized
  by_cases fixed : profile.consensus.pow.noRetargeting = true
  · simp [DifficultyInput.calculate, expectedBitsAt, DifficultyInput.zebraBits, fixed]
  by_cases delayed :
      testnetMinimumDifficultyAt profile.consensus input.parentHeight parent.time input.candidateTime = true
  · simp [DifficultyInput.calculate, expectedBitsAt, DifficultyInput.zebraBits, fixed, selected, delayed]
  by_cases short :
      input.parentHeight + 1 ≤ averagingWindowAt profile.consensus (input.parentHeight + 1)
  · have shortCache := sizeDomain.mpr short
    simp [DifficultyInput.calculate, expectedBitsAt, DifficultyInput.zebraBits, DifficultyInput.zebraThreshold,
      DifficultyInput.zebraShortBits, zebraOlderMedian, medianTimePast, fixed, selected, delayed,
      short, shortCache, Nat.not_lt_of_ge short, Nat.not_lt_of_ge shortCache]
    exact eq_comm
  · have height := Nat.lt_of_not_ge short
    have long := Nat.lt_of_not_ge (fun bad => short (sizeDomain.mp bad))
    have same := input.zebraThreshold_eq_retarget profile.consensus height long positive
    simp [DifficultyInput.calculate, expectedBitsAt, DifficultyInput.zebraBits, fixed, selected, delayed,
      height, Nat.not_le_of_lt long, same]

end Zcash.Header.Historical
