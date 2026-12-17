module

public import Zcash.Header.Historical.Exec
public import Zcash.Header.Historical.Spec
public import Zcash.Header.Historical.ArithmeticProofs
public import Zcash.Header.Historical.ContextProofs

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)
open Zcash.Header.Compact (decodeCompact encodeCompact)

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

private theorem chronological_median (history : List HeaderRecord) :
    SourceMedianTime history (median ((history.reverse.take medianTimeWindow).map HeaderRecord.time)) := by
  rw [reverse_take_recent, List.map_reverse]
  exact (sourceMedian_perm (List.reverse_perm _) _).mp (median_source _)

theorem medianTimePast_source (headers : Array HeaderRecord) :
    SourceMedianTime headers.toList (medianTimePast headers) :=
  chronological_median headers.toList

private theorem target_sample (sample : List HeaderRecord) :
    match sample.mapM (fun header => decodeCompact header.nBits) with
    | none => ∃ header ∈ sample, decodeCompact header.nBits = none
    | some values => SourceTargetSum sample values.sum := by
  induction sample with
  | nil => simp [SourceTargetSum]
  | cons first rest ih =>
    cases decoded : decodeCompact first.nBits with
    | none => simp [List.mapM_cons, decoded]
    | some value =>
      cases mapped : rest.mapM (fun header => decodeCompact header.nBits) with
      | none =>
        rw [mapped] at ih
        obtain ⟨header, mem, invalid⟩ := ih
        have bad : ∃ header ∈ first :: rest, decodeCompact header.nBits = none :=
          ⟨header, List.mem_cons_of_mem _ mem, invalid⟩
        simpa [List.mapM_cons, decoded, mapped] using bad
      | some values =>
        rw [mapped] at ih
        have total : SourceTargetSum (first :: rest) (value + values.sum) := by
          refine ⟨?_, ?_⟩
          · intro header member
            rcases List.mem_cons.mp member with same | tail
            · subst header
              simp [decoded]
            · exact ih.1 header tail
          · simpa [decoded] using congrArg (value + ·) ih.2
        simpa [List.mapM_cons, decoded, mapped] using total

private theorem adjustedTargetBits_source (pow : Pow) (window spacing total recentTime earlierTime : Nat) :
    SourceAdjustedTarget pow window spacing total recentTime earlierTime
      (adjustedTargetBits pow window spacing total recentTime earlierTime) := by
  simp only [SourceAdjustedTarget, adjustedTargetBits]
  refine ⟨_, truncDiv_source _ (by decide), ?_⟩
  split
  · rename_i invalid
    exact Or.inl ⟨by simpa using invalid, rfl⟩
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_le] at valid
    exact Or.inr ⟨valid.1, valid.2, rfl⟩

private theorem retargetBits_source (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat)
    (long : averagingWindowAt consensus (parentHeight + 1) < headers.size) :
    SourceRetarget consensus ⟨parentHeight, headers.toList, candidateTime⟩
      (retargetBits consensus.pow (averagingWindowAt consensus (parentHeight + 1))
        (targetSpacingAt consensus (parentHeight + 1)) headers) := by
  let window := averagingWindowAt consensus (parentHeight + 1)
  let older := headers.toList.take (headers.size - window - 1 + 1)
  let sample := recent headers.toList window
  simp only [SourceRetarget, ← averagingWindowAt_refines_source, ← targetSpacingAt_refines_source]
  refine ⟨older, sample, retargetAncestors_from_array headers window long, ?_⟩
  rw [retargetBits, reverse_take_recent]
  change (∃ header ∈ sample, decodeCompact header.nBits = none) ∧ _ ∨ _
  have decodedSample := target_sample sample.reverse
  cases decoded : sample.reverse.mapM (fun header => decodeCompact header.nBits) with
  | none =>
    rw [decoded] at decodedSample
    exact Or.inl ⟨by simpa using decodedSample, rfl⟩
  | some values =>
    rw [decoded] at decodedSample
    refine Or.inr ⟨values.sum, medianTimePast headers, medianAt headers (headers.size - window - 1),
      ?_, medianTimePast_source headers, chronological_median older, ?_⟩
    · simpa [SourceTargetSum, List.map_reverse] using decodedSample
    · exact adjustedTargetBits_source _ _ _ _ _ _

private theorem minimum_gap_iff (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat) (parent : HeaderRecord)
    (selected : headers[headers.size - 1]? = some parent) :
    testnetMinimumDifficultyAt consensus parentHeight parent.time candidateTime = true ↔
      SourceMinimumDifficultyGap consensus ⟨parentHeight, headers.toList, candidateTime⟩ := by
  have last := (array_parent_matches headers).symm.trans selected
  simp only [testnetMinimumDifficultyAt, testnetMinimumDifficultyDelayAt_refines_source]
  cases delay : sourceTestnetMinimumDifficultyDelay consensus (parentHeight + 1) <;>
    cases start : consensus.pow.minDifficultyAfterParentHeight <;>
    simp [SourceMinimumDifficultyGap, start, delay, last]

/-- The actual calculator establishes the chronological relation, including
failure outcomes. The theorem does not authenticate the supplied context. -/
theorem expectedBitsAt_sound (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat) :
    SourceDifficulty consensus ⟨parentHeight, headers.toList, candidateTime⟩
      (expectedBitsAt consensus parentHeight headers candidateTime) := by
  let context : DifficultyContext := ⟨parentHeight, headers.toList, candidateTime⟩
  by_cases fixed : consensus.pow.noRetargeting = true
  · simpa [expectedBitsAt, fixed] using
      (SourceDifficulty.limit (consensus := consensus) (context := context) (Or.inl fixed))
  cases parent : headers[headers.size - 1]? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp ((array_parent_matches headers).symm.trans parent)
    have short : context.ancestors.length ≤ sourceAveragingWindow consensus (context.parentHeight + 1) := by
      simp [context, empty]
    simpa [expectedBitsAt, fixed, parent] using
      (SourceDifficulty.limit (consensus := consensus) (context := context) (Or.inr (Or.inl short)))
  | some last =>
    have gap := minimum_gap_iff consensus parentHeight headers candidateTime last parent
    by_cases late : testnetMinimumDifficultyAt consensus parentHeight last.time candidateTime = true
    · simpa [expectedBitsAt, fixed, parent, late] using
        (SourceDifficulty.limit (consensus := consensus) (context := context) (Or.inr (Or.inr (gap.mp late))))
    by_cases short : headers.size ≤ averagingWindowAt consensus (parentHeight + 1)
    · have shortSource : context.ancestors.length ≤ sourceAveragingWindow consensus (context.parentHeight + 1) := by
        simpa [context, averagingWindowAt_refines_source] using short
      simpa [expectedBitsAt, fixed, parent, late, short] using
        (SourceDifficulty.limit (consensus := consensus) (context := context) (Or.inr (Or.inl shortSource)))
    have ordinary : ¬ SourceDifficultyLimit consensus context := by
      rintro (bad | bad | bad)
      · exact fixed bad
      · exact short (by simpa [context, averagingWindowAt_refines_source] using bad)
      · exact late (gap.mpr bad)
    simpa [expectedBitsAt, fixed, parent, late, short] using
      (SourceDifficulty.retarget ordinary (retargetBits_source consensus parentHeight headers candidateTime
        (Nat.lt_of_not_ge short)))

private theorem sourceAdjustedTarget_unique {pow : Pow}
    {window spacing total recentTime earlierTime : Nat} {a b : Option Nat}
    (first : SourceAdjustedTarget pow window spacing total recentTime earlierTime a)
    (second : SourceAdjustedTarget pow window spacing total recentTime earlierTime b) : a = b := by
  obtain ⟨p, dampingP, resultP⟩ := first
  obtain ⟨q, dampingQ, resultQ⟩ := second
  have same := sourceTruncQuotient_unique dampingP dampingQ
  subst q
  rcases resultP with ⟨invalid, rfl⟩ | ⟨span, bounded, rfl⟩ <;>
    rcases resultQ with ⟨invalid', rfl⟩ | ⟨span', bounded', rfl⟩
  · rfl
  · exact (invalid.elim (Int.not_le_of_gt span') (Int.not_le_of_gt bounded')).elim
  · exact (invalid'.elim (Int.not_le_of_gt span) (Int.not_le_of_gt bounded)).elim
  · rfl

private theorem sourceRetarget_unique {consensus : Consensus} {context : DifficultyContext}
    {a b : Option Nat} (first : SourceRetarget consensus context a)
    (second : SourceRetarget consensus context b) : a = b := by
  obtain ⟨olderA, sampleA, windowA, resultA⟩ := first
  obtain ⟨olderB, sampleB, windowB, resultB⟩ := second
  obtain ⟨olderEq, sampleEq⟩ := retargetAncestors_unique windowA windowB
  subst olderB
  subst sampleB
  rcases resultA with ⟨⟨badA, memA, noneA⟩, rfl⟩ | ⟨sumA, parentA, earlierA, validA, medA, oldA, adjustedA⟩ <;>
    rcases resultB with ⟨⟨badB, memB, noneB⟩, rfl⟩ | ⟨sumB, parentB, earlierB, validB, medB, oldB, adjustedB⟩
  · rfl
  · have valid := validB.1 badA memA
    simp [noneA] at valid
  · have valid := validA.1 badB memB
    simp [noneB] at valid
  · have sumEq := validA.2.trans validB.2.symm
    have parentEq := sourceMedian_unique medA medB
    have earlierEq := sourceMedian_unique oldA oldB
    subst sumB
    subst parentB
    subst earlierB
    exact sourceAdjustedTarget_unique adjustedA adjustedB

private theorem sourceDifficultyLimit_recent_iff (consensus : Consensus) (context : DifficultyContext)
    (fits :
      sourceAveragingWindow consensus (context.parentHeight + 1) + medianTimeWindow ≤
        historicalHeaderCapacity) :
    SourceDifficultyLimit consensus
      { context with ancestors := recent context.ancestors historicalHeaderCapacity } ↔
      SourceDifficultyLimit consensus context := by
  have medianPositive : 0 < medianTimeWindow := by decide
  have windowBounded :
      sourceAveragingWindow consensus (context.parentHeight + 1) < historicalHeaderCapacity := by
    omega
  have capacityPositive : 0 < historicalHeaderCapacity := by omega
  unfold SourceDifficultyLimit SourceMinimumDifficultyGap
  rw [recent_length_le_iff context.ancestors
    (sourceAveragingWindow consensus (context.parentHeight + 1)) historicalHeaderCapacity
    windowBounded]
  rw [recent_getLast?_eq context.ancestors historicalHeaderCapacity capacityPositive]

private theorem sourceRetarget_recent_iff (consensus : Consensus) (context : DifficultyContext)
    (result : Option Nat)
    (fits :
      sourceAveragingWindow consensus (context.parentHeight + 1) + medianTimeWindow ≤
        historicalHeaderCapacity) :
    SourceRetarget consensus
      { context with ancestors := recent context.ancestors historicalHeaderCapacity } result ↔
      SourceRetarget consensus context result := by
  let height := context.parentHeight + 1
  let window := sourceAveragingWindow consensus height
  have windowFits : window + medianTimeWindow ≤ historicalHeaderCapacity := by
    simpa [window, height] using fits
  have windowBounded : window ≤ historicalHeaderCapacity := by omega
  have medianBounded : medianTimeWindow ≤ historicalHeaderCapacity := by omega
  have olderMedianBounded : medianTimeWindow ≤ historicalHeaderCapacity - window := by omega
  have medianPositive : 0 < medianTimeWindow := by decide
  unfold SourceRetarget
  constructor
  · rintro ⟨cachedOlder, sample, cachedAncestors, outcomes⟩
    rcases cachedAncestors with ⟨cachedSplit, cachedOlderNonempty, sampleLength⟩
    change recent context.ancestors historicalHeaderCapacity = cachedOlder ++ sample at cachedSplit
    change sample.length = window at sampleLength
    have sampleFromCached :
        sample = recent (recent context.ancestors historicalHeaderCapacity) window := by
      calc
        sample = recent (cachedOlder ++ sample) window := by
          simpa [sampleLength] using (recent_append cachedOlder sample).symm
        _ = recent (recent context.ancestors historicalHeaderCapacity) window := by
          rw [← cachedSplit]
    have sampleFromHistory : sample = recent context.ancestors window :=
      sampleFromCached.trans
        (recent_recent context.ancestors window historicalHeaderCapacity windowBounded)
    let fullOlder := context.ancestors.take (context.ancestors.length - window)
    have fullSplit : context.ancestors = fullOlder ++ sample := by
      calc
        context.ancestors =
            context.ancestors.take (context.ancestors.length - window) ++
              context.ancestors.drop (context.ancestors.length - window) :=
          (List.take_append_drop _ _).symm
        _ = fullOlder ++ recent context.ancestors window := by rfl
        _ = fullOlder ++ sample := by rw [← sampleFromHistory]
    have cachedLong : window < (recent context.ancestors historicalHeaderCapacity).length := by
      rw [cachedSplit, List.length_append, sampleLength]
      have cachedOlderPositive : 0 < cachedOlder.length :=
        List.length_pos_iff.mpr cachedOlderNonempty
      omega
    have cacheLengthLe : (recent context.ancestors historicalHeaderCapacity).length ≤
        context.ancestors.length := by
      rw [recent_length]
      exact Nat.min_le_left _ _
    have fullLong : window < context.ancestors.length :=
      Nat.lt_of_lt_of_le cachedLong cacheLengthLe
    have fullOlderNonempty : fullOlder ≠ [] := by
      intro empty
      have fullOlderLength : fullOlder.length = context.ancestors.length - window := by
        dsimp [fullOlder]
        rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
      simp only [empty, List.length_nil] at fullOlderLength
      omega
    have cacheFromFull :
        recent context.ancestors historicalHeaderCapacity =
          recent fullOlder (historicalHeaderCapacity - window) ++ sample := by
      calc
        recent context.ancestors historicalHeaderCapacity =
            recent (fullOlder ++ sample) historicalHeaderCapacity := by rw [fullSplit]
        _ = recent fullOlder (historicalHeaderCapacity - window) ++ sample :=
          recent_append_window fullOlder sample window historicalHeaderCapacity sampleLength
            windowBounded
    have cachedOlderEq :
        cachedOlder = recent fullOlder (historicalHeaderCapacity - window) := by
      apply (List.append_left_inj sample).mp
      calc
        cachedOlder ++ sample =
            recent context.ancestors historicalHeaderCapacity := cachedSplit.symm
        _ = recent fullOlder (historicalHeaderCapacity - window) ++ sample := cacheFromFull
    refine ⟨fullOlder, sample, ⟨fullSplit, fullOlderNonempty, sampleLength⟩, ?_⟩
    rcases outcomes with ⟨invalid, absent⟩ |
      ⟨total, parentMedian, olderMedian, targets, parentMedianProof, olderMedianProof, adjusted⟩
    · exact Or.inl ⟨invalid, absent⟩
    · refine Or.inr ⟨total, parentMedian, olderMedian, targets, ?_, ?_, adjusted⟩
      · unfold SourceMedianTime at parentMedianProof ⊢
        rw [recent_recent context.ancestors medianTimeWindow historicalHeaderCapacity
          medianBounded] at parentMedianProof
        exact parentMedianProof
      · unfold SourceMedianTime at olderMedianProof ⊢
        rw [cachedOlderEq] at olderMedianProof
        rw [recent_recent fullOlder medianTimeWindow
          (historicalHeaderCapacity - window) olderMedianBounded] at olderMedianProof
        exact olderMedianProof
  · rintro ⟨fullOlder, sample, fullAncestors, outcomes⟩
    rcases fullAncestors with ⟨fullSplit, fullOlderNonempty, sampleLength⟩
    let cachedOlder := recent fullOlder (historicalHeaderCapacity - window)
    have cachedSplit :
        recent context.ancestors historicalHeaderCapacity = cachedOlder ++ sample := by
      calc
        recent context.ancestors historicalHeaderCapacity =
            recent (fullOlder ++ sample) historicalHeaderCapacity := by rw [fullSplit]
        _ = recent fullOlder (historicalHeaderCapacity - window) ++ sample :=
          recent_append_window fullOlder sample window historicalHeaderCapacity sampleLength
            windowBounded
        _ = cachedOlder ++ sample := by rfl
    have olderCapacityPositive : 0 < historicalHeaderCapacity - window := by omega
    have cachedOlderNonempty : cachedOlder ≠ [] :=
      recent_ne_nil fullOlder (historicalHeaderCapacity - window) fullOlderNonempty
        olderCapacityPositive
    refine ⟨cachedOlder, sample, ⟨cachedSplit, cachedOlderNonempty, sampleLength⟩, ?_⟩
    rcases outcomes with ⟨invalid, absent⟩ |
      ⟨total, parentMedian, olderMedian, targets, parentMedianProof, olderMedianProof, adjusted⟩
    · exact Or.inl ⟨invalid, absent⟩
    · refine Or.inr ⟨total, parentMedian, olderMedian, targets, ?_, ?_, adjusted⟩
      · unfold SourceMedianTime at parentMedianProof ⊢
        rw [recent_recent context.ancestors medianTimeWindow historicalHeaderCapacity
          medianBounded]
        exact parentMedianProof
      · unfold SourceMedianTime at olderMedianProof ⊢
        rw [recent_recent fullOlder medianTimeWindow
          (historicalHeaderCapacity - window) olderMedianBounded]
        exact olderMedianProof

/-- Retaining the chronological cache preserves every outcome of the source
difficulty relation, including its limit and failure cases. -/
theorem sourceDifficulty_recent_iff (consensus : Consensus) (context : DifficultyContext)
    (result : Option Nat)
    (fits :
      sourceAveragingWindow consensus (context.parentHeight + 1) + medianTimeWindow ≤
        historicalHeaderCapacity) :
    SourceDifficulty consensus
      { context with ancestors := recent context.ancestors historicalHeaderCapacity } result ↔
      SourceDifficulty consensus context result := by
  constructor
  · intro cached
    cases cached with
    | limit cachedLimit =>
        exact .limit ((sourceDifficultyLimit_recent_iff consensus context fits).mp cachedLimit)
    | retarget cachedOrdinary cachedRetarget =>
        refine .retarget ?_ ((sourceRetarget_recent_iff consensus context result fits).mp cachedRetarget)
        intro fullLimit
        exact cachedOrdinary ((sourceDifficultyLimit_recent_iff consensus context fits).mpr fullLimit)
  · intro full
    cases full with
    | limit fullLimit =>
        exact .limit ((sourceDifficultyLimit_recent_iff consensus context fits).mpr fullLimit)
    | retarget fullOrdinary fullRetarget =>
        refine .retarget ?_ ((sourceRetarget_recent_iff consensus context result fits).mpr fullRetarget)
        intro cachedLimit
        exact fullOrdinary ((sourceDifficultyLimit_recent_iff consensus context fits).mp cachedLimit)

/-- Uniqueness follows from chronology, the rank property and the signed
quotient, without calling the executable retarget. -/
theorem sourceDifficulty_deterministic {consensus : Consensus} {context : DifficultyContext}
    {a b : Option Nat} (first : SourceDifficulty consensus context a)
    (second : SourceDifficulty consensus context b) : a = b := by
  cases first with
  | limit limitA =>
    cases second with
    | limit => rfl
    | retarget outside _ => exact (outside limitA).elim
  | retarget outside regularA =>
    cases second with
    | limit limitB => exact (outside limitB).elim
    | retarget _ regularB => exact sourceRetarget_unique regularA regularB

/-- Converse for the same supplied context; it does not assume a successful
computation, valid encoding, or accepted ancestry. -/
theorem expectedBitsAt_complete (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat) {result : Option Nat}
    (source : SourceDifficulty consensus ⟨parentHeight, headers.toList, candidateTime⟩ result) :
    expectedBitsAt consensus parentHeight headers candidateTime = result :=
  sourceDifficulty_deterministic (expectedBitsAt_sound consensus parentHeight headers candidateTime) source

theorem DifficultyInput.calculate_sound (input : DifficultyInput) (consensus : Consensus) :
    SourceDifficulty consensus input.sourceContext (input.calculate consensus) :=
  expectedBitsAt_sound consensus input.parentHeight input.headers input.candidateTime

theorem DifficultyInput.calculate_complete (input : DifficultyInput) (consensus : Consensus)
    {result : Option Nat} (source : SourceDifficulty consensus input.sourceContext result) :
    input.calculate consensus = result :=
  expectedBitsAt_complete consensus input.parentHeight input.headers input.candidateTime source

/-- Every supported legacy configuration and the fixed NU7 window fit the
retained chronology together with the independent older median. -/
theorem sourceAveragingWindow_fits_capacity (consensus : Consensus) (height : Nat)
    (legacyWindow : consensus.pow.averagingWindow = 17) :
    sourceAveragingWindow consensus height + medianTimeWindow ≤ historicalHeaderCapacity := by
  unfold sourceAveragingWindow
  split
  · decide
  · rw [legacyWindow]
    decide

/-- Profile validation fixes the inherited difficulty window, so its
candidate-selected legacy and NU7 windows both satisfy cache capacity. -/
theorem validDeployment_sourceAveragingWindow_fits_capacity (profile : Profile) (height : Nat)
    (valid : validDeployment profile = true) :
    sourceAveragingWindow profile.consensus height + medianTimeWindow ≤
      historicalHeaderCapacity := by
  apply sourceAveragingWindow_fits_capacity
  simp only [validDeployment, Bool.and_eq_true, decide_eq_true_eq] at valid
  omega

/-- Cache provenance lets a caller relate the public calculator to the
complete supplied chronology. The provenance is not an ancestry claim. -/
theorem DifficultyInput.calculate_derivedFrom_iff (input : DifficultyInput) (consensus : Consensus)
    (history : List HeaderRecord) (result : Option Nat)
    (derived : input.sourceContext.DerivedFrom history)
    (fits :
      sourceAveragingWindow consensus (input.parentHeight + 1) + medianTimeWindow ≤
        historicalHeaderCapacity) :
    input.calculate consensus = result ↔
      SourceDifficulty consensus { input.sourceContext with ancestors := history } result := by
  have cachedContext :
      { input.sourceContext with ancestors := recent history historicalHeaderCapacity } =
        input.sourceContext := by
    exact congrArg (fun ancestors => DifficultyContext.mk input.parentHeight ancestors input.candidateTime)
      derived.2.symm
  have cacheIff :=
    sourceDifficulty_recent_iff consensus
      { input.sourceContext with ancestors := history } result fits
  change
    SourceDifficulty consensus
      { input.sourceContext with ancestors := recent history historicalHeaderCapacity } result ↔
        SourceDifficulty consensus { input.sourceContext with ancestors := history } result at cacheIff
  rw [cachedContext] at cacheIff
  constructor
  · intro calculated
    exact cacheIff.mp (calculated ▸ input.calculate_sound consensus)
  · intro source
    exact input.calculate_complete consensus (cacheIff.mpr source)

/-- Under the cache bound, the source threshold refers to candidate height,
not the cache's capacity. Outside this representation invariant difficulty
is specified only for the supplied records. -/
theorem difficultyShortHistory_iff_height (context : DifficultyContext) (window : Nat)
    (sized : context.WellSized) (fits : window < historicalHeaderCapacity) :
    context.ancestors.length ≤ window ↔ context.parentHeight + 1 ≤ window := by
  rw [DifficultyContext.WellSized] at sized
  rw [sized]
  by_cases cap : context.parentHeight + 1 ≤ historicalHeaderCapacity
  · rw [Nat.min_eq_left cap]
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem sourceDifficulty_invalid_target {consensus : Consensus} {context : DifficultyContext}
    {older sample : List HeaderRecord}
    (ordinary : ¬ SourceDifficultyLimit consensus context)
    (window : RetargetAncestors context.ancestors (sourceAveragingWindow consensus (context.parentHeight + 1)) older sample)
    (invalid : ∃ header ∈ sample, decodeCompact header.nBits = none) :
    SourceDifficulty consensus context none :=
  .retarget ordinary ⟨older, sample, window, Or.inl ⟨invalid, rfl⟩⟩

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
