module

public import Zcash.Accounting.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Accounting.Historical Zcash.Network.Historical Zcash.Upgrades.Historical

private theorem moneyRange_complete {consensus : Consensus} {value : Int}
    (source : SourceMoney consensus value) : moneyRange consensus value = true := by
  simpa [moneyRange, SourceMoney] using source

private theorem signedMoneyRange_complete {consensus : Consensus} {value : Int}
    (source : SourceSignedMoney consensus value) : signedMoneyRange consensus value = true := by
  simpa [signedMoneyRange, SourceSignedMoney] using source

private theorem checkedAdd_complete {consensus : Consensus} {left right : Int}
    (leftBound : SourceMoney consensus left) (rightBound : SourceMoney consensus right)
    (totalBound : SourceMoney consensus (left + right)) :
    checkedAdd consensus left right = some (left + right) := by
  simp [checkedAdd, moneyRange_complete leftBound, moneyRange_complete rightBound,
    moneyRange_complete totalBound]

private theorem checkedSignedSub_complete {consensus : Consensus} {left right : Int}
    (leftBound : SourceSignedMoney consensus left) (rightBound : SourceSignedMoney consensus right)
    (totalBound : SourceSignedMoney consensus (left - right)) :
    checkedSignedSub consensus left right = some (left - right) := by
  simp [checkedSignedSub, signedMoneyRange_complete leftBound, signedMoneyRange_complete rightBound,
    signedMoneyRange_complete totalBound]

private theorem checkedSignedAdd_complete {consensus : Consensus} {left right : Int}
    (leftBound : SourceSignedMoney consensus left) (rightBound : SourceSignedMoney consensus right)
    (totalBound : SourceSignedMoney consensus (left + right)) :
    checkedSignedAdd consensus left right = some (left + right) := by
  simp [checkedSignedAdd, signedMoneyRange_complete leftBound, signedMoneyRange_complete rightBound,
    signedMoneyRange_complete totalBound]

private theorem checkedLockboxDebits_complete (consensus : Consensus)
    (disbursements : List LockboxDisbursement) {total result : Int}
    (trace : SourceCheckedDeferredDebits consensus total disbursements result) :
    checkedSubtractLockboxDisbursements consensus total disbursements = some result := by
  induction disbursements generalizing total with
  | nil =>
      change result = total at trace
      simp [checkedSubtractLockboxDisbursements, trace]
  | cons disbursement rest ih =>
      obtain ⟨totalBound, debitBound, nextBound, continued⟩ := trace
      simp [checkedSubtractLockboxDisbursements,
        checkedSignedSub_complete totalBound debitBound nextBound, ih continued]

/-- The ordered source debit trace realizes the same signed deferred delta. -/
theorem checkedDeferredNetChange_complete {consensus : Consensus} {height : Nat}
    {totalSubsidy : Int} (source : SourceCheckedDeferredNetChange consensus height totalSubsidy) :
    checkedDeferredNetChange (rewardsAt consensus height) consensus height totalSubsidy =
      some (sourceDeferredNetChange consensus height totalSubsidy) := by
  unfold checkedDeferredNetChange
  rw [source_deferred_contribution_matches,
    ite_eq_left (signedMoneyRange_complete source.1)]
  apply checkedLockboxDebits_complete
  exact source.2

private theorem sourceMoney_div_nat {consensus : Consensus} {value : Int}
    (bound : SourceMoney consensus value) (divisor : Nat) :
    SourceMoney consensus (value / divisor) :=
  ⟨Int.ediv_nonneg bound.1 (Int.natCast_nonneg divisor),
    Int.le_trans (Int.ediv_le_self divisor bound.1) bound.2⟩

private theorem sourceBlockSubsidy_bounded (consensus : Consensus) (height : Nat)
    (maximum : SourceMoney consensus consensus.subsidy.maxSubsidy) :
    SourceMoney consensus (sourceBlockSubsidy consensus height) := by
  have slowStart (count : Int) (nonnegative : 0 ≤ count)
      (within : count ≤ (consensus.subsidy.slowStartInterval : Int))
      (positive : 0 < (consensus.subsidy.slowStartInterval : Int)) :
      SourceMoney consensus (consensus.subsidy.maxSubsidy / consensus.subsidy.slowStartInterval * count) := by
    have quotient := Int.ediv_nonneg maximum.1 (Int.le_of_lt positive)
    exact ⟨Int.mul_nonneg quotient nonnegative,
      Int.le_trans (Int.mul_le_mul_of_nonneg_left within quotient)
        (Int.le_trans (Int.ediv_mul_le _ (Int.ne_of_gt positive)) maximum.2)⟩
  unfold sourceBlockSubsidy
  dsimp only
  split
  · rename_i beforeShift
    exact slowStart height (by omega) (by omega) (by omega)
  · split
    · rename_i beforeEnd
      exact slowStart ((height : Int) + 1) (by omega) (by omega) (by omega)
    · split
      · exact ⟨Int.le_refl 0, Int.le_trans maximum.1 maximum.2⟩
      · apply sourceMoney_div_nat
        have postBlossom := sourceMoney_div_nat maximum 2
        split
        · split
          · split
            · exact sourceMoney_div_nat postBlossom nu7SpacingRatio
            · exact postBlossom
          · exact postBlossom
        · exact maximum

private theorem deployment_reward_parameters {profile : Profile}
    (deployment : validDeployment profile = true) :
    SourceMoney profile.consensus profile.consensus.subsidy.maxSubsidy ∧
      validNu7Parameters profile.consensus = true := by
  simp only [validDeployment, Bool.and_eq_true, decide_eq_true_eq] at deployment
  obtain ⟨⟨⟨⟨⟨⟨⟨_, maxNonneg⟩, maxBound⟩, _⟩, _⟩, _⟩, parameters⟩, _⟩ := deployment
  exact ⟨⟨maxNonneg, maxBound⟩, parameters⟩

private theorem selectedNsmSchedule_valid (consensus : Consensus) (height : Nat)
    (parametersValid : validNu7Parameters consensus = true) :
    nsmScheduleValid (rewardsAt consensus height) consensus = true := by
  cases parameters : consensus.nu7 <;> cases activation : consensus.activations.nu7 <;>
    simp_all [nsmScheduleValid, rewardsAt, emissionAt]

private theorem checkedPreNsmResult_complete {consensus : Consensus} {scheduled fees : Int}
    (scheduledBound : SourceMoney consensus scheduled) (feesBound : SourceMoney consensus fees) :
    checkedPreNsmResult consensus scheduled fees = some (scheduled, ⟨fees, 0, 0, 0⟩) := by
  have zeroBound : SourceMoney consensus 0 := ⟨Int.le_refl 0, Int.le_trans feesBound.1 feesBound.2⟩
  have added : checkedAdd consensus scheduled 0 = some scheduled := by
    simpa only [Int.add_zero] using checkedAdd_complete scheduledBound zeroBound
      (by simpa only [Int.add_zero] using scheduledBound)
  have subtracted : checkedSub consensus fees 0 = some fees := by
    simp [checkedSub, moneyRange_complete feesBound, moneyRange_complete zeroBound]
  simp [checkedPreNsmResult, added, subtracted]

private theorem sourceNsmInactive_values (consensus : Consensus) (height : Nat)
    (fees parentReserve : Int) (inactive : sourceNsmActive consensus height = false) :
    sourceTotalBlockSubsidy consensus height parentReserve = sourceBlockSubsidy consensus height ∧
      sourceNsmExpectedChange consensus height fees parentReserve = ⟨fees, 0, 0, 0⟩ := by
  have noReissuance : sourceNsmReissuanceActive consensus height = false := by
    cases parameters : consensus.nu7 <;> simp [sourceNsmReissuanceActive, parameters, inactive]
  cases parameters : consensus.nu7 <;> cases activation : consensus.activations.nu7 <;>
    simp_all [sourceTotalBlockSubsidy, sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
      sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance, nsmAdditionalSubsidy,
      sourceNsmActive, sourceActiveAt, Nat.not_le]
  constructor <;> intro lower <;> omega

private theorem checkedNsmAccounting_inactive (consensus : Consensus) (height : Nat)
    (fees parentReserve : Int) (inactive : sourceNsmActive consensus height = false)
    (parent : SourceNsmParentReserve consensus height parentReserve)
    (schedule : nsmScheduleValid (rewardsAt consensus height) consensus = true) :
    checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve =
      checkedPreNsmResult consensus (sourceBlockSubsidy consensus height) fees := by
  rw [source_block_subsidy_matches]
  cases parameters : consensus.nu7 with
  | none =>
      have zero : parentReserve = 0 := by simpa [SourceNsmParentReserve, parameters] using parent
      simp [checkedNsmAccounting, schedule, parameters, zero]
  | some configured =>
      cases scheduled : consensus.activations.nu7 with
      | none => simp [SourceNsmParentReserve, parameters, scheduled] at parent
      | some activation =>
          have before : height < activation := by
            simpa [sourceNsmActive, sourceActiveAt, parameters, scheduled, Nat.not_le] using inactive
          have zero : parentReserve = 0 := by
            simpa [SourceNsmParentReserve, parameters, scheduled, Nat.le_of_lt before] using parent
          simp [checkedNsmAccounting, schedule, parameters, scheduled, before, zero]

private theorem checkedNsmAccounting_active (consensus : Consensus) (height : Nat)
    (fees parentReserve : Int) (active : sourceNsmActive consensus height = true)
    (parent : SourceNsmParentReserve consensus height parentReserve)
    (schedule : nsmScheduleValid (rewardsAt consensus height) consensus = true) :
    checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve =
      checkedNsmResult consensus (sourceBlockSubsidy consensus height) fees
        (sourceNsmLogicalParentReserve consensus height parentReserve)
        (sourceNsmNumerator consensus) (sourceNsmReissuanceActive consensus height) := by
  rw [source_block_subsidy_matches, ← nsm_reissuance_active_matches_source]
  cases parameters : consensus.nu7 with
  | none => simp [sourceNsmActive, parameters] at active
  | some configured =>
      cases scheduled : consensus.activations.nu7 with
      | none => simp [sourceNsmActive, parameters, scheduled] at active
      | some activation =>
          have lower : activation ≤ height := by
            simpa [sourceNsmActive, sourceActiveAt, parameters, scheduled] using active
          have notBefore := Nat.not_lt.mpr lower
          by_cases atActivation : height = activation
          · subst height
            have zero : parentReserve = 0 := by
              simpa [SourceNsmParentReserve, parameters, scheduled] using parent
            simp [checkedNsmAccounting, schedule, parameters, scheduled, zero, sourceNsmNumerator,
              nsmLogicalParentReserve, sourceNsmLogicalParentReserve]
          · simp [checkedNsmAccounting, schedule, parameters, scheduled, notBefore, atActivation,
              sourceNsmNumerator, sourceNsmLogicalParentReserve]

private theorem sourceNsmTransition_reward_bounds {consensus : Consensus}
    {fees logicalParentReserve : Int} {numerator : Nat} {reissue : Bool} {change : NsmChange}
    (transition : SourceNsmTransition consensus.subsidy.maxMoney fees logicalParentReserve
      numerator reissue change) :
    SourceMoney consensus change.minerFees ∧ SourceMoney consensus change.additionalSubsidy := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, miner, additional, _⟩, rfl⟩ := transition
  exact ⟨miner, additional⟩

private theorem checkedNsmAccounting_complete {consensus : Consensus} {height : Nat}
    {fees parentReserve : Int} (parameters : validNu7Parameters consensus = true)
    (scheduledBound : SourceMoney consensus (sourceBlockSubsidy consensus height))
    (source : SourceNsmAccounting consensus height fees parentReserve
      (sourceTotalBlockSubsidy consensus height parentReserve)
      (sourceNsmExpectedChange consensus height fees parentReserve))
    (available : SourceMoney consensus
      (sourceTotalBlockSubsidy consensus height parentReserve + sourceMinerFees consensus height fees)) :
    let total := sourceTotalBlockSubsidy consensus height parentReserve
    let change := sourceNsmExpectedChange consensus height fees parentReserve
    checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve =
        some (total, change) ∧ SourceMoney consensus total ∧ SourceMoney consensus change.minerFees := by
  dsimp only
  have schedule := selectedNsmSchedule_valid consensus height parameters
  cases active : sourceNsmActive consensus height with
  | false =>
      have preActivation : SourceMoney consensus fees ∧
          SourceMoney consensus (sourceBlockSubsidy consensus height) := by
        simpa only [active, Bool.false_eq_true, ite_false] using source.2.2.2
      have feesBound := preActivation.1
      obtain ⟨total, change⟩ := sourceNsmInactive_values consensus height fees parentReserve active
      rw [checkedNsmAccounting_inactive consensus height fees parentReserve active source.1 schedule,
        total, change]
      exact ⟨checkedPreNsmResult_complete scheduledBound feesBound, scheduledBound, feesBound⟩
  | true =>
      let total := sourceTotalBlockSubsidy consensus height parentReserve
      let change := sourceNsmExpectedChange consensus height fees parentReserve
      have transition : SourceNsmTransition consensus.subsidy.maxMoney fees
          (sourceNsmLogicalParentReserve consensus height parentReserve) (sourceNsmNumerator consensus)
          (sourceNsmReissuanceActive consensus height) change := by
        simpa only [active, ite_true] using source.2.2.2
      obtain ⟨minerBound, additionalBound⟩ := sourceNsmTransition_reward_bounds transition
      have totalEq : total = sourceBlockSubsidy consensus height + change.additionalSubsidy := rfl
      have totalBound : SourceMoney consensus total :=
        ⟨by rw [totalEq]; exact Int.add_nonneg scheduledBound.1 additionalBound.1,
          Int.le_trans (Int.le_add_of_nonneg_right minerBound.1) available.2⟩
      have checkedTotal : checkedAdd consensus (sourceBlockSubsidy consensus height)
          change.additionalSubsidy = some total := by
        rw [totalEq]
        exact checkedAdd_complete scheduledBound additionalBound (totalEq ▸ totalBound)
      refine ⟨?_, totalBound, minerBound⟩
      change checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve =
        some (total, change)
      rw [checkedNsmAccounting_active consensus height fees parentReserve active source.1 schedule]
      simp [checkedNsmResult, sourceNsmTransition_checked _ _ _ _ _ _ transition, checkedTotal]

/-- Independent coinbase validity on a checked deployment realizes all arithmetic
stages, including NU7's logical parent reserve and the ordered lockbox debits. -/
theorem checkedCoinbaseClaimAndDelta_complete {profile : Profile} {height : Nat}
    {coinbaseValue fees parentReserve : Int} (deployment : validDeployment profile = true)
    (source : SourceCheckedCoinbaseClaim profile.consensus height coinbaseValue fees parentReserve) :
    checkedCoinbaseClaimAndDelta (rewardsAt profile.consensus height) profile.consensus height
      coinbaseValue fees parentReserve = some {
        claim := true
        deferredNetChange := sourceDeferredNetChange profile.consensus height
          (sourceTotalBlockSubsidy profile.consensus height parentReserve)
        totalSubsidy := sourceTotalBlockSubsidy profile.consensus height parentReserve
        nextNsmValueBalance := sourceNextNsmValueBalance profile.consensus height parentReserve fees
      } := by
  obtain ⟨maximum, parameters⟩ := deployment_reward_parameters deployment
  obtain ⟨accounting, totalBound, minerBound⟩ := checkedNsmAccounting_complete parameters
    (sourceBlockSubsidy_bounded profile.consensus height maximum) source.nsm source.availableBound
  have deferred := checkedDeferredNetChange_complete source.deferred
  have signed := checkedSignedAdd_complete source.coinbaseBound source.deltaBound source.claimedBound
  have minerFeesBound : SourceMoney profile.consensus (sourceMinerFees profile.consensus height fees) :=
    minerBound
  have available := checkedAdd_complete totalBound minerFeesBound source.availableBound
  have claim := (coinbaseClaim_source profile.consensus height coinbaseValue fees parentReserve).mpr source.claim
  simp [checkedCoinbaseClaimAndDelta, accounting, deferred, signed, available, claim,
    sourceNsmExpectedChange]

end Zcash.Validation.Historical
