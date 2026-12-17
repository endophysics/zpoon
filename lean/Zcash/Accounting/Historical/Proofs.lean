module

public import Zcash.Accounting.Historical.Exec
public import Zcash.Accounting.Historical.Spec
public import Zcash.Upgrades.Historical

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Accounting.Historical

theorem checkedChainPoolsAt_source (profile : Profile) (height : Nat) :
    checkedChainPoolsAt profile height = true ↔ SourceZebraPoolScope profile height := by
  simp only [checkedChainPoolsAt, SourceZebraPoolScope, Bool.and_eq_true, activeAt, sourceActiveAt]

theorem signedPoolAmounts_source (consensus : Consensus) (transparent sprout sapling orchard ironwood : Int) :
    signedPoolAmounts consensus transparent sprout sapling orchard ironwood = true ↔
      SourceSignedPoolAmounts consensus transparent sprout sapling orchard ironwood := by
  simp [signedPoolAmounts, signedMoneyRange, SourceSignedPoolAmounts, SourceSignedMoney, and_assoc]

/-- Zebra sums transaction value balances; the chain-delta fold sums
their negatives. The signed amount domain is unchanged by that choice. -/
theorem sourceSignedPoolAmounts_neg_iff (consensus : Consensus)
    (transparent sprout sapling orchard ironwood : Int) :
    SourceSignedPoolAmounts consensus (-transparent) (-sprout) (-sapling) (-orchard) (-ironwood) ↔
      SourceSignedPoolAmounts consensus transparent sprout sapling orchard ironwood := by
  have signed (value : Int) : SourceSignedMoney consensus (-value) ↔ SourceSignedMoney consensus value := by
    unfold SourceSignedMoney
    omega
  simp only [SourceSignedPoolAmounts, signed]

theorem source_block_subsidy_matches (consensus : Consensus) (height : Nat) :
    sourceBlockSubsidy consensus height =
      blockSubsidy (rewardsAt consensus height).emission consensus.subsidy height := by
  cases blossom : consensus.activations.blossom <;>
    cases parameters : consensus.nu7 <;>
      cases activation : consensus.activations.nu7 <;>
        simp [sourceBlockSubsidy, blockSubsidy, sourceHalving, halving, rewardsAt, emissionAt,
          blossomSpacingRatio, sourceActiveAt, activeAt, blossom, parameters, activation]

theorem source_founders_payment_matches (consensus : Consensus) (height : Nat) :
    sourceFoundersPayment consensus height =
      foundersPayment (rewardsAt consensus height) consensus.subsidy height := by
  cases canopy : consensus.activations.canopy <;>
    cases blossom : consensus.activations.blossom <;>
      cases parameters : consensus.nu7 <;>
        cases activation : consensus.activations.nu7 <;>
          simp [sourceFoundersPayment, foundersPayment, sourceLastFoundersHeight,
            lastFoundersHeight, sourceHalvingHeight, halvingHeight, source_block_subsidy_matches,
            rewardsAt, emissionAt, blossomSpacingRatio, sourceActiveAt, activeAt,
            canopy, blossom, parameters, activation] <;> rfl

theorem source_nsm_logical_parent_activation (consensus : Consensus) (height : Nat)
    (storedReserve : Int) (parameters : Nu7Parameters) (activation : Nat)
    (scheduled : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (heightIsActivation : height = activation) :
    sourceNsmLogicalParentReserve consensus height storedReserve =
      parameters.initialNsmValueBalance := by
  simp [sourceNsmLogicalParentReserve, scheduled, atActivation, heightIsActivation]

theorem source_next_nsm_value_balance_before_activation (consensus : Consensus) (height : Nat)
    (storedReserve fees : Int) (parameters : Nu7Parameters) (activation : Nat)
    (scheduled : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (before : height < activation) :
    sourceNextNsmValueBalance consensus height storedReserve fees = 0 := by
  simp [sourceNextNsmValueBalance, scheduled, atActivation, before]

/-- Stored reserve recurrence from activation onward. The logical-parent term
is the seed at activation and the materialized parent thereafter. -/
theorem source_next_nsm_value_balance_active (consensus : Consensus) (height : Nat)
    (storedReserve fees : Int) (parameters : Nu7Parameters) (activation : Nat)
    (scheduled : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (active : activation ≤ height) :
    sourceNextNsmValueBalance consensus height storedReserve fees =
      sourceNsmLogicalParentReserve consensus height storedReserve -
        sourceAdditionalBlockSubsidy consensus height storedReserve +
          sourceNsmFeeContribution consensus height fees := by
  have notBefore : ¬ height < activation := Nat.not_lt.mpr active
  simp [sourceNextNsmValueBalance, sourceNsmReserveDebit, sourceNsmActive,
    sourceActiveAt, scheduled, atActivation, notBefore]

theorem nsm_active_matches_source (consensus : Consensus) (height : Nat) :
    nsmActive (rewardsAt consensus height) consensus height =
      sourceNsmActive consensus height := by
  cases parameters : consensus.nu7 <;> cases activation : consensus.activations.nu7 <;>
    simp [nsmActive, sourceNsmActive, rewardsAt, emissionAt, sourceActiveAt, activeAt,
      parameters, activation]

theorem nsm_reissuance_active_matches_source (consensus : Consensus) (height : Nat) :
    nsmReissuanceActive (rewardsAt consensus height) consensus height =
      sourceNsmReissuanceActive consensus height := by
  cases parameters : consensus.nu7 <;> cases activation : consensus.activations.nu7 <;>
    simp [nsmReissuanceActive, sourceNsmReissuanceActive, nsmActive, sourceNsmActive,
      rewardsAt, emissionAt, sourceActiveAt, activeAt, parameters, activation]

theorem source_nsm_expected_change_active (consensus : Consensus) (height : Nat)
    (fees storedReserve : Int) (parameters : Nu7Parameters) (activation : Nat)
    (scheduled : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (active : activation ≤ height) :
    sourceNsmExpectedChange consensus height fees storedReserve =
      sourceNsmChange fees (sourceNsmLogicalParentReserve consensus height storedReserve)
        (nsmFractionNumerator consensus) (sourceNsmReissuanceActive consensus height) := by
  have notBefore : ¬ height < activation := Nat.not_lt.mpr active
  simp [sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
    sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance, sourceNsmReserveDebit,
    sourceNsmActive, sourceNsmReissuanceActive, sourceNsmLogicalParentReserve,
    sourceNsmChange, nsmMinerFees, scheduled, atActivation, sourceActiveAt, active, notBefore]

private theorem nat_div_eq_one_of_eq {numerator denominator : Nat}
    (positive : 0 < denominator) (equal : numerator = denominator) :
    numerator / denominator = 1 := by
  rw [equal, Nat.div_self positive]

private theorem nat_div_ne_one_of_lt {numerator denominator : Nat}
    (below : numerator < denominator) : numerator / denominator ≠ 1 := by
  rw [Nat.div_eq_of_lt below]
  omega

private theorem sourceHalving_before_blossom (consensus : Consensus) (blossom height : Nat)
    (scheduled : consensus.activations.blossom = some blossom) (before : height < blossom) :
    sourceHalving consensus height =
      (height - consensus.subsidy.slowStartInterval / 2) /
        consensus.subsidy.preBlossomHalvingInterval := by
  simp [sourceHalving, sourceActiveAt, scheduled, Nat.not_le.mpr before]

private theorem sourceHalving_legacy_blossom (consensus : Consensus) (blossom height : Nat)
    (scheduled : consensus.activations.blossom = some blossom) (active : blossom ≤ height)
    (legacy : consensus.nu7 = none ∨ consensus.activations.nu7 = none) :
    sourceHalving consensus height =
      ((blossom - consensus.subsidy.slowStartInterval / 2) * 2 + (height - blossom)) /
        consensus.subsidy.postBlossomHalvingInterval := by
  rcases legacy with parameters | activation
  · simp [sourceHalving, sourceActiveAt, scheduled, active, parameters]
  · simp [sourceHalving, sourceActiveAt, scheduled, active, activation]

private theorem sourceHalving_nu7_before (consensus : Consensus) (blossom activation height : Nat)
    (scheduled : consensus.activations.blossom = some blossom)
    (parameters : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (afterBlossom : blossom ≤ height) (beforeActivation : height < activation) :
    sourceHalving consensus height =
      ((blossom - consensus.subsidy.slowStartInterval / 2) * 2 + (height - blossom)) /
        consensus.subsidy.postBlossomHalvingInterval := by
  simp [sourceHalving, sourceActiveAt, scheduled, parameters, atActivation, afterBlossom,
    Nat.not_le.mpr beforeActivation]

private theorem sourceHalving_nu7_active (consensus : Consensus) (blossom activation height : Nat)
    (scheduled : consensus.activations.blossom = some blossom)
    (parameters : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (afterBlossom : blossom ≤ height) (afterActivation : activation ≤ height) :
    sourceHalving consensus height =
      (nu7SpacingRatio *
          ((blossom - consensus.subsidy.slowStartInterval / 2) * 2 + (activation - blossom)) +
        (height - activation)) /
        (nu7SpacingRatio * consensus.subsidy.postBlossomHalvingInterval) := by
  simp [sourceHalving, sourceActiveAt, scheduled, parameters, atActivation, afterBlossom,
    afterActivation]

private theorem sourceFirstHalving_legacy (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus)
    (legacy : consensus.nu7 = none ∨ consensus.activations.nu7 = none) :
    SourceFirstHalvingHeight consensus (fundingFirstHalvingHeight consensus) := by
  have prePositive := coherent.preBlossomPositive
  have postPositive : 0 < consensus.subsidy.postBlossomHalvingInterval := by
    rw [coherent.postBlossomDouble]
    omega
  cases scheduled : consensus.activations.blossom with
  | none =>
      have first :
          fundingFirstHalvingHeight consensus =
            consensus.subsidy.preBlossomHalvingInterval +
              consensus.subsidy.slowStartInterval / 2 := by
        rcases legacy with parameters | activation
        · simp [fundingFirstHalvingHeight, scheduled, parameters]
        · simp [fundingFirstHalvingHeight, scheduled, activation]
      rw [first]
      constructor
      · simp [sourceHalving, sourceActiveAt, scheduled, Nat.div_self prePositive]
      · intro earlier before
        have evaluated : sourceHalving consensus earlier =
            (earlier - consensus.subsidy.slowStartInterval / 2) /
              consensus.subsidy.preBlossomHalvingInterval := by
          simp [sourceHalving, sourceActiveAt, scheduled]
        rw [evaluated]
        apply nat_div_ne_one_of_lt
        omega
  | some blossom =>
      have shiftBefore : consensus.subsidy.slowStartInterval / 2 ≤ blossom :=
        coherent.blossomAfterShift blossom scheduled
      have first :
          fundingFirstHalvingHeight consensus =
            if blossom < consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2 then
              blossom + 2 * (consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2 - blossom)
            else consensus.subsidy.preBlossomHalvingInterval +
              consensus.subsidy.slowStartInterval / 2 := by
        rcases legacy with parameters | activation
        · simp [fundingFirstHalvingHeight, scheduled, parameters]
        · simp [fundingFirstHalvingHeight, scheduled, activation]
      by_cases beforeFirst : blossom < consensus.subsidy.preBlossomHalvingInterval +
          consensus.subsidy.slowStartInterval / 2
      · rw [first, ite_eq_left beforeFirst]
        constructor
        · rw [sourceHalving_legacy_blossom consensus blossom
              (blossom + 2 * (consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2 - blossom)) scheduled (by omega) legacy]
          apply nat_div_eq_one_of_eq postPositive
          rw [coherent.postBlossomDouble]
          omega
        · intro earlier before
          by_cases beforeBlossom : earlier < blossom
          · rw [sourceHalving_before_blossom consensus blossom earlier scheduled beforeBlossom]
            apply nat_div_ne_one_of_lt
            omega
          · have afterBlossom : blossom ≤ earlier := by omega
            rw [sourceHalving_legacy_blossom consensus blossom earlier scheduled afterBlossom legacy]
            apply nat_div_ne_one_of_lt
            rw [coherent.postBlossomDouble]
            omega
      · rw [first, ite_eq_right beforeFirst]
        constructor
        · by_cases active : blossom ≤
              consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2
          · have atFirst :
                blossom = consensus.subsidy.preBlossomHalvingInterval +
                  consensus.subsidy.slowStartInterval / 2 := by
              omega
            rw [sourceHalving_legacy_blossom consensus blossom
              (consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2) scheduled active legacy]
            apply nat_div_eq_one_of_eq postPositive
            rw [coherent.postBlossomDouble]
            omega
          · rw [sourceHalving_before_blossom consensus blossom
                (consensus.subsidy.preBlossomHalvingInterval +
                  consensus.subsidy.slowStartInterval / 2) scheduled (by omega)]
            apply nat_div_eq_one_of_eq prePositive
            omega
        · intro earlier before
          rw [sourceHalving_before_blossom consensus blossom earlier scheduled (by omega)]
          apply nat_div_ne_one_of_lt
          omega

private theorem sourceFirstHalving_nu7 (consensus : Consensus) (parameters : Nu7Parameters)
    (blossom activation : Nat) (coherent : FundingScheduleCoherent consensus)
    (scheduled : consensus.activations.blossom = some blossom)
    (hasParameters : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (ordered : blossom ≤ activation) :
    SourceFirstHalvingHeight consensus (fundingFirstHalvingHeight consensus) := by
  have prePositive := coherent.preBlossomPositive
  have postPositive : 0 < consensus.subsidy.postBlossomHalvingInterval := by
    rw [coherent.postBlossomDouble]
    omega
  have nu7PostPositive : 0 < nu7SpacingRatio * consensus.subsidy.postBlossomHalvingInterval := by
    simp [nu7SpacingRatio, postPositive]
  have shiftBefore : consensus.subsidy.slowStartInterval / 2 ≤ blossom :=
    coherent.blossomAfterShift blossom scheduled
  have first : fundingFirstHalvingHeight consensus =
      let original := consensus.subsidy.preBlossomHalvingInterval +
        consensus.subsidy.slowStartInterval / 2
      let blossomFirst := if blossom < original then
        blossom + 2 * (original - blossom) else original
      if activation < blossomFirst then
        activation + nu7SpacingRatio * (blossomFirst - activation)
      else blossomFirst := by
    simp [fundingFirstHalvingHeight, scheduled, hasParameters, atActivation]
  by_cases blossomBefore : blossom < consensus.subsidy.preBlossomHalvingInterval +
      consensus.subsidy.slowStartInterval / 2
  · let blossomFirst := blossom + 2 * (consensus.subsidy.preBlossomHalvingInterval +
        consensus.subsidy.slowStartInterval / 2 - blossom)
    have blossomFirstAtOrAfter : blossom ≤ blossomFirst := by
      dsimp [blossomFirst]
      omega
    by_cases activationBefore : activation < blossomFirst
    · have firstHeight : fundingFirstHalvingHeight consensus =
          activation + nu7SpacingRatio * (blossomFirst - activation) := by
        simp only [first, blossomBefore, blossomFirst, activationBefore, ite_true]
      rw [firstHeight]
      constructor
      · rw [sourceHalving_nu7_active consensus blossom activation
            (activation + nu7SpacingRatio * (blossomFirst - activation))
            scheduled hasParameters atActivation (by omega) (by omega)]
        apply nat_div_eq_one_of_eq nu7PostPositive
        simp [nu7SpacingRatio]
        rw [coherent.postBlossomDouble]
        dsimp [blossomFirst]
        omega
      · intro earlier before
        by_cases beforeBlossom : earlier < blossom
        · rw [sourceHalving_before_blossom consensus blossom earlier scheduled beforeBlossom]
          apply nat_div_ne_one_of_lt
          omega
        · have afterBlossom : blossom ≤ earlier := by omega
          by_cases beforeActivation : earlier < activation
          · rw [sourceHalving_nu7_before consensus blossom activation earlier scheduled
                hasParameters atActivation afterBlossom beforeActivation]
            apply nat_div_ne_one_of_lt
            rw [coherent.postBlossomDouble]
            dsimp [blossomFirst] at activationBefore
            omega
          · have afterActivation : activation ≤ earlier := by omega
            rw [sourceHalving_nu7_active consensus blossom activation earlier scheduled
                  hasParameters atActivation afterBlossom afterActivation]
            apply nat_div_ne_one_of_lt
            simp [nu7SpacingRatio] at before ⊢
            rw [coherent.postBlossomDouble]
            omega
    · rw [first]
      dsimp only
      rw [ite_eq_left blossomBefore, ite_eq_right activationBefore]
      constructor
      · by_cases activationActive : activation ≤ blossomFirst
        · have equalActivation : activation = blossomFirst := by omega
          rw [sourceHalving_nu7_active consensus blossom activation blossomFirst scheduled
                hasParameters atActivation (by omega) activationActive]
          apply nat_div_eq_one_of_eq nu7PostPositive
          simp [nu7SpacingRatio]
          rw [coherent.postBlossomDouble]
          dsimp [blossomFirst] at equalActivation
          omega
        · rw [sourceHalving_nu7_before consensus blossom activation blossomFirst scheduled
              hasParameters atActivation (by omega) (by omega)]
          apply nat_div_eq_one_of_eq postPositive
          rw [coherent.postBlossomDouble]
          dsimp [blossomFirst]
          omega
      · intro earlier before
        by_cases beforeBlossom : earlier < blossom
        · rw [sourceHalving_before_blossom consensus blossom earlier scheduled beforeBlossom]
          apply nat_div_ne_one_of_lt
          omega
        · rw [sourceHalving_nu7_before consensus blossom activation earlier scheduled
              hasParameters atActivation (by omega) (by omega)]
          apply nat_div_ne_one_of_lt
          rw [coherent.postBlossomDouble]
          try dsimp only [blossomFirst] at before
          omega
  · rw [first]
    dsimp only
    rw [ite_eq_right blossomBefore, ite_eq_right (by omega)]
    constructor
    · by_cases blossomActive : blossom ≤
          consensus.subsidy.preBlossomHalvingInterval +
            consensus.subsidy.slowStartInterval / 2
      · have equalBlossom :
            blossom = consensus.subsidy.preBlossomHalvingInterval +
              consensus.subsidy.slowStartInterval / 2 := by
            omega
        by_cases activationActive : activation ≤
            consensus.subsidy.preBlossomHalvingInterval +
              consensus.subsidy.slowStartInterval / 2
        · have equalActivation :
              activation = consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2 := by
              omega
          rw [sourceHalving_nu7_active consensus blossom activation
                (consensus.subsidy.preBlossomHalvingInterval +
                  consensus.subsidy.slowStartInterval / 2) scheduled hasParameters atActivation
                blossomActive activationActive]
          apply nat_div_eq_one_of_eq nu7PostPositive
          simp [nu7SpacingRatio]
          rw [coherent.postBlossomDouble]
          omega
        · rw [sourceHalving_nu7_before consensus blossom activation
              (consensus.subsidy.preBlossomHalvingInterval +
                consensus.subsidy.slowStartInterval / 2) scheduled hasParameters atActivation
                blossomActive (by omega)]
          apply nat_div_eq_one_of_eq postPositive
          rw [coherent.postBlossomDouble]
          omega
      · rw [sourceHalving_before_blossom consensus blossom
            (consensus.subsidy.preBlossomHalvingInterval +
              consensus.subsidy.slowStartInterval / 2) scheduled (by omega)]
        apply nat_div_eq_one_of_eq prePositive
        omega
    · intro earlier before
      rw [sourceHalving_before_blossom consensus blossom earlier scheduled (by omega)]
      apply nat_div_ne_one_of_lt
      omega

/-- Under the explicit schedule premises, the fixed executable quantity is
the first, rather than merely a query-selected, source halving height. -/
theorem fundingFirstHalvingHeight_source (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) :
    SourceFirstHalvingHeight consensus (fundingFirstHalvingHeight consensus) := by
  cases parameterSchedule : consensus.nu7 with
  | none =>
      exact sourceFirstHalving_legacy consensus coherent (Or.inl parameterSchedule)
  | some parameter =>
      cases activationSchedule : consensus.activations.nu7 with
      | none =>
          exact sourceFirstHalving_legacy consensus coherent (Or.inr activationSchedule)
      | some activation =>
          obtain ⟨blossom, configured, scheduled, atConfigured, ordered⟩ :=
            coherent.explicitNu7AfterBlossom parameter parameterSchedule
          have sameActivation : configured = activation := by
            simp [activationSchedule] at atConfigured
            exact atConfigured.symm
          subst configured
          exact sourceFirstHalving_nu7 consensus parameter blossom activation coherent scheduled
            parameterSchedule activationSchedule ordered

/-- The minimum characterization determines a first-halving height uniquely. -/
theorem SourceFirstHalvingHeight.unique {consensus : Consensus} {left right : Nat}
    (leftFirst : SourceFirstHalvingHeight consensus left)
    (rightFirst : SourceFirstHalvingHeight consensus right) : left = right := by
  rcases leftFirst with ⟨leftAt, leftBefore⟩
  rcases rightFirst with ⟨rightAt, rightBefore⟩
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun rightLess => (leftBefore right rightLess) rightAt
  · exact Nat.le_of_not_gt fun leftLess => (rightBefore left leftLess) leftAt
private theorem sourceFundingPeriod_zip (consensus : Consensus) (height first : Nat)
    (sameFirst : first = fundingFirstHalvingHeight consensus) :
    (if (consensus.subsidy.fundingPeriodLength : Int) = 0 then 0
      else sourceFundingPeriodNumerator consensus first height /
        sourceFundingPeriodDenominator consensus) =
      fundingAddressPeriod consensus height := by
  subst first
  cases parameterSchedule : consensus.nu7 with
  | none =>
      simp [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator,
        fundingAddressPeriod, parameterSchedule]
  | some parameter =>
      cases activationSchedule : consensus.activations.nu7 with
      | none =>
          simp [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator,
            fundingAddressPeriod, parameterSchedule, activationSchedule]
      | some activation =>
          by_cases active : activation ≤ height
          · have maximum : max 0 ((height : Int) - activation) = (height : Int) - activation :=
              Int.max_eq_right (by omega)
            have numerator :
                3 * ((height : Int) +
                    ((consensus.subsidy.postBlossomHalvingInterval : Int) -
                      fundingFirstHalvingHeight consensus)) -
                    2 * ((height : Int) - activation) =
                  (nu7SpacingRatio : Int) * ((activation : Int) +
                    ((consensus.subsidy.postBlossomHalvingInterval : Int) -
                      fundingFirstHalvingHeight consensus)) +
                    ((height : Int) - activation) := by
              simp [nu7SpacingRatio]
              omega
            simp [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator,
              fundingAddressPeriod, parameterSchedule, activationSchedule, active, maximum,
              numerator, nu7SpacingRatio]
          · have before : height < activation := Nat.lt_of_not_ge active
            have maximum : max 0 ((height : Int) - activation) = 0 :=
              Int.max_eq_left (by omega)
            have scale :
                (3 * ((height : Int) +
                    ((consensus.subsidy.postBlossomHalvingInterval : Int) -
                      fundingFirstHalvingHeight consensus))) /
                    (3 * (consensus.subsidy.fundingPeriodLength : Int)) =
                  ((height : Int) +
                    ((consensus.subsidy.postBlossomHalvingInterval : Int) -
                      fundingFirstHalvingHeight consensus) ) /
                    (consensus.subsidy.fundingPeriodLength : Int) := by
              exact Int.mul_ediv_mul_of_pos _ _ (by omega)
            simp [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator,
              fundingAddressPeriod, parameterSchedule, activationSchedule,
              Nat.not_le.mpr before, maximum, scale]

private theorem sourceFundingAddressPeriod_eq_scaled (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (height : Nat) :
    sourceFundingAddressPeriod consensus height =
      sourceFundingPeriodNumerator consensus (fundingFirstHalvingHeight consensus) height /
        sourceFundingPeriodDenominator consensus := by
  have zipped := sourceFundingPeriod_zip consensus height (fundingFirstHalvingHeight consensus) rfl
  have periodNonzero : consensus.subsidy.fundingPeriodLength ≠ 0 :=
    Nat.ne_of_gt coherent.fundingPeriodPositive
  unfold sourceFundingAddressPeriod
  rw [← zipped]
  simp [periodNonzero]

private theorem sourceFundingPeriodNumerator_monotone (consensus : Consensus) (first lower upper : Nat)
    (ordered : lower ≤ upper) :
    sourceFundingPeriodNumerator consensus first lower ≤
      sourceFundingPeriodNumerator consensus first upper := by
  cases parameterSchedule : consensus.nu7 with
  | none =>
      simp [sourceFundingPeriodNumerator, parameterSchedule]
      omega
  | some parameter =>
      cases activationSchedule : consensus.activations.nu7 with
      | none =>
          simp [sourceFundingPeriodNumerator, parameterSchedule, activationSchedule]
          omega
      | some activation =>
          by_cases lowerBefore : lower < activation
          · by_cases upperBefore : upper < activation
            · have lowerMaximum : max 0 ((lower : Int) - activation) = 0 :=
                Int.max_eq_left (by omega)
              have upperMaximum : max 0 ((upper : Int) - activation) = 0 :=
                Int.max_eq_left (by omega)
              simp [sourceFundingPeriodNumerator, parameterSchedule, activationSchedule,
                lowerMaximum, upperMaximum]
              omega
            · have lowerMaximum : max 0 ((lower : Int) - activation) = 0 :=
                Int.max_eq_left (by omega)
              have upperMaximum : max 0 ((upper : Int) - activation) = (upper : Int) - activation :=
                Int.max_eq_right (by omega)
              simp [sourceFundingPeriodNumerator, parameterSchedule, activationSchedule,
                lowerMaximum, upperMaximum]
              omega
          · have lowerMaximum : max 0 ((lower : Int) - activation) = (lower : Int) - activation :=
              Int.max_eq_right (by omega)
            have upperMaximum : max 0 ((upper : Int) - activation) = (upper : Int) - activation :=
              Int.max_eq_right (by omega)
            simp [sourceFundingPeriodNumerator, parameterSchedule, activationSchedule,
              lowerMaximum, upperMaximum]
            omega

private theorem sourceFundingPeriodDenominator_positive (consensus : Consensus)
    (periodPositive : 0 < consensus.subsidy.fundingPeriodLength) :
    0 < sourceFundingPeriodDenominator consensus := by
  cases parameterSchedule : consensus.nu7 <;>
    cases activationSchedule : consensus.activations.nu7 <;>
      simp [sourceFundingPeriodDenominator, parameterSchedule, activationSchedule] <;> omega

/-- The independent signed ZIP-207 relation is equivalent to the executable
address-period endpoint on the explicit coherent schedule domain. -/
theorem sourceFundingAddressPeriod_iff (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (height : Nat) (period : Int) :
    SourceFundingAddressPeriod consensus height period ↔
      period = fundingAddressPeriod consensus height := by
  constructor
  · rintro ⟨first, firstSource, periodValue⟩
    have sameFirst : first = fundingFirstHalvingHeight consensus :=
      SourceFirstHalvingHeight.unique firstSource (fundingFirstHalvingHeight_source consensus coherent)
    subst first
    rw [periodValue]
    exact sourceFundingPeriod_zip consensus height (fundingFirstHalvingHeight consensus) rfl
  · intro periodValue
    subst period
    refine ⟨fundingFirstHalvingHeight consensus,
      fundingFirstHalvingHeight_source consensus coherent, ?_⟩
    exact (sourceFundingPeriod_zip consensus height (fundingFirstHalvingHeight consensus) rfl).symm

/-- The executable signed address-period coordinate is monotone, including
across the explicit NU7 partial-period carry. -/
theorem fundingAddressPeriod_monotone (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (lower upper : Nat) (ordered : lower ≤ upper) :
    fundingAddressPeriod consensus lower ≤ fundingAddressPeriod consensus upper := by
  change sourceFundingAddressPeriod consensus lower ≤ sourceFundingAddressPeriod consensus upper
  rw [sourceFundingAddressPeriod_eq_scaled consensus coherent lower,
    sourceFundingAddressPeriod_eq_scaled consensus coherent upper]
  exact Int.ediv_le_ediv
    (sourceFundingPeriodDenominator_positive consensus coherent.fundingPeriodPositive)
    (sourceFundingPeriodNumerator_monotone consensus (fundingFirstHalvingHeight consensus)
      lower upper ordered)

/-- A period difference becomes a recipient index only after its signed
nonnegativity follows from the ordered stream and query heights. -/
theorem fundingAddressPeriod_difference_nonnegative (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (startHeight height : Nat)
    (ordered : startHeight ≤ height) :
    0 ≤ fundingAddressPeriod consensus height -
      fundingAddressPeriod consensus startHeight := by
  exact Int.sub_nonneg_of_le
    (fundingAddressPeriod_monotone consensus coherent startHeight height ordered)

/-- The independent recipient-index relation refines the executable index
only after both signed address periods have been related to ZIP-207. -/
theorem sourceFundingPeriodIndex_iff (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (stream : FundingStream)
    (height index : Nat) :
    SourceFundingPeriodIndex consensus stream height index ↔
      index = fundingPeriodIndex consensus stream height := by
  constructor
  · rintro ⟨startPeriod, heightPeriod, startSource, heightSource, indexValue⟩
    rw [sourceFundingAddressPeriod_iff consensus coherent] at startSource heightSource
    rw [startSource, heightSource] at indexValue
    simpa [sourceFundingPeriodIndex, sourceFundingAddressPeriod, fundingPeriodIndex] using indexValue
  · intro indexValue
    refine ⟨fundingAddressPeriod consensus stream.startHeight,
      fundingAddressPeriod consensus height, ?_, ?_, ?_⟩
    · exact (sourceFundingAddressPeriod_iff consensus coherent stream.startHeight
        (fundingAddressPeriod consensus stream.startHeight)).mpr rfl
    · exact (sourceFundingAddressPeriod_iff consensus coherent height
        (fundingAddressPeriod consensus height)).mpr rfl
    · simpa [sourceFundingPeriodIndex, sourceFundingAddressPeriod, fundingPeriodIndex] using indexValue
/-- At explicit NU7 activation, the scaled numerator has exactly the legacy
period value; no recipient-period discontinuity is introduced. -/
theorem fundingAddressPeriod_nu7_activation (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (parameters : Nu7Parameters) (activation : Nat)
    (hasParameters : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation) :
    fundingAddressPeriod consensus activation =
      ((activation : Int) +
        ((consensus.subsidy.postBlossomHalvingInterval : Int) -
          fundingFirstHalvingHeight consensus)) /
        consensus.subsidy.fundingPeriodLength := by
  change sourceFundingAddressPeriod consensus activation = _
  rw [sourceFundingAddressPeriod_eq_scaled consensus coherent activation]
  simp [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator,
    hasParameters, atActivation]

/-- After explicit NU7 activation, the partial pre-activation period is
carried by the scaled remainder rather than restarted at the activation. -/
theorem fundingAddressPeriod_nu7_remainder (consensus : Consensus)
    (coherent : FundingScheduleCoherent consensus) (parameters : Nu7Parameters)
    (activation height : Nat) (hasParameters : consensus.nu7 = some parameters)
    (atActivation : consensus.activations.nu7 = some activation)
    (active : activation ≤ height) :
    fundingAddressPeriod consensus height =
      (((activation : Int) +
          ((consensus.subsidy.postBlossomHalvingInterval : Int) -
            fundingFirstHalvingHeight consensus)) /
          consensus.subsidy.fundingPeriodLength) +
        (3 * (((activation : Int) +
          ((consensus.subsidy.postBlossomHalvingInterval : Int) -
            fundingFirstHalvingHeight consensus)) %
          consensus.subsidy.fundingPeriodLength) +
          ((height : Int) - activation)) /
          (3 * (consensus.subsidy.fundingPeriodLength : Int)) := by
  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) -
    fundingFirstHalvingHeight consensus
  let carried : Int := (activation : Int) + phase
  let elapsed : Int := (height : Int) - activation
  have scaledNumerator :
      3 * ((height : Int) + phase) - 2 * elapsed = 3 * carried + elapsed := by
    dsimp [phase, carried, elapsed]
    omega
  have maximum : max 0 ((height : Int) - activation) = elapsed := by
    have activeInt : (activation : Int) ≤ height := by
      exact_mod_cast active
    dsimp [elapsed]
    exact Int.max_eq_right (Int.sub_nonneg_of_le activeInt)
  have decomposition :
      carried % (consensus.subsidy.fundingPeriodLength : Int) +
        carried / (consensus.subsidy.fundingPeriodLength : Int) *
          (consensus.subsidy.fundingPeriodLength : Int) = carried :=
    Int.emod_add_ediv_mul carried (consensus.subsidy.fundingPeriodLength : Int)
  have numerator :
      3 * carried + elapsed =
        (3 * (consensus.subsidy.fundingPeriodLength : Int)) *
          (carried / (consensus.subsidy.fundingPeriodLength : Int)) +
        (3 * (carried % (consensus.subsidy.fundingPeriodLength : Int)) + elapsed) := by
    calc
      3 * carried + elapsed =
          3 * (carried % (consensus.subsidy.fundingPeriodLength : Int) +
            carried / (consensus.subsidy.fundingPeriodLength : Int) *
              (consensus.subsidy.fundingPeriodLength : Int)) + elapsed := by
            rw [decomposition]
      _ = (3 * (consensus.subsidy.fundingPeriodLength : Int)) *
            (carried / (consensus.subsidy.fundingPeriodLength : Int)) +
            (3 * (carried % (consensus.subsidy.fundingPeriodLength : Int)) + elapsed) := by
            rw [Int.mul_add]
            ac_rfl
  have denominatorNonzero : 3 * (consensus.subsidy.fundingPeriodLength : Int) ≠ 0 := by
    have periodPositive : (0 : Int) < consensus.subsidy.fundingPeriodLength := by
      exact_mod_cast coherent.fundingPeriodPositive
    have scaledPositive : 0 < 3 * (consensus.subsidy.fundingPeriodLength : Int) :=
      Int.mul_pos (by decide) periodPositive
    exact Int.ne_of_gt scaledPositive
  have division :
      (3 * carried + elapsed) / (3 * (consensus.subsidy.fundingPeriodLength : Int)) =
        carried / (consensus.subsidy.fundingPeriodLength : Int) +
          (3 * (carried % (consensus.subsidy.fundingPeriodLength : Int)) + elapsed) /
            (3 * (consensus.subsidy.fundingPeriodLength : Int)) := by
    rw [numerator]
    exact Int.mul_add_ediv_left
      (carried / (consensus.subsidy.fundingPeriodLength : Int))
      (3 * (carried % (consensus.subsidy.fundingPeriodLength : Int)) + elapsed)
      denominatorNonzero
  change sourceFundingAddressPeriod consensus height = _
  rw [sourceFundingAddressPeriod_eq_scaled consensus coherent height]
  simp only [sourceFundingPeriodNumerator, sourceFundingPeriodDenominator, hasParameters,
    atActivation]
  rw [maximum]
  rw [scaledNumerator]
  simpa [phase, carried, elapsed] using division
theorem activeFundingObligations_matches_source (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) :
    activeFundingObligations (rewardsAt consensus height) consensus height totalSubsidy =
      sourceActiveFundingObligations consensus height totalSubsidy := by
  rfl

theorem activeFundingPayments_matches_source (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) :
    activeFundingPayments (rewardsAt consensus height) consensus height totalSubsidy =
      sourceActiveFundingPayments consensus height totalSubsidy := by
  rfl

theorem activeCoinbaseOutputObligations_matches_source (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) :
    activeCoinbaseOutputObligations (rewardsAt consensus height) consensus height totalSubsidy =
      sourceActiveCoinbaseOutputObligations consensus height totalSubsidy := by
  rfl

theorem source_deferred_contribution_matches (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) :
    deferredContribution (rewardsAt consensus height) consensus height totalSubsidy =
      sourceDeferredContribution consensus height totalSubsidy := by
  rfl

theorem source_deferred_disbursement_matches (consensus : Consensus) (height : Nat) :
    deferredDisbursement (rewardsAt consensus height) consensus height =
      sourceDeferredDisbursement consensus height := by
  rfl

theorem source_deferred_net_change_matches (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) :
    deferredNetChange (rewardsAt consensus height) consensus height totalSubsidy =
      sourceDeferredNetChange consensus height totalSubsidy := by
  rfl

/-- The pre-NU6.1 public-reserve projection has no lockbox debit. It keeps a
height-only result once its total subsidy is supplied by the caller. -/
theorem source_deferred_net_change_before_nu6_1 (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (before : activeAt consensus.activations.nu6_1 height = false) :
    sourceDeferredNetChange consensus height totalSubsidy =
      sourceDeferredContribution consensus height totalSubsidy := by
  cases activation : consensus.activations.nu6_1 with
  | none =>
      simp [sourceDeferredNetChange, sourceDeferredDisbursement,
        sourceScheduledLockboxDisbursements, activation]
  | some start =>
      simp [activeAt, activation] at before
      have unequal : start ≠ height := by omega
      simp [sourceDeferredNetChange, sourceDeferredDisbursement,
        sourceScheduledLockboxDisbursements, activation, unequal]

theorem deferredContribution_zero_before_nu6 (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (before : activeAt consensus.activations.nu6 height = false) :
    deferredContribution (rewardsAt consensus height) consensus height totalSubsidy = 0 := by
  simp [deferredContribution, rewardsAt, before]

theorem deferredNetChange_zero_before_nu6 (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (before : activeAt consensus.activations.nu6 height = false) :
    deferredNetChange (rewardsAt consensus height) consensus height totalSubsidy = 0 := by
  simp [deferredNetChange, deferredContribution, deferredDisbursement, rewardsAt, before]

theorem fundingShare_nonnegative (subsidy : Int) (stream : FundingStream)
    (subsidyNonnegative : 0 ≤ subsidy) :
    0 ≤ fundingShare subsidy stream := by
  unfold fundingShare
  exact Int.ediv_nonneg
    (Int.mul_nonneg subsidyNonnegative (Int.natCast_nonneg stream.numerator))
    (Int.natCast_nonneg stream.denominator)

theorem fundingShare_le_subsidy (subsidy : Int) (stream : FundingStream)
    (subsidyNonnegative : 0 ≤ subsidy) (denominator : stream.denominator = 100)
    (numerator : stream.numerator ≤ 100) :
    fundingShare subsidy stream ≤ subsidy := by
  unfold fundingShare
  rw [denominator]
  apply Int.ediv_le_of_le_mul (by omega)
  have rate : (stream.numerator : Int) ≤ 100 := by omega
  exact Int.mul_le_mul_of_nonneg_left rate subsidyNonnegative

private theorem deferred_fold_nonnegative (obligations : List FundingObligation) :
    ∀ (total : Int), 0 ≤ total →
      (∀ obligation ∈ obligations, 0 ≤ obligation.value) →
        0 ≤ obligations.foldl (fun sum obligation =>
          match obligation.recipient with
          | .direct _ => sum
          | .deferred => sum + obligation.value) total := by
  induction obligations with
  | nil =>
      intro total totalNonnegative nonnegative
      simpa
  | cons obligation obligations induction =>
      intro total totalNonnegative nonnegative
      have obligationNonnegative : 0 ≤ obligation.value := nonnegative obligation (by simp)
      have restNonnegative : ∀ later ∈ obligations, 0 ≤ later.value := by
        intro later member
        exact nonnegative later (by simp [member])
      cases recipient : obligation.recipient with
      | direct address =>
          simpa [List.foldl, recipient] using
            induction total totalNonnegative restNonnegative
      | deferred =>
          have nextNonnegative : 0 ≤ total + obligation.value :=
            Int.add_nonneg totalNonnegative obligationNonnegative
          simpa [List.foldl, recipient] using
            induction (total + obligation.value) nextNonnegative restNonnegative

theorem deferredContribution_nonnegative (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (exact : rules.exactCoinbase = true)
    (nonnegative : ∀ obligation ∈ activeFundingObligations rules consensus height totalSubsidy,
      0 ≤ obligation.value) :
    0 ≤ deferredContribution rules consensus height totalSubsidy := by
  unfold deferredContribution
  simp only [exact, Bool.not_true]
  exact deferred_fold_nonnegative _ 0 (by omega) nonnegative

private theorem lockbox_disbursement_sum_accumulator (disbursements : List LockboxDisbursement) :
    ∀ total, disbursements.foldl (fun sum disbursement => sum + disbursement.value) total =
      total + disbursements.foldl (fun sum disbursement => sum + disbursement.value) 0 := by
  induction disbursements with
  | nil =>
      intro total
      simp
  | cons disbursement disbursements induction =>
      intro total
      simp only [List.foldl, Int.zero_add]
      calc
        disbursements.foldl (fun sum disbursement => sum + disbursement.value)
            (total + disbursement.value) =
            total + disbursement.value + disbursements.foldl
              (fun sum disbursement => sum + disbursement.value) 0 :=
          induction (total + disbursement.value)
        _ = total + (disbursement.value + disbursements.foldl
              (fun sum disbursement => sum + disbursement.value) 0) := by omega
        _ = total + disbursements.foldl
              (fun sum disbursement => sum + disbursement.value) disbursement.value := by
          rw [induction disbursement.value]

theorem checkedSignedAdd_source {consensus : Consensus} {left right result : Int}
    (accepted : checkedSignedAdd consensus left right = some result) :
    SourceSignedMoney consensus left ∧ SourceSignedMoney consensus right ∧
      SourceSignedMoney consensus result ∧ result = left + right := by
  unfold checkedSignedAdd at accepted
  dsimp only at accepted
  split at accepted <;> simp_all [signedMoneyRange, SourceSignedMoney]

private theorem checkedSignedSub_source {consensus : Consensus} {left right result : Int}
    (accepted : checkedSignedSub consensus left right = some result) :
    SourceSignedMoney consensus left ∧ SourceSignedMoney consensus right ∧
      SourceSignedMoney consensus result ∧ result = left - right := by
  unfold checkedSignedSub at accepted
  dsimp only at accepted
  split at accepted <;> simp_all [signedMoneyRange, SourceSignedMoney]

private theorem checkedAdd_source {consensus : Consensus} {left right result : Int}
    (accepted : checkedAdd consensus left right = some result) :
    SourceMoney consensus left ∧ SourceMoney consensus right ∧
      SourceMoney consensus result ∧ result = left + right := by
  unfold checkedAdd at accepted
  dsimp only at accepted
  split at accepted <;> simp_all [moneyRange, SourceMoney]

private theorem checkedSub_source {consensus : Consensus} {left right result : Int}
    (accepted : checkedSub consensus left right = some result) :
    SourceMoney consensus left ∧ SourceMoney consensus right ∧
      SourceMoney consensus result ∧ result = left - right := by
  unfold checkedSub at accepted
  dsimp only at accepted
  split at accepted
  · rename_i bounded
    simp only [Bool.and_eq_true, moneyRange] at bounded
    simp at bounded
    simp only [Option.some.injEq] at accepted
    subst result
    rcases bounded with ⟨⟨leftBounds, rightLow, rightHigh⟩, ordered, resultHigh⟩
    exact ⟨leftBounds, ⟨⟨rightLow, rightHigh⟩, ⟨⟨by omega, resultHigh⟩, rfl⟩⟩⟩
  · simp at accepted

private theorem checkedPreNsmResult_source (consensus : Consensus) (scheduled fees : Int)
    {totalSubsidy : Int} {change : NsmChange}
    (accepted : checkedPreNsmResult consensus scheduled fees = some (totalSubsidy, change)) :
    SourceMoney consensus fees ∧ SourceMoney consensus scheduled ∧
      change = {
        minerFees := fees
        feeContribution := 0
        additionalSubsidy := 0
        childReserve := 0
      } ∧ totalSubsidy = scheduled := by
  simp only [checkedPreNsmResult, bind, Option.bind_eq_some_iff, Option.some.injEq] at accepted
  obtain ⟨checkedTotal, totalAccepted, checkedMiner, minerAccepted, paired⟩ := accepted
  obtain ⟨scheduledBound, _, _, totalValue⟩ := checkedAdd_source totalAccepted
  obtain ⟨feesBound, _, _, minerValue⟩ := checkedSub_source minerAccepted
  have minerIsFees : checkedMiner = fees := by omega
  subst checkedMiner
  have totalIsScheduled : checkedTotal = scheduled := by omega
  subst checkedTotal
  refine ⟨feesBound, scheduledBound, ?_, ?_⟩
  · simpa using (congrArg Prod.snd paired).symm
  · simpa using (congrArg Prod.fst paired).symm

private theorem checkedNsmResult_source (consensus : Consensus) (scheduled fees logicalParentReserve : Int)
    (numerator : Nat) (reissue : Bool) {totalSubsidy : Int} {change : NsmChange}
    (accepted : checkedNsmResult consensus scheduled fees logicalParentReserve numerator reissue =
      some (totalSubsidy, change)) :
    SourceNsmTransition consensus.subsidy.maxMoney fees logicalParentReserve numerator reissue change ∧
      SourceMoney consensus scheduled ∧
        totalSubsidy = scheduled + change.additionalSubsidy := by
  simp only [checkedNsmResult, bind, Option.bind_eq_some_iff, Option.some.injEq] at accepted
  obtain ⟨computed, nsmAccepted, checkedTotal, totalAccepted, paired⟩ := accepted
  have nsmSource := (checkedNsmTransition_iff_source consensus.subsidy.maxMoney fees
    logicalParentReserve numerator reissue computed).mp nsmAccepted
  obtain ⟨scheduledBound, _, _, totalValue⟩ := checkedAdd_source totalAccepted
  have changeValue : computed = change := by
    simpa using congrArg Prod.snd paired
  have totalValue' : checkedTotal = totalSubsidy := by
    simpa using congrArg Prod.fst paired
  subst computed
  refine ⟨nsmSource, scheduledBound, ?_⟩
  omega

/-- The historical height/storage adapter refines to the independent shared
NSM trace. Its pre-activation branch keeps gross fees; its active branch uses
the logical parent selected by the source. -/
theorem checkedNsmAccounting_source (consensus : Consensus) (height : Nat)
    (fees parentReserve : Int) {totalSubsidy : Int} {change : NsmChange}
    (accepted : checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve =
      some (totalSubsidy, change)) :
    SourceNsmAccounting consensus height fees parentReserve totalSubsidy change := by
  unfold checkedNsmAccounting at accepted
  split at accepted
  · simp_all
  · cases parameters : consensus.nu7 with
    | none =>
        simp [rewardsAt, emissionAt, parameters] at accepted
        rcases accepted with ⟨parentZero, preAccepted⟩
        obtain ⟨feesBound, scheduledBound, changeValue, totalValue⟩ :=
          checkedPreNsmResult_source consensus _ _ preAccepted
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [SourceNsmParentReserve, parameters, parentZero]
        · simpa [sourceTotalBlockSubsidy, sourceAdditionalBlockSubsidy, parameters,
            source_block_subsidy_matches, rewardsAt, emissionAt] using totalValue
        · simpa [sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
            sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance, sourceNsmActive,
            parameters, rewardsAt, emissionAt] using changeValue
        · simpa [sourceNsmActive, parameters, source_block_subsidy_matches,
            rewardsAt, emissionAt] using And.intro feesBound scheduledBound
    | some configured =>
        cases nu7Activation : consensus.activations.nu7 with
        | none =>
            simp [parameters, nu7Activation] at accepted
        | some activation =>
            by_cases before : height < activation
            · simp [rewardsAt, emissionAt, parameters, nu7Activation, before] at accepted
              have inactive : ¬ activation ≤ height := Nat.not_le_of_gt before
              rcases accepted with ⟨parentZero, preAccepted⟩
              obtain ⟨feesBound, scheduledBound, changeValue, totalValue⟩ :=
                checkedPreNsmResult_source consensus _ _ preAccepted
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp [SourceNsmParentReserve, parameters, nu7Activation,
                  Nat.le_of_lt before, parentZero]
              · simpa [sourceTotalBlockSubsidy, sourceAdditionalBlockSubsidy,
                  sourceNsmReissuanceActive, sourceNsmActive, sourceActiveAt,
                  parameters, nu7Activation, before, inactive, nsmAdditionalSubsidy,
                  source_block_subsidy_matches, rewardsAt, emissionAt] using totalValue
              · simpa [sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
                  sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance,
                  sourceNsmReserveDebit, sourceNsmReissuanceActive, sourceNsmActive,
                  sourceActiveAt, parameters, nu7Activation, before, inactive,
                  nsmAdditionalSubsidy] using changeValue
              · simpa [sourceNsmActive, sourceActiveAt, parameters, nu7Activation, before, inactive,
                  source_block_subsidy_matches, rewardsAt, emissionAt] using
                  And.intro feesBound scheduledBound
            · by_cases atActivation : height = activation
              · subst height
                simp [rewardsAt, emissionAt, parameters, nu7Activation] at accepted
                rcases accepted with ⟨parentZero, nsmAccepted⟩
                obtain ⟨transition, scheduledBound, totalValue⟩ :=
                  checkedNsmResult_source consensus _ _ _ _ _ nsmAccepted
                have additionalValue := congrArg NsmChange.additionalSubsidy transition.2
                rw [additionalValue] at totalValue
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp [SourceNsmParentReserve, parameters, nu7Activation, parentZero]
                · simpa [sourceTotalBlockSubsidy, sourceAdditionalBlockSubsidy,
                    nsmLogicalParentReserve, sourceNsmLogicalParentReserve,
                    nsmReissuanceActive, nsmActive, sourceNsmReissuanceActive,
                    sourceNsmActive, sourceActiveAt, sourceNsmChange,
                    parameters, nu7Activation, parentZero,
                    source_block_subsidy_matches, rewardsAt, emissionAt] using totalValue
                · simpa [sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
                    sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance, sourceNsmReserveDebit,
                    nsmLogicalParentReserve, sourceNsmLogicalParentReserve,
                    nsmReissuanceActive, nsmActive, sourceNsmReissuanceActive,
                    sourceNsmActive, sourceActiveAt, sourceNsmChange, nsmMinerFees,
                    parameters, nu7Activation, parentZero] using transition.2
                · simpa [sourceNsmActive, sourceActiveAt, nsmLogicalParentReserve,
                    sourceNsmLogicalParentReserve, nsmReissuanceActive, nsmActive,
                    sourceNsmReissuanceActive, sourceNsmNumerator, parameters, nu7Activation,
                    parentZero] using transition
              · have after : activation < height := by omega
                have active : activation ≤ height := Nat.le_of_lt after
                have notAtOrBefore : ¬ height ≤ activation := Nat.not_le_of_gt after
                simp [rewardsAt, emissionAt, parameters, nu7Activation, before, atActivation] at accepted
                obtain ⟨transition, scheduledBound, totalValue⟩ :=
                  checkedNsmResult_source consensus _ _ _ _ _ accepted
                have additionalValue := congrArg NsmChange.additionalSubsidy transition.2
                rw [additionalValue] at totalValue
                refine ⟨?_, ?_, ?_, ?_⟩
                · simpa [SourceNsmParentReserve, parameters, nu7Activation, notAtOrBefore,
                    NsmMoneyRange, SourceMoney] using transition.1.2.2.2.1
                · simpa [sourceTotalBlockSubsidy, sourceAdditionalBlockSubsidy,
                    sourceNsmLogicalParentReserve, nsmReissuanceActive, nsmActive,
                    sourceNsmReissuanceActive, sourceNsmActive, sourceActiveAt, sourceNsmChange,
                    parameters, nu7Activation, active, notAtOrBefore, before, atActivation,
                    source_block_subsidy_matches, rewardsAt, emissionAt] using totalValue
                · simpa [sourceNsmExpectedChange, sourceMinerFees, sourceNsmFeeContribution,
                    sourceAdditionalBlockSubsidy, sourceNextNsmValueBalance, sourceNsmReserveDebit,
                    sourceNsmLogicalParentReserve, nsmReissuanceActive, nsmActive,
                    sourceNsmReissuanceActive, sourceNsmActive, sourceActiveAt,
                    sourceNsmChange, nsmMinerFees, parameters, nu7Activation, active, notAtOrBefore,
                    before, atActivation] using transition.2
                · simpa [sourceNsmActive, sourceActiveAt, sourceNsmLogicalParentReserve,
                    nsmReissuanceActive, nsmActive, sourceNsmReissuanceActive,
                    sourceNsmNumerator, parameters, nu7Activation,
                    active, notAtOrBefore, before, atActivation] using transition

theorem SourceNsmAccounting.totalSubsidy_eq {consensus : Consensus} {height : Nat}
    {fees parentReserve totalSubsidy : Int} {change : NsmChange}
    (source : SourceNsmAccounting consensus height fees parentReserve totalSubsidy change) :
    totalSubsidy = sourceTotalBlockSubsidy consensus height parentReserve :=
  source.2.1

theorem SourceNsmAccounting.change_eq {consensus : Consensus} {height : Nat}
    {fees parentReserve totalSubsidy : Int} {change : NsmChange}
    (source : SourceNsmAccounting consensus height fees parentReserve totalSubsidy change) :
    change = sourceNsmExpectedChange consensus height fees parentReserve :=
  source.2.2.1

private theorem checkedSubtractLockboxDisbursements_source (consensus : Consensus)
    (disbursements : List LockboxDisbursement) :
    ∀ total result, signedMoneyRange consensus total = true →
      checkedSubtractLockboxDisbursements consensus total disbursements = some result →
        SourceCheckedDeferredDebits consensus total disbursements result := by
  induction disbursements with
  | nil =>
      intro total result bounded accepted
      simpa [checkedSubtractLockboxDisbursements, SourceCheckedDeferredDebits] using accepted.symm
  | cons disbursement disbursements induction =>
      intro total result bounded accepted
      simp only [checkedSubtractLockboxDisbursements, bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨next, subtracted, continued⟩ := accepted
      obtain ⟨totalBounded, disbursementBounded, nextBounded, nextValue⟩ :=
        checkedSignedSub_source subtracted
      refine ⟨totalBounded, disbursementBounded, ?_, ?_⟩
      · simpa [← nextValue] using nextBounded
      · simpa only [nextValue] using
          induction next result (by simpa [signedMoneyRange, SourceSignedMoney] using nextBounded) continued

private theorem checkedSubtractLockboxDisbursements_value (consensus : Consensus)
    (disbursements : List LockboxDisbursement) :
    ∀ total result, checkedSubtractLockboxDisbursements consensus total disbursements = some result →
      result = total - disbursements.foldl (fun sum disbursement => sum + disbursement.value) 0 := by
  induction disbursements with
  | nil =>
      intro total result accepted
      simpa [checkedSubtractLockboxDisbursements] using accepted.symm
  | cons disbursement disbursements induction =>
      intro total result accepted
      simp only [checkedSubtractLockboxDisbursements, bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨next, subtracted, continued⟩ := accepted
      obtain ⟨_, _, _, nextValue⟩ := checkedSignedSub_source subtracted
      have rest := induction next result continued
      simp only [List.foldl, Int.zero_add]
      rw [rest, nextValue, lockbox_disbursement_sum_accumulator disbursements disbursement.value]
      omega

private theorem checkedDeferredNetChange_exact (rules : RewardRules) (consensus : Consensus)
    (height : Nat) (totalSubsidy result : Int)
    (accepted : checkedDeferredNetChange rules consensus height totalSubsidy = some result) :
    result = deferredNetChange rules consensus height totalSubsidy ∧
      SourceSignedMoney consensus (deferredContribution rules consensus height totalSubsidy) ∧
        SourceCheckedDeferredDebits consensus (deferredContribution rules consensus height totalSubsidy)
          (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else []) result := by
  simp only [checkedDeferredNetChange] at accepted
  by_cases bounded : signedMoneyRange consensus
      (deferredContribution rules consensus height totalSubsidy) = true
  · rw [ite_eq_left bounded] at accepted
    have trace := checkedSubtractLockboxDisbursements_source consensus
      (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else [])
      _ result bounded accepted
    have value := checkedSubtractLockboxDisbursements_value consensus
      (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else []) _ result accepted
    constructor
    · cases exact : rules.exactCoinbase <;>
        simpa [deferredNetChange, deferredDisbursement, exact] using value
    · refine ⟨?_, trace⟩
      simpa [signedMoneyRange, SourceSignedMoney] using bounded
  · rw [ite_eq_right bounded] at accepted
    simp_all

theorem checkedDeferredNetChange_source (consensus : Consensus) (height : Nat)
    (totalSubsidy result : Int)
    (accepted : checkedDeferredNetChange (rewardsAt consensus height) consensus height totalSubsidy =
      some result) :
    result = sourceDeferredNetChange consensus height totalSubsidy ∧
      SourceCheckedDeferredNetChange consensus height totalSubsidy := by
  obtain ⟨value, contribution, trace⟩ :=
    checkedDeferredNetChange_exact (rewardsAt consensus height) consensus height totalSubsidy result accepted
  have sourceValue : result = sourceDeferredNetChange consensus height totalSubsidy := by
    simpa only [source_deferred_net_change_matches] using value
  refine ⟨sourceValue, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [← source_deferred_contribution_matches] using contribution
  · rw [← source_deferred_contribution_matches consensus height totalSubsidy]
    cases activation : consensus.activations.nu6 <;>
      simpa [sourceValue, rewardsAt, activeAt, sourceActiveAt, scheduledLockboxDisbursements,
        sourceScheduledLockboxDisbursements, activation] using trace

theorem coinbaseClaim_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int) :
    coinbaseClaim (rewardsAt consensus height) consensus height
      (sourceTotalBlockSubsidy consensus height parentReserve) coinbaseValue
      (sourceMinerFees consensus height fees) = true ↔
      SourceCoinbaseClaim consensus height coinbaseValue fees parentReserve := by
  simp only [coinbaseClaim, SourceCoinbaseClaim]
  rw [source_deferred_net_change_matches]
  cases activation : consensus.activations.nu6 with
  | none =>
      simp [rewardsAt, activeAt, sourceActiveAt, activation]
  | some start =>
      by_cases active : start ≤ height <;>
        simp [rewardsAt, activeAt, sourceActiveAt, activation, active]

theorem checkedCoinbaseClaimAndDelta_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int)
    {deferredNetChange totalSubsidy nextNsmValueBalance : Int}
    (accepted : checkedCoinbaseClaimAndDelta (rewardsAt consensus height) consensus height
      coinbaseValue fees parentReserve = some {
        claim := true
        deferredNetChange
        totalSubsidy
        nextNsmValueBalance
      }) :
    deferredNetChange = sourceDeferredNetChange consensus height
        (sourceTotalBlockSubsidy consensus height parentReserve) ∧
      totalSubsidy = sourceTotalBlockSubsidy consensus height parentReserve ∧
        nextNsmValueBalance = sourceNextNsmValueBalance consensus height parentReserve fees ∧
          SourceCheckedCoinbaseClaim consensus height coinbaseValue fees parentReserve := by
  cases nsmChecked : checkedNsmAccounting (rewardsAt consensus height) consensus height fees parentReserve with
  | none =>
      simp [checkedCoinbaseClaimAndDelta, nsmChecked] at accepted
  | some accounting =>
      rcases accounting with ⟨computedTotal, change⟩
      cases deferredChecked : checkedDeferredNetChange (rewardsAt consensus height) consensus height
          computedTotal with
      | none =>
          simp [checkedCoinbaseClaimAndDelta, nsmChecked, deferredChecked] at accepted
      | some computedDelta =>
          cases signedChecked : checkedSignedAdd consensus coinbaseValue computedDelta with
          | none =>
              simp [checkedCoinbaseClaimAndDelta, nsmChecked, deferredChecked, signedChecked] at accepted
          | some claimed =>
              cases availableChecked : checkedAdd consensus computedTotal change.minerFees with
              | none =>
                  simp [checkedCoinbaseClaimAndDelta, nsmChecked, deferredChecked,
                    availableChecked] at accepted
              | some available =>
                  simp [checkedCoinbaseClaimAndDelta, nsmChecked, deferredChecked, signedChecked,
                    availableChecked] at accepted
                  obtain ⟨claimTrue, deltaValue, totalValue, reserveValue⟩ := accepted
                  have nsmSource := checkedNsmAccounting_source consensus height fees parentReserve nsmChecked
                  have sourceTotal := nsmSource.totalSubsidy_eq
                  have sourceChange := nsmSource.change_eq
                  have deferredSource := checkedDeferredNetChange_source consensus height computedTotal
                    computedDelta deferredChecked
                  obtain ⟨coinbaseBound, deltaBound, claimedBound, claimedValue⟩ :=
                    checkedSignedAdd_source signedChecked
                  obtain ⟨_, _, availableBound, availableValue⟩ :=
                    checkedAdd_source availableChecked
                  have sourceDelta : computedDelta = sourceDeferredNetChange consensus height
                      (sourceTotalBlockSubsidy consensus height parentReserve) := by
                    rw [deferredSource.1, sourceTotal]
                  have sourceReserve : change.childReserve =
                      sourceNextNsmValueBalance consensus height parentReserve fees := by
                    simpa [sourceNsmExpectedChange] using congrArg NsmChange.childReserve sourceChange
                  have sourceMiner : change.minerFees = sourceMinerFees consensus height fees := by
                    simpa [sourceNsmExpectedChange] using congrArg NsmChange.minerFees sourceChange
                  have sourceNsm : SourceNsmAccounting consensus height fees parentReserve
                      (sourceTotalBlockSubsidy consensus height parentReserve)
                      (sourceNsmExpectedChange consensus height fees parentReserve) := by
                    simpa [sourceTotal, sourceChange] using nsmSource
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · exact deltaValue.symm.trans sourceDelta
                  · exact totalValue.symm.trans sourceTotal
                  · exact reserveValue.symm.trans sourceReserve
                  · refine {
                      parentReserveValid := sourceNsm.1
                      nsm := sourceNsm
                      deferred := by simpa [sourceTotal] using deferredSource.2
                      coinbaseBound
                      deltaBound := by simpa [sourceDelta] using deltaBound
                      claimedBound := by
                        simpa [claimedValue, sourceDelta] using claimedBound
                      availableBound := by
                        simpa [availableValue, sourceTotal, sourceMiner] using availableBound
                      claim := ?_
                    }
                    apply (coinbaseClaim_source consensus height coinbaseValue fees parentReserve).mp
                    simpa [sourceTotal, sourceMiner] using claimTrue

theorem checkedCoinbaseClaim_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int)
    (accepted : checkedCoinbaseClaim (rewardsAt consensus height) consensus height
      coinbaseValue fees parentReserve = some true) :
    SourceCheckedCoinbaseClaim consensus height coinbaseValue fees parentReserve := by
  simp only [checkedCoinbaseClaim, Option.map_eq_some_iff] at accepted
  obtain ⟨reward, checked, claim⟩ := accepted
  cases reward with
  | mk checkedClaim deferred total next =>
      cases checkedClaim <;> simp_all
      exact (checkedCoinbaseClaimAndDelta_source consensus height coinbaseValue fees parentReserve
        checked).2.2.2

private theorem consume_coinbase_output_match_expansion (predicate : CoinbaseOutputObligation → Bool)
    (obligations : List CoinbaseOutputObligation) :
    consumeCoinbaseOutputMatch predicate obligations =
      (consumeCoinbaseOutputMatch.remove predicate obligations).getD obligations := by
  rfl

private theorem source_remove_coinbase_output_some (predicate : CoinbaseOutputObligation → Bool)
    (eligible : CoinbaseOutputObligation → Prop)
    (matching : ∀ obligation, predicate obligation = true ↔ eligible obligation) :
    ∀ (obligations remaining : List CoinbaseOutputObligation),
      consumeCoinbaseOutputMatch.remove predicate obligations = some remaining →
        SourceConsumeCoinbaseOutput eligible obligations remaining := by
  intro obligations
  induction obligations with
  | nil =>
      intro remaining accepted
      simp [consumeCoinbaseOutputMatch.remove] at accepted
  | cons obligation obligations induction =>
      intro remaining accepted
      cases checked : predicate obligation with
      | true =>
          simp [consumeCoinbaseOutputMatch.remove, checked] at accepted
          subst remaining
          exact Or.inl ⟨(matching obligation).mp checked, rfl⟩
      | false =>
          cases prior : consumeCoinbaseOutputMatch.remove predicate obligations with
          | none => simp [consumeCoinbaseOutputMatch.remove, checked, prior] at accepted
          | some tail =>
              simp [consumeCoinbaseOutputMatch.remove, checked, prior] at accepted
              subst remaining
              refine Or.inr ⟨?_, tail, induction tail prior, rfl⟩
              intro matched
              have contrary := (matching obligation).mpr matched
              simp [checked] at contrary

private theorem source_remove_coinbase_output_none (predicate : CoinbaseOutputObligation → Bool)
    (eligible : CoinbaseOutputObligation → Prop)
    (matching : ∀ obligation, predicate obligation = true ↔ eligible obligation) :
    ∀ obligations, consumeCoinbaseOutputMatch.remove predicate obligations = none →
      SourceConsumeCoinbaseOutput eligible obligations obligations := by
  intro obligations
  induction obligations with
  | nil =>
      intro accepted
      rfl
  | cons obligation obligations induction =>
      intro accepted
      cases checked : predicate obligation with
      | true => simp [consumeCoinbaseOutputMatch.remove, checked] at accepted
      | false =>
          have prior : consumeCoinbaseOutputMatch.remove predicate obligations = none := by
            simpa [consumeCoinbaseOutputMatch.remove, checked] using accepted
          refine Or.inr ⟨?_, obligations, induction prior, rfl⟩
          intro matched
          have contrary := (matching obligation).mpr matched
          simp [checked] at contrary

private theorem consume_coinbase_output_match_source (predicate : CoinbaseOutputObligation → Bool)
    (eligible : CoinbaseOutputObligation → Prop)
    (matching : ∀ obligation, predicate obligation = true ↔ eligible obligation)
    (obligations after : List CoinbaseOutputObligation)
    (accepted : consumeCoinbaseOutputMatch predicate obligations = after) :
    SourceConsumeCoinbaseOutput eligible obligations after := by
  rw [consume_coinbase_output_match_expansion] at accepted
  cases removed : consumeCoinbaseOutputMatch.remove predicate obligations with
  | none =>
      simp [removed] at accepted
      subst after
      exact source_remove_coinbase_output_none predicate eligible matching obligations removed
  | some remaining =>
      simp [removed] at accepted
      subst after
      exact source_remove_coinbase_output_some predicate eligible matching obligations remaining removed

private theorem source_consume_coinbase_outputs (α : Type)
    (predicate : α → CoinbaseOutputObligation → Bool)
    (eligible : α → CoinbaseOutputObligation → Prop)
    (matching : ∀ output obligation, predicate output obligation = true ↔ eligible output obligation) :
    ∀ (outputs : List α) (before after : List CoinbaseOutputObligation),
      outputs.foldl (fun remaining output => consumeCoinbaseOutputMatch (predicate output) remaining) before = after →
        SourceConsumeCoinbaseOutputs eligible outputs before after := by
  intro outputs
  induction outputs with
  | nil =>
      intro before after accepted
      exact accepted.symm
  | cons output outputs induction =>
      intro before after accepted
      let remaining := consumeCoinbaseOutputMatch (predicate output) before
      have consumed : SourceConsumeCoinbaseOutput (eligible output) before remaining :=
        consume_coinbase_output_match_source (predicate output) (eligible output) (matching output)
          before remaining rfl
      refine ⟨remaining, consumed, ?_⟩
      exact induction remaining after (by simpa [remaining] using accepted)

/-- Executable matching consumes direct funding and fixed lockbox obligations
from the same source inventory derived from the checked total subsidy. -/
theorem fundingSatisfied_source (consensus : Consensus) (height : Nat) (totalSubsidy : Int)
    (coinbase : Transaction) (recovered : List RecoveredOutput)
    (accepted : fundingSatisfied (rewardsAt consensus height) consensus height totalSubsidy
      coinbase recovered = true) :
    SourceFundingSatisfied consensus height totalSubsidy coinbase recovered := by
  let required := sourceActiveCoinbaseOutputObligations consensus height totalSubsidy
  let afterShielded := recovered.foldl (fun remaining output =>
    consumeCoinbaseOutputMatch (shieldedCoinbaseOutputMatch output) remaining) required
  let afterTransparent := coinbase.outputs.foldl (fun remaining output =>
    consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch output) remaining) afterShielded
  have shielded : SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch recovered
      required afterShielded :=
    source_consume_coinbase_outputs RecoveredOutput shieldedCoinbaseOutputMatch
      SourceShieldedCoinbaseOutputMatch
      (by
        intro output obligation
        cases obligation <;>
          simp [shieldedCoinbaseOutputMatch, SourceShieldedCoinbaseOutputMatch,
            shieldedFundingMatch, SourceShieldedFundingMatch, and_assoc])
      recovered required afterShielded rfl
  have transparent : SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch coinbase.outputs
      afterShielded afterTransparent :=
    source_consume_coinbase_outputs Output transparentCoinbaseOutputMatch
      SourceTransparentCoinbaseOutputMatch
      (by
        intro output obligation
        cases obligation <;>
          simp [transparentCoinbaseOutputMatch, SourceTransparentCoinbaseOutputMatch,
            transparentFundingMatch, SourceTransparentFundingMatch, and_assoc])
      coinbase.outputs afterShielded afterTransparent rfl
  refine ⟨afterShielded, afterTransparent, shielded, transparent, ?_⟩
  simpa [fundingSatisfied, activeCoinbaseOutputObligations_matches_source, required, afterShielded,
    afterTransparent] using accepted

end Zcash.Validation.Historical
