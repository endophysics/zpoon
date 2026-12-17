module

public import Lean.Elab.Tactic.Omega
public import Zcash.Accounting.Historical

@[expose] public section

namespace Zcash.Accounting.Historical

open Zcash.Network.Historical (nsmFractionDenominator)


/-- A nonnegative consensus amount bounded by the deployment's declared monetary maximum. -/
def NsmMoneyRange (maxMoney value : Int) : Prop :=
  0 ≤ value ∧ value ≤ maxMoney

instance (maxMoney value : Int) : Decidable (NsmMoneyRange maxMoney value) := by
  unfold NsmMoneyRange
  infer_instance

/-- The signed intermediate domain used for each subtraction and addition stage. -/
def NsmSignedRange (maxMoney value : Int) : Prop :=
  -maxMoney ≤ value ∧ value ≤ maxMoney

instance (maxMoney value : Int) : Decidable (NsmSignedRange maxMoney value) := by
  unfold NsmSignedRange
  infer_instance

/-- A coefficient can never exceed the ZIP 237 denominator. -/
def NsmCoefficientDomain (numerator : Nat) : Prop :=
  numerator ≤ nsmFractionDenominator

instance (numerator : Nat) : Decidable (NsmCoefficientDomain numerator) := by
  unfold NsmCoefficientDomain
  infer_instance

/-- A coefficient supports a positive payout from every positive reserve. -/
def NsmPositiveCoefficientDomain (numerator : Nat) : Prop :=
  0 < numerator ∧ NsmCoefficientDomain numerator

/-- The deployment-level portion of the NSM arithmetic domain. -/
def NsmParameterDomain (maxMoney : Int) (numerator : Nat) : Prop :=
  0 ≤ maxMoney ∧ NsmCoefficientDomain numerator

instance (maxMoney : Int) (numerator : Nat) : Decidable (NsmParameterDomain maxMoney numerator) := by
  unfold NsmParameterDomain
  infer_instance

/-- Reissuance is only enabled with a strictly positive selected coefficient. -/
def NsmReissuanceDomain (numerator : Nat) (reissue : Bool) : Prop :=
  reissue = false ∨ 0 < numerator

instance (numerator : Nat) (reissue : Bool) : Decidable (NsmReissuanceDomain numerator reissue) := by
  unfold NsmReissuanceDomain
  infer_instance

/-- ZIP 235: the contribution is floored once over aggregate block fees. -/
def nsmFeeContribution (fees : Int) : Int :=
  (6 * fees) / 10

/-- The miner receives the exact aggregate-fee remainder. -/
def nsmMinerFees (fees : Int) : Int :=
  fees - nsmFeeContribution fees

/-- Ceiling division over signed integers, used only after the source domain has
established a nonnegative dividend and a positive divisor. -/
def nsmCeilingDivide (value divisor : Int) : Int :=
  (value + divisor - 1) / divisor

/-- ZIP 237's prescribed ceiling of the selected fraction of the interpreted
parent reserve. This definition deliberately has no saturation or amount clamp. -/
def nsmAdditionalSubsidy (parentReserve : Int) (numerator : Nat) (reissue : Bool) : Int :=
  if reissue then
    nsmCeilingDivide (parentReserve * (numerator : Int)) (nsmFractionDenominator : Int)
  else 0

/-- The four independently meaningful outcomes of one NU7 NSM transition. -/
structure NsmChange where
  minerFees : Int
  feeContribution : Int
  additionalSubsidy : Int
  childReserve : Int
  deriving Repr, DecidableEq, BEq

/-- The mathematical ZIP 235/237 outcome before checked-range admission. -/
def sourceNsmChange (fees parentReserve : Int) (numerator : Nat) (reissue : Bool) : NsmChange :=
  let feeContribution := nsmFeeContribution fees
  let additionalSubsidy := nsmAdditionalSubsidy parentReserve numerator reissue
  { minerFees := fees - feeContribution
    feeContribution
    additionalSubsidy
    childReserve := parentReserve - additionalSubsidy + feeContribution }

/-- The explicit checked trace. In particular, the reserve is debited in the
signed domain before the aggregate fee contribution is added. -/
def NsmCheckedTrace (maxMoney fees parentReserve : Int) (numerator : Nat) (reissue : Bool) : Prop :=
  NsmParameterDomain maxMoney numerator ∧
    NsmReissuanceDomain numerator reissue ∧
      NsmMoneyRange maxMoney fees ∧
        NsmMoneyRange maxMoney parentReserve ∧
          NsmMoneyRange maxMoney (nsmFeeContribution fees) ∧
            NsmSignedRange maxMoney fees ∧
              NsmSignedRange maxMoney (nsmFeeContribution fees) ∧
                NsmSignedRange maxMoney (nsmMinerFees fees) ∧
                  NsmMoneyRange maxMoney (nsmMinerFees fees) ∧
                    NsmMoneyRange maxMoney (nsmAdditionalSubsidy parentReserve numerator reissue) ∧
                      NsmSignedRange maxMoney parentReserve ∧
                        NsmSignedRange maxMoney
                          (nsmAdditionalSubsidy parentReserve numerator reissue) ∧
                          NsmSignedRange maxMoney
                            (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue) ∧
                            NsmSignedRange maxMoney (nsmFeeContribution fees) ∧
                              NsmSignedRange maxMoney
                                (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
                                  nsmFeeContribution fees) ∧
                                NsmMoneyRange maxMoney
                                  (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
                                    nsmFeeContribution fees)

instance (maxMoney fees parentReserve : Int) (numerator : Nat) (reissue : Bool) :
    Decidable (NsmCheckedTrace maxMoney fees parentReserve numerator reissue) := by
  unfold NsmCheckedTrace NsmParameterDomain NsmReissuanceDomain NsmCoefficientDomain
    NsmMoneyRange NsmSignedRange
  infer_instance

def checkedNsmMoney (maxMoney value : Int) : Option Int :=
  if NsmMoneyRange maxMoney value then some value else none

def checkedNsmSignedSub (maxMoney left right : Int) : Option Int :=
  let result := left - right
  if NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
      NsmSignedRange maxMoney result then some result else none

def checkedNsmSignedAdd (maxMoney left right : Int) : Option Int :=
  let result := left + right
  if NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
      NsmSignedRange maxMoney result then some result else none

private theorem checkedNsmMoney_iff (maxMoney value result : Int) :
    checkedNsmMoney maxMoney value = some result ↔
      NsmMoneyRange maxMoney value ∧ result = value := by
  by_cases accepted : NsmMoneyRange maxMoney value
  · simp [checkedNsmMoney, accepted, eq_comm]
  · simp [checkedNsmMoney, accepted]

private theorem checkedNsmSignedSub_iff (maxMoney left right result : Int) :
    checkedNsmSignedSub maxMoney left right = some result ↔
      NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
        NsmSignedRange maxMoney result ∧ result = left - right := by
  by_cases accepted : NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
      NsmSignedRange maxMoney (left - right)
  · constructor
    · intro found
      have reduced : some (left - right) = some result := by
        simpa [checkedNsmSignedSub, accepted] using found
      have equality : left - right = result := Option.some.inj reduced
      subst result
      exact ⟨accepted.1, accepted.2.1, accepted.2.2, rfl⟩
    · rintro ⟨_, _, _, rfl⟩
      simp [checkedNsmSignedSub, accepted]
  · constructor
    · intro found
      simp [checkedNsmSignedSub, accepted] at found
    · rintro ⟨leftRange, rightRange, resultRange, equality⟩
      subst result
      exact (accepted ⟨leftRange, rightRange, resultRange⟩).elim

private theorem checkedNsmSignedAdd_iff (maxMoney left right result : Int) :
    checkedNsmSignedAdd maxMoney left right = some result ↔
      NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
        NsmSignedRange maxMoney result ∧ result = left + right := by
  by_cases accepted : NsmSignedRange maxMoney left ∧ NsmSignedRange maxMoney right ∧
      NsmSignedRange maxMoney (left + right)
  · constructor
    · intro found
      have reduced : some (left + right) = some result := by
        simpa [checkedNsmSignedAdd, accepted] using found
      have equality : left + right = result := Option.some.inj reduced
      subst result
      exact ⟨accepted.1, accepted.2.1, accepted.2.2, rfl⟩
    · rintro ⟨_, _, _, rfl⟩
      simp [checkedNsmSignedAdd, accepted]
  · constructor
    · intro found
      simp [checkedNsmSignedAdd, accepted] at found
    · rintro ⟨leftRange, rightRange, resultRange, equality⟩
      subst result
      exact (accepted ⟨leftRange, rightRange, resultRange⟩).elim

/-- Independent source admission: exact ZIP formulas plus every validated
operand and intermediate range. -/
def SourceNsmTransition (maxMoney fees parentReserve : Int) (numerator : Nat) (reissue : Bool)
    (change : NsmChange) : Prop :=
  NsmCheckedTrace maxMoney fees parentReserve numerator reissue ∧
    change = sourceNsmChange fees parentReserve numerator reissue

/-- The executable checker retains every range check and the signed reserve
subtraction before adding the aggregate contribution. -/
def checkedNsmTransition (maxMoney fees parentReserve : Int) (numerator : Nat) (reissue : Bool) :
    Option NsmChange :=
  if NsmParameterDomain maxMoney numerator ∧ NsmReissuanceDomain numerator reissue then
    do
      let checkedFees ← checkedNsmMoney maxMoney fees
      let checkedParentReserve ← checkedNsmMoney maxMoney parentReserve
      let feeContribution ← checkedNsmMoney maxMoney (nsmFeeContribution checkedFees)
      let minerFees ← checkedNsmSignedSub maxMoney checkedFees feeContribution
      let minerFees ← checkedNsmMoney maxMoney minerFees
      let additionalSubsidy ← checkedNsmMoney maxMoney
        (nsmAdditionalSubsidy checkedParentReserve numerator reissue)
      let reserveAfterPayout ← checkedNsmSignedSub maxMoney checkedParentReserve additionalSubsidy
      let childReserve ← checkedNsmSignedAdd maxMoney reserveAfterPayout feeContribution
      let childReserve ← checkedNsmMoney maxMoney childReserve
      some { minerFees, feeContribution, additionalSubsidy, childReserve }
  else none

/-- Exact executable/source refinement for the self-contained NU7 arithmetic. -/
theorem checkedNsmTransition_iff_source (maxMoney fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) (change : NsmChange) :
    checkedNsmTransition maxMoney fees parentReserve numerator reissue = some change ↔
      SourceNsmTransition maxMoney fees parentReserve numerator reissue change := by
  unfold SourceNsmTransition
  constructor
  · intro accepted
    unfold checkedNsmTransition at accepted
    by_cases domains : NsmParameterDomain maxMoney numerator ∧ NsmReissuanceDomain numerator reissue
    · rw [ite_eq_left domains] at accepted
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at accepted
      obtain ⟨checkedFees, feesAccepted, checkedParentReserve, parentAccepted,
        feeContribution, contributionAccepted, signedMinerFees, signedMinerAccepted,
        minerFees, minerAccepted, additionalSubsidy, additionalAccepted,
        reserveAfterPayout, payoutAccepted, signedChildReserve, signedChildAccepted,
        childReserve, childAccepted, result⟩ := accepted
      obtain ⟨feesRange, checkedFeesValue⟩ :=
        (checkedNsmMoney_iff maxMoney fees checkedFees).mp feesAccepted
      subst checkedFees
      obtain ⟨parentRange, checkedParentValue⟩ :=
        (checkedNsmMoney_iff maxMoney parentReserve checkedParentReserve).mp parentAccepted
      subst checkedParentReserve
      obtain ⟨contributionRange, feeContributionValue⟩ :=
        (checkedNsmMoney_iff maxMoney (nsmFeeContribution fees) feeContribution).mp
          contributionAccepted
      subst feeContribution
      obtain ⟨feesSigned, contributionSigned, minerSigned, signedMinerValue⟩ :=
        (checkedNsmSignedSub_iff maxMoney fees (nsmFeeContribution fees) signedMinerFees).mp
          signedMinerAccepted
      subst signedMinerFees
      obtain ⟨minerRange, minerValue⟩ :=
        (checkedNsmMoney_iff maxMoney (nsmMinerFees fees) minerFees).mp minerAccepted
      subst minerFees
      obtain ⟨additionalRange, additionalValue⟩ :=
        (checkedNsmMoney_iff maxMoney (nsmAdditionalSubsidy parentReserve numerator reissue)
          additionalSubsidy).mp additionalAccepted
      subst additionalSubsidy
      obtain ⟨parentSigned, additionalSigned, payoutSigned, payoutValue⟩ :=
        (checkedNsmSignedSub_iff maxMoney parentReserve
          (nsmAdditionalSubsidy parentReserve numerator reissue) reserveAfterPayout).mp
          payoutAccepted
      subst reserveAfterPayout
      obtain ⟨_, contributionSignedForAdd, childSigned, signedChildValue⟩ :=
        (checkedNsmSignedAdd_iff maxMoney
          (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue)
          (nsmFeeContribution fees) signedChildReserve).mp signedChildAccepted
      subst signedChildReserve
      obtain ⟨childRange, childValue⟩ :=
        (checkedNsmMoney_iff maxMoney
          (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
            nsmFeeContribution fees) childReserve).mp childAccepted
      subst childReserve
      refine ⟨⟨domains.1, domains.2, feesRange, parentRange, contributionRange,
        feesSigned, contributionSigned, minerSigned, minerRange, additionalRange,
        parentSigned, additionalSigned, payoutSigned, contributionSignedForAdd,
        childSigned, childRange⟩, ?_⟩
      change change = ⟨fees - nsmFeeContribution fees, nsmFeeContribution fees,
        nsmAdditionalSubsidy parentReserve numerator reissue,
        parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees⟩
      simpa only [nsmMinerFees] using result.symm
    · rw [ite_eq_right domains] at accepted
      simp at accepted
  · rintro ⟨trace, equality⟩
    subst change
    obtain ⟨parameters, reissuance, feesRange, parentRange, contributionRange,
      feesSigned, contributionSigned, minerSigned, minerRange, additionalRange,
      parentSigned, additionalSigned, payoutSigned, contributionSignedForAdd,
      childSigned, childRange⟩ := trace
    have domains : NsmParameterDomain maxMoney numerator ∧ NsmReissuanceDomain numerator reissue :=
      ⟨parameters, reissuance⟩
    have checkedFees : checkedNsmMoney maxMoney fees = some fees :=
      (checkedNsmMoney_iff maxMoney fees fees).mpr ⟨feesRange, rfl⟩
    have checkedParentReserve : checkedNsmMoney maxMoney parentReserve = some parentReserve :=
      (checkedNsmMoney_iff maxMoney parentReserve parentReserve).mpr ⟨parentRange, rfl⟩
    have checkedContribution : checkedNsmMoney maxMoney (nsmFeeContribution fees) =
        some (nsmFeeContribution fees) :=
      (checkedNsmMoney_iff maxMoney (nsmFeeContribution fees) (nsmFeeContribution fees)).mpr
        ⟨contributionRange, rfl⟩
    have checkedSignedMiner : checkedNsmSignedSub maxMoney fees (nsmFeeContribution fees) =
        some (nsmMinerFees fees) :=
      (checkedNsmSignedSub_iff maxMoney fees (nsmFeeContribution fees) (nsmMinerFees fees)).mpr
        ⟨feesSigned, contributionSigned, minerSigned, by simp [nsmMinerFees]⟩
    have checkedMiner : checkedNsmMoney maxMoney (nsmMinerFees fees) = some (nsmMinerFees fees) :=
      (checkedNsmMoney_iff maxMoney (nsmMinerFees fees) (nsmMinerFees fees)).mpr
        ⟨minerRange, rfl⟩
    have checkedAdditional : checkedNsmMoney maxMoney
        (nsmAdditionalSubsidy parentReserve numerator reissue) =
        some (nsmAdditionalSubsidy parentReserve numerator reissue) :=
      (checkedNsmMoney_iff maxMoney (nsmAdditionalSubsidy parentReserve numerator reissue)
        (nsmAdditionalSubsidy parentReserve numerator reissue)).mpr ⟨additionalRange, rfl⟩
    have checkedPayout : checkedNsmSignedSub maxMoney parentReserve
        (nsmAdditionalSubsidy parentReserve numerator reissue) =
        some (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue) :=
      (checkedNsmSignedSub_iff maxMoney parentReserve
        (nsmAdditionalSubsidy parentReserve numerator reissue)
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue)).mpr
        ⟨parentSigned, additionalSigned, payoutSigned, rfl⟩
    have checkedSignedChild : checkedNsmSignedAdd maxMoney
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue)
        (nsmFeeContribution fees) =
        some (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees) :=
      (checkedNsmSignedAdd_iff maxMoney
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue)
        (nsmFeeContribution fees)
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees)).mpr
        ⟨payoutSigned, contributionSignedForAdd, childSigned, rfl⟩
    have checkedChild : checkedNsmMoney maxMoney
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees) =
        some (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees) :=
      (checkedNsmMoney_iff maxMoney
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees)
        (parentReserve - nsmAdditionalSubsidy parentReserve numerator reissue +
          nsmFeeContribution fees)).mpr ⟨childRange, rfl⟩
    unfold checkedNsmTransition
    rw [ite_eq_left domains]
    simp [checkedFees, checkedParentReserve, checkedContribution, checkedSignedMiner,
      checkedAdditional, checkedPayout, checkedSignedChild, checkedChild, sourceNsmChange]
    rw [checkedMiner]
    rfl

/-- A successful checker result provides the independently stated source rule. -/
theorem checkedNsmTransition_refines (maxMoney fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) (change : NsmChange)
    (accepted : checkedNsmTransition maxMoney fees parentReserve numerator reissue = some change) :
    SourceNsmTransition maxMoney fees parentReserve numerator reissue change :=
  (checkedNsmTransition_iff_source maxMoney fees parentReserve numerator reissue change).mp accepted

/-- Every source-admitted change can be materialized by the checked transition. -/
theorem sourceNsmTransition_checked (maxMoney fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) (change : NsmChange)
    (source : SourceNsmTransition maxMoney fees parentReserve numerator reissue change) :
    checkedNsmTransition maxMoney fees parentReserve numerator reissue = some change :=
  (checkedNsmTransition_iff_source maxMoney fees parentReserve numerator reissue change).mpr source

/-- ZIP 235 preserves aggregate fees exactly. -/
theorem sourceNsmChange_fee_conservation (fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) :
    (sourceNsmChange fees parentReserve numerator reissue).minerFees +
        (sourceNsmChange fees parentReserve numerator reissue).feeContribution = fees := by
  simp [sourceNsmChange]

/-- The reserve coordinate changes by contribution less additional subsidy. -/
theorem sourceNsmChange_reserve_delta (fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) :
    (sourceNsmChange fees parentReserve numerator reissue).childReserve - parentReserve =
      (sourceNsmChange fees parentReserve numerator reissue).feeContribution -
        (sourceNsmChange fees parentReserve numerator reissue).additionalSubsidy := by
  simp [sourceNsmChange]
  omega

/-- The additional subsidy and reserve contribution offset in the monetary-base
plus-reserve sum. A caller adds its scheduled-subsidy delta separately. -/
theorem sourceNsmChange_reserve_conservation (fees parentReserve : Int) (numerator : Nat)
    (reissue : Bool) :
    (sourceNsmChange fees parentReserve numerator reissue).additionalSubsidy -
        (sourceNsmChange fees parentReserve numerator reissue).feeContribution +
          (sourceNsmChange fees parentReserve numerator reissue).childReserve = parentReserve := by
  simp [sourceNsmChange]
  omega

/-- Reissuance is disabled before its selected height. -/
theorem nsmAdditionalSubsidy_before_reissuance (parentReserve : Int) (numerator : Nat) :
    nsmAdditionalSubsidy parentReserve numerator false = 0 := by
  simp [nsmAdditionalSubsidy]

/-- A zero interpreted reserve has no additional subsidy, including after the
reissuance height. -/
theorem nsmAdditionalSubsidy_zero_reserve (numerator : Nat) (reissue : Bool) :
    nsmAdditionalSubsidy 0 numerator reissue = 0 := by
  cases reissue
  · simp [nsmAdditionalSubsidy]
  · unfold nsmAdditionalSubsidy nsmCeilingDivide
    simp only [↓reduceIte, Int.zero_mul, Int.zero_add]
    apply Int.ediv_eq_zero_of_lt
    · simp [nsmFractionDenominator]
    · simp [nsmFractionDenominator]

/-- The ceiling amount is nonnegative for every nonnegative interpreted reserve. -/
theorem nsmAdditionalSubsidy_nonnegative (parentReserve : Int) (numerator : Nat)
    (reissue : Bool) (reserveNonnegative : 0 ≤ parentReserve) :
    0 ≤ nsmAdditionalSubsidy parentReserve numerator reissue := by
  cases reissue
  · simp [nsmAdditionalSubsidy]
  · unfold nsmAdditionalSubsidy nsmCeilingDivide
    apply Int.ediv_nonneg
    · have numeratorNonnegative : 0 ≤ (numerator : Int) := Int.natCast_nonneg numerator
      have productNonnegative : 0 ≤ parentReserve * (numerator : Int) :=
        Int.mul_nonneg reserveNonnegative numeratorNonnegative
      simp [nsmFractionDenominator]
      omega
    · simp [nsmFractionDenominator]

/-- Under the ZIP coefficient bound, the ceiling payout cannot exceed the
interpreted parent reserve. -/
theorem nsmAdditionalSubsidy_le_parentReserve (parentReserve : Int) (numerator : Nat)
    (reserveNonnegative : 0 ≤ parentReserve) (coefficient : NsmCoefficientDomain numerator) :
    nsmAdditionalSubsidy parentReserve numerator true ≤ parentReserve := by
  unfold nsmAdditionalSubsidy nsmCeilingDivide
  change (parentReserve * (numerator : Int) + 10_000_000_000 - 1) / 10_000_000_000 ≤
    parentReserve
  apply (Int.ediv_le_iff_le_mul (by omega)).mpr
  unfold NsmCoefficientDomain nsmFractionDenominator at coefficient
  have coefficientInt : (numerator : Int) ≤ 10_000_000_000 := by
    omega
  have productBound : parentReserve * (numerator : Int) ≤ parentReserve * 10_000_000_000 :=
    Int.mul_le_mul_of_nonneg_left coefficientInt reserveNonnegative
  omega

/-- A positive reserve reissues a positive zatoshi once reissuance is enabled
and the selected coefficient is positive. -/
theorem nsmAdditionalSubsidy_positive (parentReserve : Int) (numerator : Nat)
    (reservePositive : 0 < parentReserve) (coefficient : NsmPositiveCoefficientDomain numerator) :
    0 < nsmAdditionalSubsidy parentReserve numerator true := by
  unfold nsmAdditionalSubsidy nsmCeilingDivide
  change 0 < (parentReserve * (numerator : Int) + 10_000_000_000 - 1) / 10_000_000_000
  have numeratorPositive : 0 < (numerator : Int) := by
    unfold NsmPositiveCoefficientDomain at coefficient
    omega
  have productPositive : 0 < parentReserve * (numerator : Int) :=
    Int.mul_pos reservePositive numeratorPositive
  have oneLe : (1 : Int) ≤
      (parentReserve * (numerator : Int) + 10_000_000_000 - 1) / 10_000_000_000 := by
    apply Int.le_ediv_of_mul_le
    · omega
    · omega
  omega

/-- An admitted enabled transition has a strictly positive payout from every
positive interpreted parent reserve. -/
theorem nsmAdditionalSubsidy_positive_of_checkedTrace (maxMoney fees parentReserve : Int)
    (numerator : Nat) (reissue : Bool)
    (trace : NsmCheckedTrace maxMoney fees parentReserve numerator reissue)
    (reservePositive : 0 < parentReserve) (enabled : reissue = true) :
    0 < nsmAdditionalSubsidy parentReserve numerator reissue := by
  subst reissue
  obtain ⟨parameters, reissuance, _⟩ := trace
  have numeratorPositive : 0 < numerator := by
    simpa [NsmReissuanceDomain] using reissuance
  exact nsmAdditionalSubsidy_positive parentReserve numerator reservePositive
    ⟨numeratorPositive, parameters.2⟩

/-- The additional subsidy is selected from the interpreted parent reserve and
parameters only; current-block fees cannot affect it. -/
theorem sourceNsmChange_additionalSubsidy_independent_of_currentFees
    (parentReserve : Int) (numerator : Nat) (reissue : Bool) (fees₁ fees₂ : Int)
    (_ : NsmCoefficientDomain numerator) :
    (sourceNsmChange fees₁ parentReserve numerator reissue).additionalSubsidy =
      (sourceNsmChange fees₂ parentReserve numerator reissue).additionalSubsidy := by
  simp [sourceNsmChange]


/-- Zebra physically records the NSM seed with activation-block accounting,
whereas ZIP 237 assigns its logical value to the parent at `activation - 1`.
This is the bare interpretation relation; it has no chain-state dependency. -/
def nsmLogicalReserve (activation : Nat) (initialReserve storedReserve : Int) (height : Nat) : Int :=
  if height = activation - 1 then storedReserve + initialReserve else storedReserve

/-- The four boundary observations of the source/storage interpretation. -/
theorem nsmLogicalReserve_boundary_cases (activation : Nat) (initialReserve storedReserve : Int)
    (activationAtLeastTwo : 2 ≤ activation) :
    nsmLogicalReserve activation initialReserve storedReserve (activation - 2) = storedReserve ∧
      nsmLogicalReserve activation initialReserve storedReserve (activation - 1) =
        storedReserve + initialReserve ∧
        nsmLogicalReserve activation initialReserve storedReserve activation = storedReserve ∧
          nsmLogicalReserve activation initialReserve storedReserve (activation + 1) = storedReserve := by
  have beforePrevious : activation - 2 ≠ activation - 1 := by omega
  have activationNotPrevious : activation ≠ activation - 1 := by omega
  have afterNotPrevious : activation + 1 ≠ activation - 1 := by omega
  simp [nsmLogicalReserve, beforePrevious, activationNotPrevious, afterNotPrevious]

/-- The interpretation adds the seed only at the logical predecessor; at
activation it reads the physical stored value without a second addition. -/
theorem nsmLogicalReserve_seed_exactly_once (activation : Nat) (initialReserve storedReserve : Int)
    (activationPositive : 1 ≤ activation) :
    nsmLogicalReserve activation initialReserve 0 (activation - 1) = initialReserve ∧
      nsmLogicalReserve activation initialReserve storedReserve activation = storedReserve := by
  have activationNotPrevious : activation ≠ activation - 1 := by omega
  simp [nsmLogicalReserve, activationNotPrevious]

/-- In particular, Zebra's activation-time physical seed represents, rather
than duplicates, the source's logical predecessor seed. -/
theorem nsmLogicalReserve_stored_seed_not_duplicated (activation : Nat) (initialReserve : Int)
    (activationPositive : 1 ≤ activation) :
    nsmLogicalReserve activation initialReserve initialReserve activation = initialReserve := by
  have activationNotPrevious : activation ≠ activation - 1 := by omega
  simp [nsmLogicalReserve, activationNotPrevious]

/-- With Zebra's physical activation-time seed, the source predecessor value
and activation value are the same one reserve, not two seed credits. -/
theorem nsmLogicalReserve_seed_handoff (activation : Nat) (initialReserve : Int)
    (activationPositive : 1 ≤ activation) :
    nsmLogicalReserve activation initialReserve 0 (activation - 1) =
      nsmLogicalReserve activation initialReserve initialReserve activation ∧
        nsmLogicalReserve activation initialReserve initialReserve activation = initialReserve := by
  obtain ⟨predecessor, activationValue⟩ :=
    nsmLogicalReserve_seed_exactly_once activation initialReserve initialReserve activationPositive
  exact ⟨predecessor.trans activationValue.symm, activationValue⟩

end Zcash.Accounting.Historical
