module

public import Lean.Elab.Tactic.Omega
public import Zcash.Accounting.ArithmeticProofs
public import Zcash.Transaction.ContextProofs
public import Zcash.Accounting.Exec

@[expose] public section

namespace Zcash.Accounting

open Zcash.Network Zcash.Transaction.Context

private theorem nonnegativeAmount_is_signed {value : Int}
    (valid : ValidAmount false value) : ValidAmount true value := by
  simp [ValidAmount, SignedAmountRange, NonnegativeAmountRange, maxMoney] at valid ⊢
  omega

private theorem transparentStages_total_valid (accumulator total : Int) (values : List Int) :
    TransparentStages accumulator values total → ValidAmount false total := by
  induction values generalizing accumulator total with
  | nil =>
      intro stages
      rcases stages with ⟨valid, same⟩
      rw [same]
      exact valid
  | cons value remaining inductionHypothesis =>
      intro stages
      rcases stages with ⟨_, _, _, laterStages⟩
      exact inductionHypothesis _ _ laterStages

private theorem sumTransparentFrom_iff (accumulator total : Int) (values : List Int) :
    sumTransparentFrom accumulator values = some total ↔
      TransparentStages accumulator values total := by
  induction values generalizing accumulator total with
  | nil =>
      exact checkedAmount_iff false accumulator total
  | cons value remaining inductionHypothesis =>
      constructor
      · intro summed
        cases addition : checkedAdd false accumulator value with
        | none => simp [sumTransparentFrom, addition] at summed
        | some next =>
            have later : sumTransparentFrom next remaining = some total := by
              simpa [sumTransparentFrom, addition] using summed
            obtain ⟨accumulatorValid, valueValid, nextEquals, nextValid⟩ :=
              (checkedAdd_iff false accumulator value next).mp addition
            refine ⟨accumulatorValid, valueValid, ?_, ?_⟩
            · rw [← nextEquals]
              exact nextValid
            · rw [← nextEquals]
              exact (inductionHypothesis next total).mp later
      · intro stages
        rcases stages with ⟨accumulatorValid, valueValid, nextValid, laterStages⟩
        have addition : checkedAdd false accumulator value = some (accumulator + value) :=
          (checkedAdd_iff false accumulator value (accumulator + value)).mpr
            ⟨accumulatorValid, valueValid, rfl, nextValid⟩
        have later : sumTransparentFrom (accumulator + value) remaining = some total :=
          (inductionHypothesis (accumulator + value) total).mpr laterStages
        simpa [sumTransparentFrom, addition] using later

private theorem sumTransparent_iff (values : List Int) (total : Int) :
    sumTransparent values = some total ↔ TransparentStages 0 values total :=
  sumTransparentFrom_iff 0 total values

private theorem accountingTotals_iff (input : AccountingInput) (outputTotal inputTotal : Int) :
    accountingTotals input = some (outputTotal, inputTotal) ↔
      AccountingTotalsSpec input outputTotal inputTotal := by
  constructor
  · intro totals
    unfold accountingTotals at totals
    cases rawNetwork : networkOfRaw input.network with
    | none => simp [rawNetwork] at totals
    | some network =>
        by_cases validHeight : ValidContextHeight input.height
        · cases transparentResult : sumTransparent input.transparent with
          | none => simp [rawNetwork, validHeight, transparentResult] at totals
          | some transparentTotal =>
              cases saplingResult : checkedSub true transparentTotal input.sapling with
              | none => simp [rawNetwork, validHeight, transparentResult, saplingResult] at totals
              | some afterSapling =>
                  cases orchardResult : checkedSub true afterSapling input.orchard with
                  | none =>
                      simp [rawNetwork, validHeight, transparentResult, saplingResult,
                        orchardResult] at totals
                  | some afterOrchard =>
                      cases ironwoodResult : checkedSub true afterOrchard input.ironwood with
                      | none =>
                          simp [rawNetwork, validHeight, transparentResult, saplingResult,
                            orchardResult, ironwoodResult] at totals
                      | some afterIronwood =>
                          cases deferredResult : checkedAdd true afterIronwood input.deferred with
                          | none =>
                              simp [rawNetwork, validHeight, transparentResult, saplingResult,
                                orchardResult, ironwoodResult, deferredResult] at totals
                          | some actualOutput =>
                              cases feeResult : checkedAmount false input.fees with
                              | none =>
                                  simp [rawNetwork, validHeight, transparentResult, saplingResult,
                                    orchardResult, ironwoodResult, deferredResult, feeResult] at totals
                              | some checkedFees =>
                                  let contribution :=
                                    nsmFeeContribution network input.height checkedFees
                                  cases claimableResult :
                                      checkedSub false checkedFees contribution with
                                  | none =>
                                      simp [rawNetwork, validHeight, transparentResult,
                                        saplingResult, orchardResult, ironwoodResult, deferredResult,
                                        feeResult, contribution, claimableResult] at totals
                                  | some claimableFees =>
                                      cases inputResult :
                                          checkedAdd false input.subsidy claimableFees with
                                      | none =>
                                          simp [rawNetwork, validHeight, transparentResult,
                                            saplingResult, orchardResult, ironwoodResult,
                                            deferredResult, feeResult, contribution, claimableResult,
                                            inputResult] at totals
                                      | some actualInput =>
                                          have totalEquality :
                                              (actualOutput, actualInput) =
                                                (outputTotal, inputTotal) := by
                                            simpa [rawNetwork, validHeight, transparentResult,
                                              saplingResult, orchardResult, ironwoodResult, deferredResult,
                                              feeResult, contribution, claimableResult, inputResult] using totals
                                          have outputEquality : actualOutput = outputTotal :=
                                            congrArg Prod.fst totalEquality
                                          have inputEquality : actualInput = inputTotal :=
                                            congrArg Prod.snd totalEquality
                                          have transparentStages :
                                              TransparentStages 0 input.transparent transparentTotal :=
                                            (sumTransparent_iff input.transparent transparentTotal).mp
                                              transparentResult
                                          have transparentNonnegative :
                                              ValidAmount false transparentTotal :=
                                            transparentStages_total_valid 0 transparentTotal input.transparent
                                              transparentStages
                                          have transparentSigned : ValidAmount true transparentTotal :=
                                            nonnegativeAmount_is_signed transparentNonnegative
                                          obtain ⟨_, saplingValid, saplingEquality, afterSaplingValid⟩ :=
                                            (checkedSub_iff true transparentTotal input.sapling afterSapling).mp
                                              saplingResult
                                          obtain ⟨_, orchardValid, orchardEquality, afterOrchardValid⟩ :=
                                            (checkedSub_iff true afterSapling input.orchard afterOrchard).mp
                                              orchardResult
                                          obtain ⟨_, ironwoodValid, ironwoodEquality, afterIronwoodValid⟩ :=
                                            (checkedSub_iff true afterOrchard input.ironwood afterIronwood).mp
                                              ironwoodResult
                                          obtain ⟨_, deferredValid, deferredEquality, actualOutputValid⟩ :=
                                            (checkedAdd_iff true afterIronwood input.deferred actualOutput).mp
                                              deferredResult
                                          obtain ⟨feesValid, feesEquality⟩ :=
                                            (checkedAmount_iff false input.fees checkedFees).mp feeResult
                                          obtain ⟨_, contributionValid, claimableEquality,
                                            claimableValid⟩ :=
                                            (checkedSub_iff false checkedFees contribution claimableFees).mp
                                              claimableResult
                                          obtain ⟨subsidyValid, _, inputEqualityStage,
                                            actualInputValid⟩ :=
                                            (checkedAdd_iff false input.subsidy claimableFees actualInput).mp
                                              inputResult
                                          have contributionEquality : contribution =
                                              nsmFeeContribution network input.height input.fees := by
                                            simp [contribution, feesEquality]
                                          refine ⟨network, transparentTotal, claimableFees, rawNetwork,
                                            validHeight, ?_, ?_⟩
                                          · refine ⟨transparentStages, transparentNonnegative, transparentSigned,
                                              saplingValid, orchardValid, ironwoodValid, deferredValid, ?_, ?_,
                                              ?_, ?_, ?_⟩
                                            · rw [← saplingEquality]
                                              exact afterSaplingValid
                                            · rw [← saplingEquality, ← orchardEquality]
                                              exact afterOrchardValid
                                            · rw [← saplingEquality, ← orchardEquality, ← ironwoodEquality]
                                              exact afterIronwoodValid
                                            · rw [← saplingEquality, ← orchardEquality, ← ironwoodEquality,
                                                ← deferredEquality]
                                              exact actualOutputValid
                                            · rw [← outputEquality, ← saplingEquality, ← orchardEquality,
                                                ← ironwoodEquality]
                                              exact deferredEquality
                                          · refine ⟨feesValid, subsidyValid, ?_, ?_, ?_, ?_, ?_⟩
                                            · rw [← contributionEquality]
                                              exact contributionValid
                                            · simpa only [claimableEquality, feesEquality, contributionEquality] using claimableValid
                                            · simpa only [feesEquality, contributionEquality] using claimableEquality
                                            · rw [← inputEqualityStage]
                                              exact actualInputValid
                                            · rw [← inputEquality]
                                              exact inputEqualityStage
        · simp [rawNetwork, validHeight] at totals
  · rintro ⟨network, transparentTotal, claimableFees, rawNetwork, validHeight,
      outputStages, inputStages⟩
    rcases outputStages with
      ⟨transparentStages, transparentNonnegative, transparentSigned,
        saplingValid, orchardValid, ironwoodValid, deferredValid,
        afterSaplingValid, afterOrchardValid, afterIronwoodValid,
        outputValid, outputEquality⟩
    rcases inputStages with
      ⟨feesValid, subsidyValid, contributionValid, claimableValid,
        claimableEquality, inputValid, inputEquality⟩
    have transparentResult :
        sumTransparent input.transparent = some transparentTotal :=
      (sumTransparent_iff input.transparent transparentTotal).mpr transparentStages
    have saplingResult :
        checkedSub true transparentTotal input.sapling =
          some (transparentTotal - input.sapling) :=
      (checkedSub_iff true transparentTotal input.sapling
        (transparentTotal - input.sapling)).mpr
        ⟨transparentSigned, saplingValid, rfl, afterSaplingValid⟩
    have orchardResult :
        checkedSub true (transparentTotal - input.sapling) input.orchard =
          some (transparentTotal - input.sapling - input.orchard) :=
      (checkedSub_iff true (transparentTotal - input.sapling) input.orchard
        (transparentTotal - input.sapling - input.orchard)).mpr
        ⟨afterSaplingValid, orchardValid, rfl, afterOrchardValid⟩
    have ironwoodResult :
        checkedSub true (transparentTotal - input.sapling - input.orchard) input.ironwood =
          some (transparentTotal - input.sapling - input.orchard - input.ironwood) :=
      (checkedSub_iff true (transparentTotal - input.sapling - input.orchard)
        input.ironwood
        (transparentTotal - input.sapling - input.orchard - input.ironwood)).mpr
        ⟨afterOrchardValid, ironwoodValid, rfl, afterIronwoodValid⟩
    have deferredResult :
        checkedAdd true (transparentTotal - input.sapling - input.orchard - input.ironwood)
          input.deferred = some outputTotal :=
      (checkedAdd_iff true
        (transparentTotal - input.sapling - input.orchard - input.ironwood)
        input.deferred outputTotal).mpr
        ⟨afterIronwoodValid, deferredValid, outputEquality,
          by simpa only [outputEquality] using outputValid⟩
    have feeResult : checkedAmount false input.fees = some input.fees :=
      (checkedAmount_iff false input.fees input.fees).mpr ⟨feesValid, rfl⟩
    have claimableResult :
        checkedSub false input.fees (nsmFeeContribution network input.height input.fees) =
          some claimableFees :=
      (checkedSub_iff false input.fees
        (nsmFeeContribution network input.height input.fees) claimableFees).mpr
        ⟨feesValid, contributionValid, claimableEquality,
          by simpa only [claimableEquality] using claimableValid⟩
    have inputResult :
        checkedAdd false input.subsidy claimableFees = some inputTotal :=
      (checkedAdd_iff false input.subsidy claimableFees inputTotal).mpr
        ⟨subsidyValid, by simpa only [claimableEquality] using claimableValid,
          inputEquality, by simpa only [inputEquality] using inputValid⟩
    simp [accountingTotals, rawNetwork, validHeight, transparentResult, saplingResult,
      orchardResult, ironwoodResult, deferredResult, feeResult, claimableResult, inputResult]

/-- Acceptance is exactly the staged mathematical accounting specification. -/
theorem checkAccounting_accept_iff (input : AccountingInput) :
    checkAccounting input = .accept ↔ AccountingSpec input := by
  unfold checkAccounting AccountingSpec
  cases rawNetwork : networkOfRaw input.network with
  | none => simp
  | some network =>
      by_cases validHeight : ValidContextHeight input.height
      · by_cases canopyOrLater : UpgradeAtLeast (selectUpgrade network input.height) .canopy
        · cases totals : accountingTotals input with
          | none =>
              constructor
              · simp [validHeight, canopyOrLater]
              · rintro ⟨specificationNetwork, outputTotal, inputTotal, rawSpecification,
                  validSpecificationHeight, specificationCanopy, totalsSpecification, _⟩
                have totalsResult : accountingTotals input = some (outputTotal, inputTotal) :=
                  (accountingTotals_iff input outputTotal inputTotal).mpr totalsSpecification
                rw [totals] at totalsResult
                simp at totalsResult
          | some totalsPair =>
              rcases totalsPair with ⟨outputTotal, inputTotal⟩
              have totalsSpecification : AccountingTotalsSpec input outputTotal inputTotal :=
                (accountingTotals_iff input outputTotal inputTotal).mp totals
              by_cases nu6OrLater : UpgradeAtLeast (selectUpgrade network input.height) .nu6
              · constructor
                · intro accepted
                  have comparison : outputTotal = inputTotal := by
                    simpa [rawNetwork, validHeight, canopyOrLater, totals, nu6OrLater] using accepted
                  exact ⟨network, outputTotal, inputTotal, rfl, validHeight, canopyOrLater,
                    totalsSpecification, by simp [nu6OrLater, comparison]⟩
                · rintro ⟨specificationNetwork, specificationOutput, specificationInput,
                    rawSpecification, validSpecificationHeight, specificationCanopy,
                    specificationTotals, specificationComparison⟩
                  have networkEquality : specificationNetwork = network := by
                    simpa [rawNetwork] using rawSpecification.symm
                  subst specificationNetwork
                  have specificationResult :
                      accountingTotals input = some (specificationOutput, specificationInput) :=
                    (accountingTotals_iff input specificationOutput specificationInput).mpr
                      specificationTotals
                  have totalsEquality :
                      (specificationOutput, specificationInput) = (outputTotal, inputTotal) :=
                    Option.some.inj (specificationResult.symm.trans totals)
                  have outputEquality : specificationOutput = outputTotal :=
                    congrArg Prod.fst totalsEquality
                  have inputEquality : specificationInput = inputTotal :=
                    congrArg Prod.snd totalsEquality
                  have comparison : specificationOutput = specificationInput := by
                    simpa [nu6OrLater] using specificationComparison
                  rw [outputEquality, inputEquality] at comparison
                  simp [validHeight, canopyOrLater, nu6OrLater, comparison]
              · constructor
                · intro accepted
                  have comparison : outputTotal ≤ inputTotal := by
                    simpa [rawNetwork, validHeight, canopyOrLater, totals, nu6OrLater] using accepted
                  exact ⟨network, outputTotal, inputTotal, rfl, validHeight, canopyOrLater,
                    totalsSpecification, by simp [nu6OrLater, comparison]⟩
                · rintro ⟨specificationNetwork, specificationOutput, specificationInput,
                    rawSpecification, validSpecificationHeight, specificationCanopy,
                    specificationTotals, specificationComparison⟩
                  have networkEquality : specificationNetwork = network := by
                    simpa [rawNetwork] using rawSpecification.symm
                  subst specificationNetwork
                  have specificationResult :
                      accountingTotals input = some (specificationOutput, specificationInput) :=
                    (accountingTotals_iff input specificationOutput specificationInput).mpr
                      specificationTotals
                  have totalsEquality :
                      (specificationOutput, specificationInput) = (outputTotal, inputTotal) :=
                    Option.some.inj (specificationResult.symm.trans totals)
                  have outputEquality : specificationOutput = outputTotal :=
                    congrArg Prod.fst totalsEquality
                  have inputEquality : specificationInput = inputTotal :=
                    congrArg Prod.snd totalsEquality
                  have comparison : specificationOutput ≤ specificationInput := by
                    simpa [nu6OrLater] using specificationComparison
                  rw [outputEquality, inputEquality] at comparison
                  simp [validHeight, canopyOrLater, nu6OrLater, comparison]
        · simp [validHeight, canopyOrLater]
      · simp [validHeight]

/-- Unsupported network and pre-Canopy era normalize before invalid amount fields. -/
theorem checkAccounting_domain_precedes_invalid_amount :
    checkAccounting {
      network := 2, height := 2726400, fees := -1, subsidy := 0, deferred := 0,
      transparent := [], sapling := 0, orchard := 0, ironwood := 0
    } = .unsupported ∧
    checkAccounting {
      network := 0, height := 1, fees := -1, subsidy := 0, deferred := 0,
      transparent := [], sapling := 0, orchard := 0, ironwood := 0
    } = .unsupported := by
  decide

/-- A negative Ironwood balance increases the permitted payout and must be subtracted separately. -/
theorem accounting_ironwood_payout :
    checkAccounting {
      network := 0, height := 3428143, fees := 0, subsidy := 10, deferred := 0,
      transparent := [9], sapling := 0, orchard := 0, ironwood := -1
    } = .accept ∧
    checkAccounting {
      network := 0, height := 3428143, fees := 0, subsidy := 10, deferred := 0,
      transparent := [9], sapling := 0, orchard := 0, ironwood := 0
    } = .reject := by
  decide

/-- Before NU6, a miner may underclaim an otherwise valid subsidy. -/
theorem accounting_pre_nu6_underclaim :
    checkAccounting {
      network := 0, height := 1046400, fees := 0, subsidy := 10, deferred := 0,
      transparent := [9], sapling := 0, orchard := 0, ironwood := 0
    } = .accept := by
  decide

/-- From NU6 onward, the same underclaim is rejected because equality is required. -/
theorem accounting_nu6_underclaim :
    checkAccounting {
      network := 0, height := 2726400, fees := 0, subsidy := 10, deferred := 0,
      transparent := [9], sapling := 0, orchard := 0, ironwood := 0
    } = .reject := by
  decide

end Zcash.Accounting
