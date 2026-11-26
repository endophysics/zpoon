import Zcash.Accounting.Historical.Exec
import Zcash.Accounting.Historical.Spec
import Zcash.Upgrades.Historical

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
  rfl

theorem source_founders_payment_matches (consensus : Consensus) (height : Nat) :
    sourceFoundersPayment consensus height =
      foundersPayment (rewardsAt consensus height) consensus.subsidy height := by
  rfl

theorem activeFundingObligations_matches_source (consensus : Consensus) (height : Nat) :
    activeFundingObligations (rewardsAt consensus height) consensus height =
      sourceActiveFundingObligations consensus height := by
  rfl

theorem activeFundingPayments_matches_source (consensus : Consensus) (height : Nat) :
    activeFundingPayments (rewardsAt consensus height) consensus height =
      sourceActiveFundingPayments consensus height := by
  rfl

theorem activeCoinbaseOutputObligations_matches_source (consensus : Consensus) (height : Nat) :
    activeCoinbaseOutputObligations (rewardsAt consensus height) consensus height =
      sourceActiveCoinbaseOutputObligations consensus height := by
  rfl

theorem source_deferred_contribution_matches (consensus : Consensus) (height : Nat) :
    deferredContribution (rewardsAt consensus height) consensus height =
      sourceDeferredContribution consensus height := by
  rfl

theorem source_deferred_disbursement_matches (consensus : Consensus) (height : Nat) :
    deferredDisbursement (rewardsAt consensus height) consensus height =
      sourceDeferredDisbursement consensus height := by
  rfl

theorem source_deferred_net_change_matches (consensus : Consensus) (height : Nat) :
    deferredNetChange (rewardsAt consensus height) consensus height =
      sourceDeferredNetChange consensus height := by
  rfl

theorem deferredContribution_zero_before_nu6 (consensus : Consensus) (height : Nat)
    (before : activeAt consensus.activations.nu6 height = false) :
    deferredContribution (rewardsAt consensus height) consensus height = 0 := by
  simp [deferredContribution, rewardsAt, before]

theorem deferredNetChange_zero_before_nu6 (consensus : Consensus) (height : Nat)
    (before : activeAt consensus.activations.nu6 height = false) :
    deferredNetChange (rewardsAt consensus height) consensus height = 0 := by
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
    (exact : rules.exactCoinbase = true)
    (nonnegative : ∀ obligation ∈ activeFundingObligations rules consensus height,
      0 ≤ obligation.value) :
    0 ≤ deferredContribution rules consensus height := by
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
    (height : Nat) (result : Int)
    (accepted : checkedDeferredNetChange rules consensus height = some result) :
    result = deferredNetChange rules consensus height ∧
      SourceSignedMoney consensus (deferredContribution rules consensus height) ∧
        SourceCheckedDeferredDebits consensus (deferredContribution rules consensus height)
          (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else []) result := by
  simp only [checkedDeferredNetChange] at accepted
  by_cases bounded : signedMoneyRange consensus (deferredContribution rules consensus height) = true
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

theorem checkedDeferredNetChange_source (consensus : Consensus) (height : Nat) (result : Int)
    (accepted : checkedDeferredNetChange (rewardsAt consensus height) consensus height = some result) :
    result = sourceDeferredNetChange consensus height ∧ SourceCheckedDeferredNetChange consensus height := by
  obtain ⟨value, contribution, trace⟩ :=
    checkedDeferredNetChange_exact (rewardsAt consensus height) consensus height result accepted
  have sourceValue : result = sourceDeferredNetChange consensus height := by
    simpa only [source_deferred_net_change_matches] using value
  refine ⟨sourceValue, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [← source_deferred_contribution_matches] using contribution
  · rw [← source_deferred_contribution_matches consensus height]
    cases activation : consensus.activations.nu6 <;>
      simpa [sourceValue, rewardsAt, activeAt, sourceActiveAt, scheduledLockboxDisbursements,
        sourceScheduledLockboxDisbursements, activation] using trace

theorem coinbaseClaim_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) :
    coinbaseClaim (rewardsAt consensus height) consensus height coinbaseValue fees = true ↔
      SourceCoinbaseClaim consensus height coinbaseValue fees := by
  simp only [coinbaseClaim, SourceCoinbaseClaim]
  rw [source_deferred_net_change_matches, source_block_subsidy_matches]
  cases activation : consensus.activations.nu6 with
  | none =>
      simp [rewardsAt, activeAt, sourceActiveAt, activation]
  | some start =>
      by_cases active : start ≤ height <;>
        simp [rewardsAt, activeAt, sourceActiveAt, activation, active]

theorem checkedCoinbaseClaimAndDelta_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) {delta : Int}
    (accepted : checkedCoinbaseClaimAndDelta (rewardsAt consensus height) consensus height
      coinbaseValue fees = some (true, delta)) :
    delta = sourceDeferredNetChange consensus height ∧
      SourceCheckedCoinbaseClaim consensus height coinbaseValue fees := by
  simp only [checkedCoinbaseClaimAndDelta, bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at accepted
  obtain ⟨computed, deferred, _, signed, _, unsigned, claim, rfl⟩ := accepted
  obtain ⟨deltaValue, deferredTrace⟩ := checkedDeferredNetChange_source consensus height computed deferred
  obtain ⟨coinbaseBound, deltaBound, claimedBound, claimedValue⟩ := checkedSignedAdd_source signed
  obtain ⟨subsidyBound, feesBound, availableBound, availableValue⟩ := checkedAdd_source unsigned
  rw [← source_block_subsidy_matches] at subsidyBound availableValue
  refine ⟨deltaValue, ⟨deferredTrace, coinbaseBound, ?_, ?_, subsidyBound, feesBound, ?_,
    (coinbaseClaim_source consensus height coinbaseValue fees).mp claim⟩⟩
  · simpa only [deltaValue] using deltaBound
  · simpa only [claimedValue, deltaValue] using claimedBound
  · simpa only [availableValue] using availableBound

theorem checkedCoinbaseClaim_source (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int)
    (accepted : checkedCoinbaseClaim (rewardsAt consensus height) consensus height coinbaseValue fees =
      some true) :
    SourceCheckedCoinbaseClaim consensus height coinbaseValue fees := by
  simp only [checkedCoinbaseClaim, Option.map_eq_some_iff] at accepted
  obtain ⟨⟨claim, delta⟩, checked, rfl⟩ := accepted
  exact (checkedCoinbaseClaimAndDelta_source consensus height coinbaseValue fees checked).2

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
from the same source inventory. -/
theorem fundingSatisfied_source (consensus : Consensus) (height : Nat) (coinbase : Transaction)
    (recovered : List RecoveredOutput)
    (accepted : fundingSatisfied (rewardsAt consensus height) consensus height coinbase recovered = true) :
    SourceFundingSatisfied consensus height coinbase recovered := by
  let required := sourceActiveCoinbaseOutputObligations consensus height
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
