module

public import Zcash.Runtime.Historical.WorkerCompletionHistorySource
import all Zcash.Runtime.Historical.WorkerCompletionHistorySource
import all Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Upgrades.Historical Zcash.Accounting.Historical Zcash.Types Zcash.Commitments.Historical

/-- The non-modern commitment rules that are reached after constructing and
comparing the original note trees. Missing retained history is not a mismatch. -/
inductive OriginalCommitmentMismatch (p : Prepared) (root : Hash32) : Prop where
  | sapling : (p.era = .sapling ∨ p.era = .blossom) → p.block.commitment ≠ root →
      OriginalCommitmentMismatch p root
  | sentinel : p.era = .heartwood → p.before.profile.consensus.activations.heartwood = some (p.before.height+1) →
      p.block.commitment ≠ Hash32.zero → OriginalCommitmentMismatch p root
  | heartwood {history} : p.era = .heartwood →
      p.before.profile.consensus.activations.heartwood ≠ some (p.before.height+1) →
      p.before.history = some history → p.block.commitment ≠ history.root → OriginalCommitmentMismatch p root
  | canopy {history} : p.era = .canopy → p.before.history = some history →
      p.block.commitment ≠ history.root → OriginalCommitmentMismatch p root

theorem OriginalCommitmentMismatch.check {p root combined} (bad : OriginalCommitmentMismatch p root) :
    expectedCommitment p root combined = false ∧
      (match p.effective.headerRoot, p.before.history with
        | .parentHistory, none | .historyAndAuthorization, none => CheckedHistory.Error.history .branch
        | _, _ => .rejected .commitment) = .rejected .commitment := by
  cases bad with
  | sapling era bad =>
    rcases era with era | era <;>
      simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, bad]
  | sentinel era first bad => simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first, bad]
  | heartwood era first present bad =>
    simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first, present, bad]
  | canopy era present bad => simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, present, bad]

/-- Under the historical (not combined-authorization) commitment rule, a
failed check with a present retained parent recovers the corresponding
original root or sentinel inequality. No unrelated state check is needed. -/
theorem OriginalCommitmentMismatch.of_check {p root combined}
    (historical : p.effective.headerRoot ≠ .historyAndAuthorization)
    (available : p.effective.headerRoot = .parentHistory → p.before.history.isSome = true)
    (failed : expectedCommitment p root combined = false) : OriginalCommitmentMismatch p root := by
  cases era : p.era with
  | sprout | overwinter =>
    simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era] at failed
  | sapling =>
    exact .sapling (.inl era) (by simpa [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era] using failed)
  | blossom =>
    exact .sapling (.inr era) (by simpa [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era] using failed)
  | heartwood =>
    by_cases first : p.before.profile.consensus.activations.heartwood = some (p.before.height+1)
    · exact .sentinel era first
        (by simpa [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first] using failed)
    · have kept : p.before.history.isSome = true := available (by simp [Prepared.effective, policy, era, first])
      obtain ⟨prior,present⟩ := Option.isSome_iff_exists.mp kept
      exact .heartwood era first present
        (by simpa [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, first, present] using failed)
  | canopy =>
    have kept : p.before.history.isSome = true := available (by simp [Prepared.effective, policy, era])
    obtain ⟨prior,present⟩ := Option.isSome_iff_exists.mp kept
    exact .canopy era present
      (by simpa [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, present] using failed)
  | nu5 | nu6 | nu6_1 | nu6_2 | nu6_3 | nu7 | unsupportedNu7 =>
    simp [Prepared.effective, policy, era] at historical

/-- Every checked balance coordinate before final installation. The joint
sum applies only to the independently selected Zebra accounting scope. -/
def SourceFinalBalances (p : Prepared) : Prop :=
  let before := p.before
  let consensus := before.profile.consensus
  SourceTurnstile p ∧ SourceMoney consensus (before.orchard.valueBalance+p.orchardDelta) ∧
    SourceMoney consensus (before.ironwood.valueBalance+p.ironwoodDelta) ∧
    SourceMoney consensus (before.deferredValueBalance+p.deferredNetChange) ∧
    SourceMoney consensus p.nextNsmValueBalance ∧ SourceInstalledPoolAmounts p

/-- The reached prefix of the actual installer; no funding or balance
verdict (or all-rules certificate) appears in this witness. -/
structure BeforeFunding (p : Prepared) (completed : Completion) (coinbase : Transaction) : Prop where
  sigops : completed.sigops ≤ maxBlockSigops
  sprout : SourceSproutCompletion p completed
  sapling : SourceSaplingEmptyAppend p completed
  orchard : (p.orchardCommitments = 0 → completed.orchard = p.before.orchard.current) ∧
    completed.orchard.leafCount = p.before.orchard.current.leafCount + p.orchardCommitments
  ironwood : (p.ironwoodCommitments = 0 → completed.ironwood = p.before.ironwood.current) ∧
    completed.ironwood.leafCount = p.before.ironwood.current.leafCount + p.ironwoodCommitments
  commitment : SourceHeaderCommitment p completed.sapling.root completed.blockCommitment
  history : completedHistory p completed = .ok completed.history
  head : p.block.transactions.head? = some coinbase
  saplingRecovery : ∀ r ∈ completed.recovered,
    SourceMoney p.before.profile.consensus r.value ∧ r.plaintextVersion = p.effective.sapling.plaintextVersion
  orchardRecovery : ∀ r ∈ completed.orchardRecovered,
    SourceMoney p.before.profile.consensus r.value ∧ r.plaintextVersion = 2
  ironwoodRecovery : ∀ r ∈ completed.ironwoodRecovered,
    SourceMoney p.before.profile.consensus r.value ∧ r.plaintextVersion = 3

/-- The selected funding obligations use the exact coinbase and recovered
outputs. A balance defect is reached only if those obligations were met. -/
inductive EconomicRefusal (p : Prepared) (completed : Completion) : RejectReason → Prop where
  | funding {coinbase} : BeforeFunding p completed coinbase →
      ¬ SourceFundingSatisfied p.before.profile.consensus (p.before.height+1) p.totalSubsidy coinbase completed.recovered →
      EconomicRefusal p completed .funding
  | amount {coinbase} : BeforeFunding p completed coinbase →
      SourceFundingSatisfied p.before.profile.consensus (p.before.height+1) p.totalSubsidy coinbase completed.recovered →
      ¬ SourceFinalBalances p → EconomicRefusal p completed .amount

private theorem turnstileRefusal {p : Prepared} (bad : ¬ SourceTurnstile p) :
    turnstileChecks p (p.before.sprout.valueBalance+p.sproutDelta)
      (p.before.sapling.valueBalance+p.saplingDelta) = .error .amount := by
  have enabled : p.before.profile.consensus.exceptions.zip209Enabled = true := by
    cases h : p.before.profile.consensus.exceptions.zip209Enabled
    · exact (bad (fun conflicting => by rw [h] at conflicting; cases conflicting)).elim
    · rfl
  by_cases sapling : 0 ≤ p.before.sapling.valueBalance+p.saplingDelta
  · have no : ¬ (match p.before.profile.consensus.exceptions.sproutBalanceCheckpoint with
        | none => 0 ≤ p.before.sprout.valueBalance+p.sproutDelta
        | some checkpoint => if checkpoint.height = p.before.height+1 then
            checkpoint.blockHash = p.block.hash ∧ checkpoint.value = p.before.sprout.valueBalance+p.sproutDelta
          else if checkpoint.height < p.before.height+1 then 0 ≤ p.before.sprout.valueBalance+p.sproutDelta else True) :=
      fun h => bad (fun _ => ⟨sapling,h⟩)
    cases chosen : p.before.profile.consensus.exceptions.sproutBalanceCheckpoint with
    | none =>
      rw [chosen] at no
      simp [turnstileChecks, enabled, sapling, chosen, require, bind, Except.bind, no]
    | some cp =>
      by_cases atHeight : cp.height = p.before.height+1
      · have badGuard : ((cp.blockHash = p.block.hash) && (cp.value = p.before.sprout.valueBalance+p.sproutDelta)) = false := by
          apply Bool.eq_false_iff.mpr
          intro good
          apply no
          simpa [chosen, atHeight] using good
        simp [turnstileChecks, enabled, sapling, chosen, atHeight, require, bind, Except.bind, badGuard]
      · by_cases passed : cp.height < p.before.height+1
        · have failed : ¬ (0 ≤ p.before.sprout.valueBalance+p.sproutDelta) :=
            fun good => no (by simpa [chosen, atHeight, passed] using good)
          simp [turnstileChecks, enabled, sapling, chosen, atHeight, passed, require, bind, Except.bind, failed]
        · exact (no (by simp [chosen, atHeight, passed])).elim
  · simp [turnstileChecks, enabled, sapling, require, bind, Except.bind]

private theorem poolGuard {p : Prepared}
    (orchard : SourceMoney p.before.profile.consensus (p.before.orchard.valueBalance+p.orchardDelta))
    (ironwood : SourceMoney p.before.profile.consensus (p.before.ironwood.valueBalance+p.ironwoodDelta))
    (deferred : SourceMoney p.before.profile.consensus (p.before.deferredValueBalance+p.deferredNetChange)) :
    let b := p.before
    let c := b.profile.consensus
    (!checkedChainPoolsAt b.profile (b.height+1) ||
      (moneyRange c (b.transparentValueBalance+p.transparentDelta) &&
       moneyRange c (b.sprout.valueBalance+p.sproutDelta) && moneyRange c (b.sapling.valueBalance+p.saplingDelta) &&
       b.transparentValueBalance+p.transparentDelta + (b.sprout.valueBalance+p.sproutDelta) +
       (b.sapling.valueBalance+p.saplingDelta) + (b.orchard.valueBalance+p.orchardDelta) +
       (b.ironwood.valueBalance+p.ironwoodDelta) + (b.deferredValueBalance+p.deferredNetChange) ≤ c.subsidy.maxMoney)) = true ↔
    SourceInstalledPoolAmounts p := by
  dsimp only
  cases selected : checkedChainPoolsAt p.before.profile (p.before.height+1) with
  | false =>
    constructor
    · intro _ positive
      have inconsistent := (checkedChainPoolsAt_source _ _).mpr positive
      rw [selected] at inconsistent
      cases inconsistent
    · intro _
      rfl
  | true =>
    have active := (checkedChainPoolsAt_source _ _).mp selected
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨tr,sp⟩,sa⟩,cap⟩ _
      exact ⟨by simpa [moneyRange, SourceMoney] using tr, by simpa [moneyRange, SourceMoney] using sp,
        by simpa [moneyRange, SourceMoney] using sa, orchard, ironwood, deferred, cap⟩
    · intro good
      obtain ⟨tr, sp, sa, _, _, _, cap⟩ := good active
      exact ⟨⟨⟨by simpa [moneyRange, SourceMoney] using tr, by simpa [moneyRange, SourceMoney] using sp⟩,
        by simpa [moneyRange, SourceMoney] using sa⟩,cap⟩

private theorem moneyTrue {p : Prepared} {value : Int} (good : SourceMoney p.before.profile.consensus value) :
    moneyRange p.before.profile.consensus value = true := by
  simpa [moneyRange, SourceMoney] using good

private theorem moneyFalse {p : Prepared} {value : Int} (bad : ¬ SourceMoney p.before.profile.consensus value) :
    moneyRange p.before.profile.consensus value = false :=
  Bool.eq_false_iff.mpr (fun ok => bad (by simpa [moneyRange, SourceMoney] using ok))

private theorem beforeFundingGuards {p completed coinbase} (prior : BeforeFunding p completed coinbase) :
    (if p.saplingCommitments = 0 then completed.sapling.root = p.before.sapling.current.root &&
      completed.sapling.frontier = p.before.sapling.current.frontier else true) = true ∧
    (if p.orchardCommitments = 0 then decide (completed.orchard = p.before.orchard.current) else true) = true ∧
    (if p.ironwoodCommitments = 0 then decide (completed.ironwood = p.before.ironwood.current) else true) = true := by
  have sapling : (if p.saplingCommitments = 0 then completed.sapling.root = p.before.sapling.current.root &&
      completed.sapling.frontier = p.before.sapling.current.frontier else true) = true := by
    split <;> rename_i zero
    · simp [(prior.sapling zero).1, (prior.sapling zero).2]
    · rfl
  have orchard : (if p.orchardCommitments = 0 then decide (completed.orchard = p.before.orchard.current)
      else true) = true := by split <;> simp_all only [prior.orchard.1, decide_true]
  have ironwood : (if p.ironwoodCommitments = 0 then decide (completed.ironwood = p.before.ironwood.current)
      else true) = true := by split <;> simp_all only [prior.ironwood.1, decide_true]
  exact ⟨sapling, orchard, ironwood⟩

local macro "enter_funding " prior:term : tactic => `(tactic|
  (obtain ⟨sapling,orchard,ironwood⟩ := beforeFundingGuards $prior
   simp only [acceptPrepared, require, ($prior).sigops, decide_true, ↓reduceIte, bind, Except.bind,
     sprout_checked ($prior).sprout, sapling, orchard, ironwood, ($prior).orchard.2, ($prior).ironwood.2,
     ($prior).commitment.checked, ($prior).history, completionCoinbase, ($prior).head,
     recovered_checked ($prior).saplingRecovery, recovered_checked ($prior).orchardRecovery,
     recovered_checked ($prior).ironwoodRecovery]))

set_option maxHeartbeats 1500000 in
/-- Reuse the production installer, preserving its selection and exact
funding-before-balance order. Unreached balance checks are not assumed good. -/
theorem EconomicRefusal.check {p completed error} (source : EconomicRefusal p completed error) :
    acceptPrepared p completed = .error error := by
  cases source with
  | funding prior bad =>
    have stopped : fundingSatisfied p.effective.rewards p.before.profile.consensus (p.before.height+1) p.totalSubsidy
        _ completed.recovered = false := Bool.eq_false_iff.mpr fun ok => bad (fundingSatisfied_source _ _ _ _ _ ok)
    enter_funding prior
    simp [stopped]
  | amount prior funded bad =>
    have funded' : fundingSatisfied p.effective.rewards p.before.profile.consensus (p.before.height+1) p.totalSubsidy
        _ completed.recovered = true := funding_checked funded
    enter_funding prior
    simp only [funded', ↓reduceIte]
    by_cases turn : SourceTurnstile p
    · rw [turnstile_checked turn]
      by_cases o : SourceMoney p.before.profile.consensus (p.before.orchard.valueBalance+p.orchardDelta)
      · by_cases i : SourceMoney p.before.profile.consensus (p.before.ironwood.valueBalance+p.ironwoodDelta)
        · by_cases d : SourceMoney p.before.profile.consensus (p.before.deferredValueBalance+p.deferredNetChange)
          · by_cases n : SourceMoney p.before.profile.consensus p.nextNsmValueBalance
            · have pools : ¬ SourceInstalledPoolAmounts p := fun good => bad ⟨turn,o,i,d,n,good⟩
              have stops := Bool.eq_false_iff.mpr fun ok => pools ((poolGuard o i d).mp ok)
              simp [moneyTrue (p := p) o, moneyTrue (p := p) i, moneyTrue (p := p) d, moneyTrue (p := p) n, stops]
            · simp [moneyTrue (p := p) o, moneyTrue (p := p) i, moneyTrue (p := p) d, moneyFalse (p := p) n]
          · simp [moneyTrue (p := p) o, moneyTrue (p := p) i, moneyFalse (p := p) d]
        · simp [moneyTrue (p := p) o, moneyFalse (p := p) i]
      · simp [moneyFalse (p := p) o]
    · rw [turnstileRefusal turn]

private theorem BeforeFunding.accepts {p completed coinbase} (prior : BeforeFunding p completed coinbase)
    (funded : SourceFundingSatisfied p.before.profile.consensus (p.before.height+1) p.totalSubsidy coinbase completed.recovered)
    (balances : SourceFinalBalances p) : ∃ after, acceptPrepared p completed = .ok after := by
  obtain ⟨turn,orchard,ironwood,deferred,nsm,pools⟩ := balances
  have funded' : fundingSatisfied p.effective.rewards p.before.profile.consensus (p.before.height+1) p.totalSubsidy
      _ completed.recovered = true := funding_checked funded
  enter_funding prior
  simp [funded', turnstile_checked turn, moneyTrue (p := p) orchard, moneyTrue (p := p) ironwood,
    moneyTrue (p := p) deferred, moneyTrue (p := p) nsm, (poolGuard orchard ironwood deferred).mpr pools,
    pure, Except.pure]

/-- At the independently reached installer prefix, an actual funding or
amount diagnostic determines the corresponding source rule and its order. -/
theorem EconomicRefusal.of_error {p completed coinbase error} (prior : BeforeFunding p completed coinbase)
    (actual : acceptPrepared p completed = .error error) : EconomicRefusal p completed error := by
  by_cases funded : SourceFundingSatisfied p.before.profile.consensus (p.before.height+1) p.totalSubsidy
      coinbase completed.recovered
  · by_cases balances : SourceFinalBalances p
    · obtain ⟨_, accepted⟩ := prior.accepts funded balances
      rw [accepted] at actual
      cases actual
    · have failed := EconomicRefusal.amount prior funded balances
      cases Except.error.inj (failed.check.symm.trans actual)
      exact failed
  · have failed := EconomicRefusal.funding prior funded
    cases Except.error.inj (failed.check.symm.trans actual)
    exact failed

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
