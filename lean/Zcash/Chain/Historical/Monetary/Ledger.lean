module

public import Zcash.Chain.Historical.LedgerProofs
public import Zcash.Chain.Historical.BranchSpec

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch PoolLedger
open Zcash.Types Zcash.Network.Historical Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical (balance)

/-- The selected original block and its actual completion, with no premise on
which provider (if any) checked an authorization job. -/
structure Installation (e : Edge) : Prop where
  binding : PreparationBinding e.before e.result.commitments.projection.block e.result.prepared
  admission : SourceBlockAdmission e.before e.result.commitments.projection.block e.source.receivedAt
    e.result.prepared.era e.result.prepared.feeTotal e.result.prepared.deferredNetChange
    e.result.prepared.totalSubsidy e.result.prepared.nextNsmValueBalance
  transactions : ∀ tx ∈ e.result.commitments.projection.block.transactions,
    SourceTransaction e.before.profile.consensus e.result.prepared.era (e.before.height + 1)
      e.result.commitments.projection.block.time tx
  fold : SourcePreparedFold e.before e.result.commitments.projection.block e.result.prepared
  fresh : SourceNoOutputOverwrite e.before e.result.commitments.projection.block e.result.prepared
  completed : SourceCompletionRules e.result.prepared e.result.completion e.after
  invariant : StateInvariant e.after

/-- The selected source preparation and receipt-independent completion are
sufficient, regardless of which exact receipt schedule led to them. -/
theorem Installation.ofCompletion {sha hash e}
    (source : MixedBlockValidation.PreparedSource sha hash e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt e.result.checked.scope)
    (prepared : prepareBlock e.before e.result.commitments.projection.block e.source.receivedAt =
      .ok e.result.prepared)
    (completed : SourceCompletionRules e.result.prepared e.result.completion e.after)
    (installed : acceptPrepared e.result.prepared e.result.completion = .ok e.after)
    (before : StateInvariant e.before) : Installation e := by
  have transactions := prepareBlock_success_transactions _ _ _ _ prepared
  have folded := (prepareBlock_success_foldInvariant _ _ _ _ before prepared).1
  have fresh := sourcePreparedFold_no_output_overwrite _ _ _ folded
    (prepareBlock_success_vacant _ _ _ _ prepared) source.admission.shape.2.2.2
  exact ⟨source.binding, source.admission,
    fun tx mem => transactions tx (source.binding.2.1.symm ▸ mem), folded, fresh, completed,
    acceptPrepared_preserves_stateInvariant _ _ _ _ _ _ before prepared installed⟩

/-- Read the original coinbase claim from its signed public fields. The first
transaction is the coinbase in every admitted block. -/
def claimedValue (block : Block) : Int :=
  match block.transactions with
  | [] => 0
  | coinbase :: _ => (coinbase.outputs.map Output.value).sum - coinbase.saplingBalance -
      balance coinbase.orchard - balance coinbase.ironwood

/-- Permitted underclaim in the original block. Syntactically excluded
transparent outputs are *claimed* and do not enter this amount as a loss. -/
def claimLoss (e : Edge) : Int :=
  let consensus := e.before.profile.consensus
  let height := e.before.height + 1
  let subsidy := sourceTotalBlockSubsidy consensus height e.before.nsmValueBalance
  subsidy + sourceMinerFees consensus height e.result.prepared.feeTotal -
    claimedValue e.result.commitments.projection.block - sourceDeferredNetChange consensus height subsidy

/-- Difference of scheduled prefix totals at two accepted heights, on one
fixed deployment. In particular this counts no transaction fees. -/
def scheduledIssuance (cut tip : State) : Int :=
  scheduledTotal (sourceBlockSubsidy cut.profile.consensus) tip.height -
    scheduledTotal (sourceBlockSubsidy cut.profile.consensus) cut.height

/-- The one stored NSM credit, if activation is crossed. The logical
predecessor reserve is not an extra credit. -/
def seedCredit (cut tip : State) : Int :=
  storedNsmSeedCredit cut.profile.consensus tip.height -
    storedNsmSeedCredit cut.profile.consensus cut.height

theorem Installation.balances {e : Edge} (h : Installation e) :
    SourceInstalledBalances e.before e.result.prepared e.after :=
  installedBalances_of_completion h.binding h.admission h.transactions h.fold h.completed

theorem Installation.profile_height {e : Edge} (h : Installation e) :
    e.after.profile = e.before.profile ∧ e.after.height = e.before.height + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := h.completed
  simp only [SourceCompletionEffects, h.binding.1] at effects
  exact ⟨effects.1, effects.2.1⟩

/-- Preserve the checks for every ordinary fee stage and the signed coinbase
stages, as well as the actual installed per-coordinate money bounds. -/
theorem Installation.checkedAccounting {e : Edge} (h : Installation e) :
    PoolEffects.SourcePreparedComposition e.before e.result.commitments.projection.block e.result.prepared ∧
      SourceCoinbaseAccounting e.before e.result.commitments.projection.block e.result.prepared ∧
      SourceInstalledBalances e.before e.result.prepared e.after := by
  obtain ⟨coinbase, ordinary, txs, shape, bip34, bundles, founders, claimed, checked, claim⟩ :=
    h.admission.coinbase
  have stages := coinbase_checked_iff.mp checked
  refine ⟨?_, ⟨coinbase, ordinary, claimed, _, txs, shape, bip34, bundles, founders,
    PoolEffects.sourceContributions_sound, stages, stages.contribution_total bundles.1, claim⟩, h.balances⟩
  exact PoolEffects.prepared_composition h.fold

/-- Refinement of the source checked fee/subsidy claim, keeping the actual
source loss rather than selecting a deficit from a final balance. -/
theorem Installation.issued {e : Edge} (h : Installation e) :
    0 ≤ claimLoss e ∧
    (sourceActiveAt e.before.profile.consensus.activations.nu6 (e.before.height + 1) = true → claimLoss e = 0) ∧
    trackedLedgerValue e.after - trackedLedgerValue e.before =
      sourceBlockSubsidy e.before.profile.consensus (e.before.height + 1) +
      sourceAdditionalBlockSubsidy e.before.profile.consensus (e.before.height + 1) e.before.nsmValueBalance -
      sourceNsmFeeContribution e.before.profile.consensus (e.before.height + 1) e.result.prepared.feeTotal -
      claimLoss e := by
  obtain ⟨coinbase, ordinary, claimed, loss, txs, checked, _, lossValue, nonnegative, delta, _, exactClaim⟩ :=
    ledgerDelta_of_balances h.admission h.fold h.balances
  have claim : claimed = claimedValue e.result.commitments.projection.block := by
    rw [claimedValue, txs]
    exact (coinbase_checked_iff.mp checked).value
  have same : loss = claimLoss e := by simpa only [claimLoss, claim] using lossValue
  rw [← same]
  exact ⟨nonnegative, exactClaim, delta⟩

/-- Checked reserve recurrence at the actual installed edge, including the
source's activation case where the logical parent (not the stored parent)
is used as the input to reissuance. -/
theorem Installation.reserve {e : Edge} (h : Installation e) :
    e.after.nsmValueBalance - e.before.nsmValueBalance =
      sourceNsmFeeContribution e.before.profile.consensus (e.before.height + 1) e.result.prepared.feeTotal -
      sourceAdditionalBlockSubsidy e.before.profile.consensus (e.before.height + 1) e.before.nsmValueBalance +
      seedCredit e.before e.after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, claim⟩ := h.admission.coinbase
  have next := h.balances.reserve.trans h.admission.nextNsm_eq
  have heightEq := h.profile_height.2
  let c := e.before.profile.consensus
  let n := e.before.height + 1
  let r := e.before.nsmValueBalance
  let f := e.result.prepared.feeTotal
  have parent : SourceNsmParentReserve c n r := claim.parentReserveValid
  change e.after.nsmValueBalance = sourceNextNsmValueBalance c n r f at next
  simp only [seedCredit, heightEq]
  change e.after.nsmValueBalance - r = sourceNsmFeeContribution c n f -
    sourceAdditionalBlockSubsidy c n r + (storedNsmSeedCredit c n - storedNsmSeedCredit c e.before.height)
  cases parameters : c.nu7 with
  | none =>
    have zero : r = 0 := by simpa [SourceNsmParentReserve, parameters] using parent
    simp [next, zero, sourceNextNsmValueBalance, sourceNsmFeeContribution, sourceAdditionalBlockSubsidy,
      storedNsmSeedCredit, sourceNsmActive, parameters]
  | some p =>
    cases activation : c.activations.nu7 with
    | none => simp [SourceNsmParentReserve, parameters, activation] at parent
    | some a =>
      by_cases active : a ≤ n
      · rw [next, source_next_nsm_value_balance_active c n r f p a parameters activation active]
        by_cases starts : n = a
        · have zero : r = 0 := by
            simpa [SourceNsmParentReserve, parameters, activation, starts] using parent
          have pos : 0 < a := by omega
          have earlier : ¬ a ≤ e.before.height := by omega
          rw [source_nsm_logical_parent_activation c n r p a parameters activation starts, zero]
          simp [storedNsmSeedCredit, parameters, activation, pos, earlier, active]
          omega
        · have earlier : a ≤ e.before.height := by omega
          simp [sourceNsmLogicalParentReserve, parameters, activation, starts, storedNsmSeedCredit, active, earlier]
          omega
      · have early : n < a := Nat.lt_of_not_ge active
        have zero : r = 0 := by
          simpa [SourceNsmParentReserve, parameters, activation, Nat.le_of_lt early] using parent
        have earlier : ¬ a ≤ e.before.height := by omega
        rw [next, source_next_nsm_value_balance_before_activation c n r f p a parameters activation early]
        simp [zero, sourceNsmFeeContribution, sourceAdditionalBlockSubsidy, sourceNsmReissuanceActive,
          sourceNsmActive, sourceActiveAt, parameters, activation, active, storedNsmSeedCredit, earlier,
          Zcash.Accounting.Historical.nsmAdditionalSubsidy]

theorem scheduledTotal_succ (amountAt : Nat → Int) (height : Nat) :
    scheduledTotal amountAt (height + 1) = scheduledTotal amountAt height + amountAt (height + 1) := by
  simp [scheduledTotal, List.range_succ, List.map_append, List.sum_append]

theorem Installation.ledger {e : Edge} (h : Installation e) :
    (trackedLedgerValue e.after + e.after.nsmValueBalance) + claimLoss e =
      (trackedLedgerValue e.before + e.before.nsmValueBalance) + scheduledIssuance e.before e.after +
        seedCredit e.before e.after := by
  have issued := h.issued.2.2
  have reserve := h.reserve
  rw [scheduledIssuance, h.profile_height.2, scheduledTotal_succ]
  omega

end Zcash.Chain.Historical.Monetary
