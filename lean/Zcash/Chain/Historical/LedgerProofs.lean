import Zcash.Chain.Historical.AcceptanceProofs
import Zcash.Chain.Historical.Domain

namespace Zcash.Chain.Historical

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Validation.Historical
open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (balance)

private theorem checkedAdd_value {c : Consensus} {a b value : Int}
    (checked : sourceCheckedAdd c a b = some value) : value = a + b := by
  unfold sourceCheckedAdd at checked
  dsimp only at checked
  split at checked <;> simp_all

private theorem checkedSub_value {c : Consensus} {a b value : Int}
    (checked : sourceCheckedSignedSub c a b = some value) : value = a - b := by
  unfold sourceCheckedSignedSub at checked
  dsimp only at checked
  split at checked <;> simp_all

private theorem checkedSum_value {c : Consensus} {values : List Int} {value : Int}
    (checked : sourceSumMoney c values = some value) : value = values.sum := by
  induction values generalizing value with
  | nil => simpa [sourceSumMoney, eq_comm] using checked
  | cons first rest ih =>
      simp only [sourceSumMoney, bind, Option.bind_eq_some_iff] at checked
      obtain ⟨partialSum, restChecked, added⟩ := checked
      simpa only [List.sum_cons, ih restChecked] using checkedAdd_value added

private theorem insertion_value {tx : Transaction} {height index : Nat} {coinbase : Bool}
    {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (inserted : SourceOutputInsertion tx height coinbase index table amount outputs after total) :
    total = amount + (outputs.map Output.value).sum := by
  induction inserted with
  | empty => simp
  | skip _ _ ih => simpa [Int.add_assoc] using ih
  | insert _ _ _ ih => simpa [Int.add_assoc] using ih

private theorem sourceCoinbase_value {c : Consensus} {tx : Transaction} {value : Int}
    (checked : sourceCoinbaseOutputValue c tx = some value) :
    value = (tx.outputs.map Output.value).sum - tx.saplingBalance - balance tx.orchard -
      balance tx.ironwood := by
  simp only [sourceCoinbaseOutputValue, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨transparent, t, sapling, s, orchard, o, i⟩ := checked
  rw [checkedSub_value i, checkedSub_value o, checkedSub_value s, checkedSum_value t]

private theorem sourceStagedOut_value {c : Consensus} {before after : Int}
    (orchard ironwood : Option Zcash.Pools.Orchard.Historical.Bundle)
    (checked :
      (match orchard with
      | none =>
          (some before).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some raw => sourceCheckedAdd c withOrchard (max (-raw.valueBalance) 0)
      | some raw =>
          (sourceCheckedAdd c before (max (-raw.valueBalance) 0)).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some inner => sourceCheckedAdd c withOrchard (max (-inner.valueBalance) 0)) = some after) :
    after = before + max (-balance orchard) 0 + max (-balance ironwood) 0 := by
  cases orchard with
  | none =>
      cases ironwood with
      | none =>
          simp [bind] at checked
          simpa [balance] using checked.symm
      | some raw =>
          have added : sourceCheckedAdd c before (max (-raw.valueBalance) 0) = some after := by
            simpa [bind] using checked
          simpa [balance] using checkedAdd_value added
  | some orchard =>
      cases ironwood with
      | none =>
          cases orchardResult : sourceCheckedAdd c before (max (-orchard.valueBalance) 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              simp [bind, orchardResult] at checked
              rw [← checked, checkedAdd_value orchardResult]
              simp [balance]
      | some ironwood =>
          cases orchardResult : sourceCheckedAdd c before (max (-orchard.valueBalance) 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              cases ironwoodResult : sourceCheckedAdd c withOrchard (max (-ironwood.valueBalance) 0) with
              | none => simp [bind, orchardResult, ironwoodResult] at checked
              | some result =>
                  simp [bind, orchardResult, ironwoodResult] at checked
                  rw [← checked, checkedAdd_value ironwoodResult, checkedAdd_value orchardResult]
                  simp [balance]

private theorem sourceStagedIn_value {c : Consensus} {before after : Int}
    (orchard ironwood : Option Zcash.Pools.Orchard.Historical.Bundle)
    (checked :
      (match orchard with
      | none =>
          (some before).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some raw => sourceCheckedAdd c withOrchard (max raw.valueBalance 0)
      | some raw =>
          (sourceCheckedAdd c before (max raw.valueBalance 0)).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some inner => sourceCheckedAdd c withOrchard (max inner.valueBalance 0)) = some after) :
    after = before + max (balance orchard) 0 + max (balance ironwood) 0 := by
  cases orchard with
  | none =>
      cases ironwood with
      | none =>
          simp [bind] at checked
          simpa [balance] using checked.symm
      | some raw =>
          have added : sourceCheckedAdd c before (max raw.valueBalance 0) = some after := by
            simpa [bind] using checked
          simpa [balance] using checkedAdd_value added
  | some orchard =>
      cases ironwood with
      | none =>
          cases orchardResult : sourceCheckedAdd c before (max orchard.valueBalance 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              simp [bind, orchardResult] at checked
              rw [← checked, checkedAdd_value orchardResult]
              simp [balance]
      | some ironwood =>
          cases orchardResult : sourceCheckedAdd c before (max orchard.valueBalance 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              cases ironwoodResult : sourceCheckedAdd c withOrchard (max ironwood.valueBalance 0) with
              | none => simp [bind, orchardResult, ironwoodResult] at checked
              | some result =>
                  simp [bind, orchardResult, ironwoodResult] at checked
                  rw [← checked, checkedAdd_value ironwoodResult, checkedAdd_value orchardResult]
                  simp [balance]


private theorem sourceValueOut_value {c : Consensus} {tx : Transaction} {value : Int}
    (checked : sourceValueOut c tx = some value) :
    value = (tx.outputs.map Output.value).sum +
      (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum +
      (if tx.saplingBalance < 0 then -tx.saplingBalance else 0) + max (-balance tx.orchard) 0 +
        max (-balance tx.ironwood) 0 := by
  simp only [sourceValueOut, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨transparent, t, sprout, j, withSprout, b, withSapling, s, final⟩ := checked
  have subtotal := checkedAdd_value s
  rw [checkedAdd_value b, checkedSum_value t, checkedSum_value j] at subtotal
  have staged := sourceStagedOut_value tx.orchard tx.ironwood final
  rw [staged, subtotal]

private theorem sourceShieldedIn_value {c : Consensus} {tx : Transaction} {value : Int}
    (checked : sourceShieldedIn c tx = some value) :
    value = (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum +
      (if tx.saplingBalance > 0 then tx.saplingBalance else 0) + max (balance tx.orchard) 0 +
        max (balance tx.ironwood) 0 := by
  simp only [sourceShieldedIn, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨sprout, j, withSapling, s, final⟩ := checked
  have subtotal := checkedAdd_value s
  rw [checkedSum_value j] at subtotal
  have staged := sourceStagedIn_value tx.orchard tx.ironwood final
  rw [staged, subtotal]

private def foldLedger (fold : Fold) : Int :=
  fold.transparentValueDelta + fold.sproutValueDelta + fold.saplingValueDelta + fold.orchardValueDelta +
    fold.ironwoodValueDelta

/-- The ordinary fold cancels the exact fees derived from its resolved inputs
and installed outputs; this includes spends of earlier outputs in the block. -/
private theorem ordinaryLedger_cancels {state : State} {height : Nat}
    {before after : Fold} {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after) :
    foldLedger after + after.fees = foldLedger before + before.fees := by
  induction ordered with
  | empty => rfl
  | @append first middle last tx txs step ordered ih =>
      obtain ⟨_, _, inputs, _, fee, added, _, _, conservation, insertion, _, fees, transparent⟩ := step.spendAndReplace
      obtain ⟨_, incoming, outgoing, shielded, paid, output, _, difference, _⟩ := conservation
      have inValue := checkedAdd_value paid
      rw [sourceShieldedIn_value shielded] at inValue
      have outValue := sourceValueOut_value output
      have addedValue := insertion_value insertion
      have sprout := step.sproutDelta
      have sapling := step.saplingDelta
      have orchard := step.orchardDelta
      have ironwood := step.ironwoodDelta
      rw [ih]
      unfold foldLedger
      simp only [Int.max_def] at inValue outValue
      split at inValue <;> split at inValue <;> split at inValue <;>
        split at outValue <;> split at outValue <;> split at outValue <;> omega

private theorem noJoinSplits_of_sourceCount {txs : List Transaction}
    (zero : (sourceNu7ShieldedCounts txs).joinSplits = 0) :
    ∀ tx ∈ txs, tx.joinSplits = [] := by
  induction txs with
  | nil => simp
  | cons head tail ih =>
      simp only [sourceNu7ShieldedCounts] at zero
      have headEmpty : head.joinSplits.length = 0 := by omega
      have tailEmpty : (sourceNu7ShieldedCounts tail).joinSplits = 0 := by omega
      intro tx member
      rcases List.mem_cons.mp member with rfl | member
      · exact List.length_eq_zero_iff.mp headEmpty
      · exact ih tailEmpty tx member

private theorem ordered_frozen_sprout {state : State} {height : Nat}
    {before after : Fold} {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after)
    (none : ∀ tx ∈ txs, tx.joinSplits = []) :
    after.sproutValueDelta = before.sproutValueDelta ∧ after.sproutNullifiers = before.sproutNullifiers := by
  induction ordered with
  | empty => exact ⟨rfl, rfl⟩
  | @append first middle last tx txs step ordered ih =>
      have head := none tx (by simp)
      have tail := ih (fun later member => none later (List.mem_cons_of_mem tx member))
      have fresh := step.sproutFresh
      simp only [head, List.flatMap_nil] at fresh
      have unchanged : middle.sproutNullifiers = first.sproutNullifiers := by
        generalize first.sproutNullifiers = prior at fresh ⊢
        generalize middle.sproutNullifiers = next at fresh ⊢
        cases fresh
        rfl
      exact ⟨tail.1.trans (by simpa [head] using step.sproutDelta), tail.2.trans unchanged⟩

/-- NU7's empty Sprout transaction coordinate preserves the inherited issued
value and the parent nullifier namespace, not just a zero-balance fixture. -/
theorem SourcePreparedStep.sprout_frozen_at_nu7 {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (nu7 : prepared.era = .nu7) :
    after.sprout.valueBalance = before.sprout.valueBalance ∧
      after.sprout.nullifiers = before.sprout.nullifiers := by
  have noJoinSplits := noJoinSplits_of_sourceCount (step.admission.shieldedBudget nu7).2.2.2.1
  obtain ⟨_, ordinary, _, _, _, _, _, txs, _, _, _, _, _, _, ordered, _, candidateNullifiers,
    _, _, _, _, _, sproutDelta, _⟩ := step.transactionEffects
  have frozen := ordered_frozen_sprout ordered (fun tx member => noJoinSplits tx (by simp [txs, member]))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, effects, _⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, nullifiers, value, _⟩ := effects
  have zero : prepared.sproutDelta = 0 := sproutDelta.trans frozen.1
  exact ⟨by simpa [step.binding.1, zero] using value,
    nullifiers.trans (candidateNullifiers.trans frozen.2)⟩

/-- No Orchard bundle can occur before activation, even at unflagged raw 5/6. -/
theorem noOrchard_before_nu5 {c : Consensus} {era : Era} {height time : Nat} {tx : Transaction}
    (inactive : era.hasOrchard = false) (supported : era ≠ .unsupportedNu7)
    (admitted : SourceTransaction c era height time tx) : tx.orchard = none := by
  have format := admitted.2.1
  have notModern : ¬SourceModernAuthorization tx := by
    rintro ⟨flag, versions⟩
    cases era <;> simp_all [Era.hasOrchard, SourceTransactionFormat]
  have auth := admitted.2.2.1
  simp only [SourceBranchAuthorization, ite_eq_right notModern] at auth
  exact auth.2.2.1

private theorem inactiveOrchard_ordinary {state : State} {height : Nat} {before after : Fold}
    {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after)
    (absent : ∀ tx ∈ txs, tx.orchard = none) : after.orchardValueDelta = before.orchardValueDelta := by
  induction ordered with
  | empty => rfl
  | @append first middle last tx txs step ordered ih =>
      rw [ih (fun later member => absent later (List.mem_cons_of_mem tx member)), step.orchardDelta]
      simp [absent tx (by simp), balance]

/-- An unflagged raw 6 is not the flagged V6 encoding that carries Ironwood. -/
theorem noIronwood_before_nu6_3 {c : Consensus} {era : Era} {height time : Nat} {tx : Transaction}
    (inactive : era.hasIronwood = false) (supported : era ≠ .unsupportedNu7)
    (admitted : SourceTransaction c era height time tx) : tx.ironwood = none := by
  have format := admitted.2.1
  have notV6 : ¬(tx.overwintered = true ∧ tx.version = 6) := by
    rintro ⟨flag, version⟩
    cases era <;> simp_all [Era.hasIronwood, SourceTransactionFormat]
  have auth := admitted.2.2.1
  by_cases modern : SourceModernAuthorization tx
  · simp only [SourceBranchAuthorization, ite_eq_left modern] at auth
    exact auth.1.resolve_left (fun version => notV6 ⟨modern.1, version⟩)
  · simp only [SourceBranchAuthorization, ite_eq_right modern] at auth
    exact auth.2.2.2

private theorem inactiveIronwood_ordinary {state : State} {height : Nat} {before after : Fold}
    {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after)
    (absent : ∀ tx ∈ txs, tx.ironwood = none) : after.ironwoodValueDelta = before.ironwoodValueDelta := by
  induction ordered with
  | empty => rfl
  | @append first middle last tx txs step ordered ih =>
      rw [ih (fun later member => absent later (List.mem_cons_of_mem tx member)), step.ironwoodDelta]
      simp [absent tx (by simp), balance]

private theorem sourceOrdinaries_orchard_nonincrease {state : State} {era : Era} {height time : Nat}
    {before after : Fold} {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after)
    (contexts : ∀ tx ∈ txs, SourceTransaction state.profile.consensus era height time tx)
    (nu6_3 : activeAt state.profile.consensus.activations.nu6_3 height = true) :
    after.orchardValueDelta ≤ before.orchardValueDelta := by
  induction ordered with
  | empty => omega
  | @append first middle last tx txs current later ih =>
      have laterContexts : ∀ laterTx ∈ txs,
          SourceTransaction state.profile.consensus era height time laterTx := fun laterTx member =>
        contexts laterTx (List.mem_cons_of_mem tx member)
      have laterNonincrease := ih laterContexts
      have nonnegative := (contexts tx (by simp)).1.2.2 nu6_3
      rw [current.orchardDelta] at laterNonincrease
      omega

/-- During NU6.3, Orchard can only lose value: coinbase Orchard is absent and
each ordinary transaction's source context forbids an Orchard inflow. -/
theorem SourcePreparedStep.orchard_nonincrease {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (nu6_3Era : prepared.era = .nu6_3) :
    after.orchard.valueBalance ≤ before.orchard.valueBalance := by
  have selected : eraAt before.profile.consensus (before.height + 1) = some .nu6_3 := by
    simpa only [← eraAt_matches_source, nu6_3Era] using step.admission.eraSelected
  have nu6_3Active : activeAt before.profile.consensus.activations.nu6_3 (before.height + 1) = true :=
    Zcash.Upgrades.Historical.eraAt_nu6_3_active before.profile.consensus (before.height + 1) selected
  have postNu6_3 : prepared.era.hasIronwood = true := by
    simpa [Era.hasIronwood] using congrArg Era.hasIronwood nu6_3Era
  obtain ⟨coinbase, ordinary, table, amount, orchardNullifiers, ironwoodNullifiers, folded, transactions,
    insertion, orchardAnchor, orchardFresh, ironwoodAnchor, ironwoodFresh, _, ordered,
    candidateUtxos, candidateSproutNullifiers, candidateSaplingNullifiers, candidateOrchardNullifiers,
    candidateIronwoodNullifiers, contexts, fees, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩ := step.transactionEffects
  obtain ⟨admittedCoinbase, admittedOrdinary, admittedTransactions, _, _, coinbaseBundles, _, _⟩ :=
    step.admission.coinbase
  have sameCoinbase := (List.cons.inj (admittedTransactions.symm.trans transactions)).1
  subst admittedCoinbase
  have coinbaseOrchardAbsent : coinbase.orchard = none :=
    coinbaseBundles.2.2.2.2.1 postNu6_3
  have ordinaryContexts : ∀ transaction ∈ ordinary,
      SourceTransaction before.profile.consensus prepared.era (before.height + 1) block.time transaction := by
    intro transaction member
    exact step.transactions transaction (by simp [transactions, member])
  have ordinaryNonincrease := sourceOrdinaries_orchard_nonincrease ordered ordinaryContexts nu6_3Active
  have deltaNonpositive : prepared.orchardDelta ≤ 0 := by
    rw [orchardDelta]
    simpa [sourceCoinbaseFold, coinbaseOrchardAbsent, balance] using ordinaryNonincrease
  obtain ⟨completion, _, completed⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, _, orchardEffects, _, _, _, _, _, _, _, _⟩ := completed
  have bound := step.binding.1
  simp only [SourceOrchardEffects, bound] at orchardEffects
  obtain ⟨_, _, installed⟩ := orchardEffects
  have orchardActive : prepared.era.hasOrchard = true := by
    simpa [Era.hasOrchard] using congrArg Era.hasOrchard nu6_3Era
  have installedBalance : after.orchard.valueBalance =
      before.orchard.valueBalance + prepared.orchardDelta :=
    (by simpa only [orchardActive, ite_true] using installed : _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2
  rw [installedBalance]
  omega

theorem SourcePreparedStep.ledgerDelta {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    SourceLedgerDelta before block prepared.feeTotal after := by
  have supported := step.admission.supportedEra
  obtain ⟨coinbase, ordinary, table, amount, orchardNullifiers, ironwoodNullifiers, fold, txs,
    insertion, _, _, _, _, _, ordered, _, _, _, _, _, _, fees, sp, sa, or, ir, tr, _, _, _, _⟩ :=
    step.transactionEffects
  obtain ⟨cb, rest, shape, _, _, _, _, claimed, checked, checkedClaim⟩ := step.admission.coinbase
  have sameCoinbase := (List.cons.inj (shape.symm.trans txs)).1
  subst cb
  obtain ⟨result, _, completed⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, orchard, _, _, _, _, _, ironwood, _, _, _⟩ := completed
  have bound := step.binding.1
  simp only [SourceCompletionEffects, bound] at effects
  obtain ⟨_, _, _, _, _, _, _, _, _, sproutAfter, _, _, _, _, saplingAfter, transparentAfter,
    deferredAfter, _, nsmAfter⟩ := effects
  have orchardAfter : after.orchard.valueBalance = before.orchard.valueBalance + prepared.orchardDelta := by
    simp only [SourceOrchardEffects, bound] at orchard
    obtain ⟨_, _, installed⟩ := orchard
    cases active : prepared.era.hasOrchard with
    | true => exact (by simpa only [active, ite_true] using installed : _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2
    | false =>
        have untouched : after.orchard = before.orchard := by simpa [active] using installed
        have noBundle : ∀ tx ∈ block.transactions, tx.orchard = none := fun tx mem =>
          noOrchard_before_nu5 active supported (step.transactions tx mem)
        have cbNone := noBundle coinbase (by simp [txs])
        have restNone : ∀ tx ∈ ordinary, tx.orchard = none := fun tx mem => noBundle tx (by simp [txs, mem])
        have zero := inactiveOrchard_ordinary ordered restNone
        rw [untouched, or, zero]
        simp [sourceCoinbaseFold, cbNone, balance]
  have ironwoodAfter : after.ironwood.valueBalance = before.ironwood.valueBalance + prepared.ironwoodDelta := by
    simp only [SourceIronwoodEffects, bound] at ironwood
    obtain ⟨_, _, installed⟩ := ironwood
    cases active : prepared.era.hasIronwood with
    | true => exact (by simpa only [active, ite_true] using installed : _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2
    | false =>
        have untouched : after.ironwood = before.ironwood := by simpa [active] using installed
        have noBundle : ∀ tx ∈ block.transactions, tx.ironwood = none := fun tx mem =>
          noIronwood_before_nu6_3 active supported (step.transactions tx mem)
        have cbNone := noBundle coinbase (by simp [txs])
        have restNone : ∀ tx ∈ ordinary, tx.ironwood = none := fun tx mem => noBundle tx (by simp [txs, mem])
        have zero := inactiveIronwood_ordinary ordered restNone
        rw [untouched, ir, zero]
        simp [sourceCoinbaseFold, cbNone, balance]
  have cancel := ordinaryLedger_cancels ordered
  have added := insertion_value insertion
  have positiveClaim := sourceCoinbase_value checked
  simp [foldLedger, sourceCoinbaseFold, added] at cancel
  have net : trackedLedgerValue after - trackedLedgerValue before =
      claimed - prepared.feeTotal + prepared.deferredNetChange := by
    unfold trackedLedgerValue
    rw [sproutAfter, saplingAfter, transparentAfter, orchardAfter, ironwoodAfter, deferredAfter,
      fees, sp, sa, or, ir, tr]
    omega
  let consensus := before.profile.consensus
  let height := before.height + 1
  let totalSubsidy := sourceTotalBlockSubsidy consensus height before.nsmValueBalance
  let loss := totalSubsidy + sourceMinerFees consensus height prepared.feeTotal - claimed -
    sourceDeferredNetChange consensus height totalSubsidy
  have claim : SourceCoinbaseClaim consensus height claimed prepared.feeTotal before.nsmValueBalance :=
    checkedClaim.claim
  have feeSplit :
      sourceMinerFees consensus height prepared.feeTotal +
        sourceNsmFeeContribution consensus height prepared.feeTotal = prepared.feeTotal := by
    by_cases nsmActive : sourceNsmActive consensus height
    · simp [sourceMinerFees, sourceNsmFeeContribution, nsmActive,
        Zcash.Accounting.Historical.nsmMinerFees]
    · simp [sourceMinerFees, sourceNsmFeeContribution, nsmActive]
  refine ⟨coinbase, ordinary, claimed, loss, txs, checked, checkedClaim, rfl, ?_, ?_, ?_, ?_⟩
  · cases nu6Active : sourceActiveAt consensus.activations.nu6 height with
    | false =>
        have deferredZero : sourceDeferredNetChange consensus height totalSubsidy = 0 := by
          simp [sourceDeferredNetChange, sourceDeferredContribution, sourceDeferredDisbursement, nu6Active]
        have bounded : claimed ≤ totalSubsidy + sourceMinerFees consensus height prepared.feeTotal := by
          simpa [SourceCoinbaseClaim, nu6Active] using claim
        dsimp only [loss]
        rw [deferredZero]
        omega
    | true =>
        have exact :
            claimed + sourceDeferredNetChange consensus height totalSubsidy =
              totalSubsidy + sourceMinerFees consensus height prepared.feeTotal := by
          simpa [SourceCoinbaseClaim, nu6Active] using claim
        dsimp only [loss]
        omega
  · rw [net, step.admission.deferredNetChange_eq, step.admission.totalSubsidy_eq]
    dsimp only [loss, totalSubsidy, consensus, height]
    simp only [sourceTotalBlockSubsidy]
    dsimp [consensus, height] at feeSplit
    omega
  · rw [nsmAfter, step.admission.nextNsm_eq]
  · intro nu6Active
    have exact :
        claimed + sourceDeferredNetChange consensus height totalSubsidy =
          totalSubsidy + sourceMinerFees consensus height prepared.feeTotal := by
      simpa [SourceCoinbaseClaim, consensus, height, nu6Active] using claim
    dsimp only [loss]
    omega

/-- At a NU6 height before NSM activation, the legacy issued-ledger law remains
the scheduled-subsidy delta. -/
theorem SourceLedgerDelta.nu6 {before after : State} {block : Block} {fees : Int}
    (delta : SourceLedgerDelta before block fees after)
    (active : sourceActiveAt before.profile.consensus.activations.nu6 (before.height + 1) = true)
    (beforeNu7 : sourceNsmActive before.profile.consensus (before.height + 1) = false) :
    trackedLedgerValue after - trackedLedgerValue before =
      sourceBlockSubsidy before.profile.consensus (before.height + 1) := by
  obtain ⟨_, _, _, loss, _, _, _, _, _, effect, _, exactClaim⟩ := delta
  have contributionZero :
      sourceNsmFeeContribution before.profile.consensus (before.height + 1) fees = 0 := by
    simp [sourceNsmFeeContribution, beforeNu7]
  have additionalZero :
      sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
        before.nsmValueBalance = 0 := by
    cases scheduled : before.profile.consensus.nu7 <;>
      simp [sourceAdditionalBlockSubsidy, sourceNsmReissuanceActive, scheduled, beforeNu7,
        Zcash.Accounting.Historical.nsmAdditionalSubsidy]
  simpa [effect, contributionZero, additionalZero, exactClaim active]

/-- From NU6 onward, the issued coordinate gains scheduled and additional
subsidy, then debits the aggregate NSM contribution exactly once. -/
theorem SourceLedgerDelta.issued_delta {before after : State} {block : Block} {fees : Int}
    (delta : SourceLedgerDelta before block fees after)
    (active : sourceActiveAt before.profile.consensus.activations.nu6 (before.height + 1) = true) :
    trackedLedgerValue after - trackedLedgerValue before =
      sourceBlockSubsidy before.profile.consensus (before.height + 1) +
        sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
          before.nsmValueBalance -
        sourceNsmFeeContribution before.profile.consensus (before.height + 1) fees := by
  obtain ⟨_, _, _, loss, _, _, _, _, _, effect, _, exactClaim⟩ := delta
  simpa [exactClaim active] using effect

/-- Source completion installs the one prepared reserve result alongside the
ordinary state effects; it cannot synthesize a second reserve outcome. -/
theorem SourcePreparedStep.nsm_installation {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.profile = before.profile ∧ after.height = before.height + 1 ∧
      after.nsmValueBalance = prepared.nextNsmValueBalance := by
  obtain ⟨completion, _, completed⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _, _, _, _, _, _, _, _, _, _⟩ := completed
  simp only [SourceCompletionEffects, step.binding.1] at effects
  obtain ⟨profile, height, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nsm⟩ := effects
  exact ⟨profile, height, nsm⟩

/-- Source completion installs the prepared deferred signed delta once. -/
theorem SourcePreparedStep.deferred_installation {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.deferredValueBalance = before.deferredValueBalance + prepared.deferredNetChange := by
  obtain ⟨completion, _, completed⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _, _, _, _, _, _, _, _, _, _⟩ := completed
  simp only [SourceCompletionEffects, step.binding.1] at effects
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferred, _, _⟩ := effects
  exact deferred

/-- The independently installed reserve remains in the source monetary range. -/
theorem SourcePreparedStep.nsm_money {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    SourceMoney before.profile.consensus after.nsmValueBalance := by
  obtain ⟨completion, _, completed⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nsmMoney⟩ := completed
  obtain ⟨_, _, installed⟩ := step.nsm_installation
  rw [installed]
  simpa only [step.binding.1] using nsmMoney

/-- Before activation, source installation keeps the stored NSM coordinate at
zero; the seed is visible only through the logical predecessor projection. -/
theorem SourcePreparedStep.nsm_zero_before_nu7 {before : State} {block : Block}
    {receivedAt : Nat} {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (inactive : sourceNsmActive before.profile.consensus (before.height + 1) = false) :
    after.nsmValueBalance = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, stored, _⟩ := step.ledgerDelta
  let consensus := before.profile.consensus
  let height := before.height + 1
  have next : after.nsmValueBalance =
      sourceNextNsmValueBalance consensus height before.nsmValueBalance prepared.feeTotal := by
    simpa [consensus, height] using stored
  have sourceInactive : sourceNsmActive consensus height = false := by
    simpa [consensus, height] using inactive
  cases scheduled : consensus.nu7 with
  | none =>
      simpa [sourceNextNsmValueBalance, scheduled] using next
  | some parameters =>
      cases activationPresent : consensus.activations.nu7 with
      | none =>
          simpa [sourceNextNsmValueBalance, scheduled, activationPresent] using next
      | some activationHeight =>
          have beforeActivation : height < activationHeight := by
            simpa [sourceNsmActive, scheduled, activationPresent, sourceActiveAt] using sourceInactive
          have zero := source_next_nsm_value_balance_before_activation consensus height
            before.nsmValueBalance prepared.feeTotal parameters activationHeight scheduled activationPresent
              beforeActivation
          rw [next, zero]

/-- The source storage recurrence contains the one activation credit and no
other seed injection. The separate logical projection exposes that credit at
the predecessor without changing this stored recurrence. -/
theorem SourcePreparedStep.stored_nsm_delta {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.nsmValueBalance - before.nsmValueBalance =
      sourceNsmFeeContribution before.profile.consensus (before.height + 1) prepared.feeTotal -
        sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
          before.nsmValueBalance +
        (storedNsmSeedCredit before.profile.consensus (before.height + 1) -
          storedNsmSeedCredit before.profile.consensus before.height) := by
  obtain ⟨_, _, installed⟩ := step.nsm_installation
  obtain ⟨_, _, _, _, _, _, _, _, _, checkedClaim⟩ := step.admission.coinbase
  let consensus := before.profile.consensus
  let height := before.height + 1
  change after.nsmValueBalance - before.nsmValueBalance =
    sourceNsmFeeContribution consensus height prepared.feeTotal -
      sourceAdditionalBlockSubsidy consensus height before.nsmValueBalance +
        (storedNsmSeedCredit consensus height - storedNsmSeedCredit consensus before.height)
  have parent : SourceNsmParentReserve consensus height before.nsmValueBalance := by
    simpa [consensus, height] using checkedClaim.parentReserveValid
  have next : after.nsmValueBalance =
      sourceNextNsmValueBalance consensus height before.nsmValueBalance prepared.feeTotal := by
    simpa [installed, consensus, height] using step.admission.nextNsm_eq
  cases scheduled : consensus.nu7 with
  | none =>
      have storedZero : before.nsmValueBalance = 0 := by
        simpa [SourceNsmParentReserve, scheduled] using parent
      simp [next, storedZero, sourceNextNsmValueBalance, sourceNsmFeeContribution,
        sourceAdditionalBlockSubsidy, storedNsmSeedCredit, sourceNsmActive, scheduled]
  | some parameters =>
      cases activationPresent : consensus.activations.nu7 with
      | none =>
          have impossible : False := by
            simpa [SourceNsmParentReserve, scheduled, activationPresent] using parent
          exact impossible.elim
      | some activationHeight =>
          by_cases beforeActivation : height < activationHeight
          · have beforeOrActivation : height ≤ activationHeight := Nat.le_of_lt beforeActivation
            have storedZero : before.nsmValueBalance = 0 := by
              simpa [SourceNsmParentReserve, scheduled, activationPresent, beforeOrActivation] using parent
            have nextZero := source_next_nsm_value_balance_before_activation consensus height
              before.nsmValueBalance prepared.feeTotal parameters activationHeight scheduled activationPresent
                beforeActivation
            have inactive : sourceNsmActive consensus height = false := by
              simp [sourceNsmActive, scheduled, activationPresent, sourceActiveAt,
                Nat.not_le_of_gt beforeActivation]
            have notActive : ¬ activationHeight ≤ height := Nat.not_le_of_gt beforeActivation
            have noContribution :
                sourceNsmFeeContribution consensus height prepared.feeTotal = 0 := by
              simp [sourceNsmFeeContribution, inactive]
            have noAdditional :
                sourceAdditionalBlockSubsidy consensus height before.nsmValueBalance = 0 := by
              simp [sourceAdditionalBlockSubsidy, sourceNsmReissuanceActive, sourceNsmActive,
                sourceActiveAt, scheduled, activationPresent, notActive,
                Zcash.Accounting.Historical.nsmAdditionalSubsidy]
            have noAdditionalZero :
                sourceAdditionalBlockSubsidy consensus height 0 = 0 := by
              simpa [storedZero] using noAdditional
            have seedAtHeight : storedNsmSeedCredit consensus height = 0 := by
              simp [storedNsmSeedCredit, scheduled, activationPresent,
                Nat.not_le_of_gt beforeActivation]
            have seedBefore : storedNsmSeedCredit consensus before.height = 0 := by
              have notAtOrBefore : ¬ activationHeight ≤ before.height := by omega
              simp [storedNsmSeedCredit, scheduled, activationPresent, notAtOrBefore]
            rw [next, nextZero, storedZero, noContribution, noAdditionalZero, seedAtHeight, seedBefore]
            omega
          · have active : activationHeight ≤ height := Nat.le_of_not_gt beforeActivation
            have nextActive := source_next_nsm_value_balance_active consensus height
              before.nsmValueBalance prepared.feeTotal parameters activationHeight scheduled activationPresent active
            by_cases atActivation : height = activationHeight
            · have storedZero : before.nsmValueBalance = 0 := by
                simpa [SourceNsmParentReserve, scheduled, activationPresent, atActivation] using parent
              have logicalParent := source_nsm_logical_parent_activation consensus height
                before.nsmValueBalance parameters activationHeight scheduled activationPresent atActivation
              have activationPositive : 0 < activationHeight := by omega
              have seedAtHeight :
                  storedNsmSeedCredit consensus height = parameters.initialNsmValueBalance := by
                simp [storedNsmSeedCredit, scheduled, activationPresent, activationPositive, atActivation]
              have seedBefore : storedNsmSeedCredit consensus before.height = 0 := by
                have notAtOrBefore : ¬ activationHeight ≤ before.height := by omega
                simp [storedNsmSeedCredit, scheduled, activationPresent, notAtOrBefore]
              rw [next, nextActive, logicalParent, storedZero, seedAtHeight, seedBefore]
              omega
            · have logicalParent :
                sourceNsmLogicalParentReserve consensus height before.nsmValueBalance =
                  before.nsmValueBalance := by
                simp [sourceNsmLogicalParentReserve, scheduled, activationPresent, atActivation]
              by_cases activationPositive : 0 < activationHeight
              · have seedAtHeight :
                    storedNsmSeedCredit consensus height = parameters.initialNsmValueBalance := by
                  simp [storedNsmSeedCredit, scheduled, activationPresent, activationPositive, active]
                have seedBefore :
                    storedNsmSeedCredit consensus before.height = parameters.initialNsmValueBalance := by
                  have activeBefore : activationHeight ≤ before.height := by omega
                  simp [storedNsmSeedCredit, scheduled, activationPresent, activationPositive, activeBefore]
                rw [next, nextActive, logicalParent, seedAtHeight, seedBefore]
                omega
              · have activationZero : activationHeight = 0 := by omega
                have seedAtHeight : storedNsmSeedCredit consensus height = 0 := by
                  simp [storedNsmSeedCredit, scheduled, activationPresent, activationPositive]
                have seedBefore : storedNsmSeedCredit consensus before.height = 0 := by
                  simp [storedNsmSeedCredit, scheduled, activationPresent, activationPositive]
                rw [next, nextActive, logicalParent, seedAtHeight, seedBefore]
                omega

/-- From activation onward the logical reserve, rather than the storage
representation, changes by contribution less additional subsidy. At activation
the helper reads the seed from the predecessor exactly once. -/
theorem SourcePreparedStep.logical_nsm_delta {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (active : sourceNsmActive before.profile.consensus (before.height + 1) = true) :
    after.logicalNsmValueBalance - before.logicalNsmValueBalance =
      sourceNsmFeeContribution before.profile.consensus (before.height + 1) prepared.feeTotal -
        sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
          before.nsmValueBalance := by
  obtain ⟨profile, afterHeight, _⟩ := step.nsm_installation
  obtain ⟨_, _, _, _, _, _, _, _, _, checkedClaim⟩ := step.admission.coinbase
  obtain ⟨_, _, _, _, _, _, _, _, _, _, storedNext, _⟩ := step.ledgerDelta
  let consensus := before.profile.consensus
  let height := before.height + 1
  change after.logicalNsmValueBalance - before.logicalNsmValueBalance =
    sourceNsmFeeContribution consensus height prepared.feeTotal -
      sourceAdditionalBlockSubsidy consensus height before.nsmValueBalance
  have sourceActive : sourceNsmActive consensus height = true := by
    simpa [consensus, height] using active
  have parent : SourceNsmParentReserve consensus height before.nsmValueBalance := by
    simpa [consensus, height] using checkedClaim.parentReserveValid
  have next : after.nsmValueBalance =
      sourceNextNsmValueBalance consensus height before.nsmValueBalance prepared.feeTotal := by
    simpa [consensus, height] using storedNext
  cases scheduled : consensus.nu7 with
  | none =>
      simp [sourceNsmActive, scheduled] at sourceActive
  | some parameters =>
      cases activationPresent : consensus.activations.nu7 with
      | none =>
          simp [sourceNsmActive, scheduled, activationPresent] at sourceActive
      | some activationHeight =>
          have selection : sourceEraAt consensus height = some prepared.era := by
            simpa [consensus, height] using step.admission.eraSelected
          have activationActive : sourceActiveAt (some activationHeight) height = true := by
            simpa [sourceNsmActive, scheduled, activationPresent] using sourceActive
          have parametersValid : validNu7Parameters consensus = true := by
            cases activationPlan : validActivations consensus.activations with
            | false =>
                simp [sourceEraAt, activationPlan] at selection
            | true =>
                cases valid : validNu7Parameters consensus with
                | false =>
                    simp only [sourceEraAt, activationPlan, Bool.not_true, Bool.false_eq_true,
                      activationActive, scheduled, activationPresent, ↓reduceIte, valid] at selection
                    cases selection
                | true => rfl
          have activationPositive : 0 < activationHeight := by
            have activationGreaterOne : 1 < activationHeight := by
              cases blossomPresent : consensus.activations.blossom with
              | none =>
                  simp [validNu7Parameters, scheduled, activationPresent, blossomPresent] at parametersValid
              | some blossom =>
                  simp only [validNu7Parameters, scheduled, activationPresent, blossomPresent,
                    Bool.and_eq_true, decide_eq_true_eq] at parametersValid
                  omega
            omega
          have activationLe : activationHeight ≤ height := by
            simpa [sourceNsmActive, scheduled, activationPresent, sourceActiveAt] using sourceActive
          have afterLogical : after.logicalNsmValueBalance = after.nsmValueBalance := by
            unfold State.logicalNsmValueBalance
            rw [profile, afterHeight]
            have scheduled' : before.profile.consensus.nu7 = some parameters := by
              simpa [consensus] using scheduled
            have activationPresent' :
                before.profile.consensus.activations.nu7 = some activationHeight := by
              simpa [consensus] using activationPresent
            have notPredecessor : before.height + 1 ≠ activationHeight - 1 := by omega
            simp [scheduled', activationPresent', Zcash.Accounting.Historical.nsmLogicalReserve,
              notPredecessor]
          have nextActive := source_next_nsm_value_balance_active consensus height
            before.nsmValueBalance prepared.feeTotal parameters activationHeight scheduled activationPresent
              activationLe
          by_cases atActivation : height = activationHeight
          · have storedZero : before.nsmValueBalance = 0 := by
              simpa [SourceNsmParentReserve, scheduled, activationPresent, atActivation] using parent
            have logicalParent := source_nsm_logical_parent_activation consensus height
              before.nsmValueBalance parameters activationHeight scheduled activationPresent atActivation
            have beforeLogical :
                before.logicalNsmValueBalance =
                  sourceNsmLogicalParentReserve consensus height before.nsmValueBalance := by
              unfold State.logicalNsmValueBalance
              have predecessor : before.height = activationHeight - 1 := by omega
              rw [scheduled, activationPresent]
              simp [Zcash.Accounting.Historical.nsmLogicalReserve, predecessor, storedZero]
              rw [← logicalParent, storedZero]
            rw [afterLogical, beforeLogical, next, nextActive]
            omega
          · have logicalParent :
              sourceNsmLogicalParentReserve consensus height before.nsmValueBalance =
                before.nsmValueBalance := by
              simp [sourceNsmLogicalParentReserve, scheduled, activationPresent, atActivation]
            have beforeLogical :
                before.logicalNsmValueBalance =
                  sourceNsmLogicalParentReserve consensus height before.nsmValueBalance := by
              unfold State.logicalNsmValueBalance
              have notPredecessor : before.height ≠ activationHeight - 1 := by
                intro predecessor
                apply atActivation
                dsimp [height]
                omega
              rw [scheduled, activationPresent]
              simp [Zcash.Accounting.Historical.nsmLogicalReserve, notPredecessor, logicalParent]
            rw [afterLogical, beforeLogical, next, nextActive]
            omega

/-- At an activated NSM step, issued value and the logical reserve have the
two complementary ZIP-235/237 deltas. -/
theorem SourcePreparedStep.nsm_conservation_delta {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (nu6Active : sourceActiveAt before.profile.consensus.activations.nu6 (before.height + 1) = true)
    (nsmActive : sourceNsmActive before.profile.consensus (before.height + 1) = true) :
    trackedLedgerValue after - trackedLedgerValue before =
      sourceBlockSubsidy before.profile.consensus (before.height + 1) +
        sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
          before.nsmValueBalance -
        sourceNsmFeeContribution before.profile.consensus (before.height + 1) prepared.feeTotal ∧
      after.logicalNsmValueBalance - before.logicalNsmValueBalance =
        sourceNsmFeeContribution before.profile.consensus (before.height + 1) prepared.feeTotal -
          sourceAdditionalBlockSubsidy before.profile.consensus (before.height + 1)
            before.nsmValueBalance :=
  ⟨step.ledgerDelta.issued_delta nu6Active, step.logical_nsm_delta nsmActive⟩

/-- At an NU6-exact, NSM-active source step, the issued ledger and logical
reserve together change by precisely the scheduled block subsidy. -/
theorem SourcePreparedStep.nsm_conservation_combined_delta {before : State} {block : Block}
    {receivedAt : Nat} {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (nu6Exact : sourceActiveAt before.profile.consensus.activations.nu6 (before.height + 1) = true)
    (nsmActive : sourceNsmActive before.profile.consensus (before.height + 1) = true) :
    (trackedLedgerValue after + after.logicalNsmValueBalance) -
        (trackedLedgerValue before + before.logicalNsmValueBalance) =
      sourceBlockSubsidy before.profile.consensus (before.height + 1) := by
  obtain ⟨issued, reserve⟩ := step.nsm_conservation_delta nu6Exact nsmActive
  omega

/-- The independent raw-source relation carries its own ledger consequence;
this path does not assume executable preparation succeeds. -/
theorem SourceRawBlockTransition.ledgerDelta (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (receivedAt : Nat) (receipts : List Receipt) (after : State)
    (transition : SourceRawBlockTransition primitives raw before block receivedAt receipts after) :
    ∃ prepared : Prepared, SourceLedgerDelta before block prepared.feeTotal after := by
  obtain ⟨_, prepared, step, _⟩ := transition
  exact ⟨prepared, step.ledgerDelta⟩

/-- The projected source relation likewise carries the accounting consequence
without any native or executable-success premise. -/
theorem SourceBlockTransition.ledgerDelta (before : State) (block : Block) (receivedAt : Nat)
    (receipts : List Receipt) (after : State)
    (transition : SourceBlockTransition before block receivedAt receipts after) :
    ∃ prepared : Prepared, SourceLedgerDelta before block prepared.feeTotal after := by
  obtain ⟨prepared, step⟩ := transition
  exact ⟨prepared, step.ledgerDelta⟩

/-- Derive the complete monetary delta from actual preparation and execution,
including the still-available pre-NU6 underclaim rule. -/
theorem acceptedStep_ledger_sound (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    SourceLedgerDelta before block prepared.feeTotal after :=
  (acceptedStep_prepared_sound before block receivedAt prepared receipts after reachable
    preparation finalization).1.ledgerDelta

theorem workerFinalize_ledger_sound (before : State) (prepared : Prepared) (receipts : List Receipt)
    (next : Worker) (height : Nat) (tip : Zcash.Types.Hash32)
    (reachable : WorkerReachable (.ready before (some prepared)))
    (accepted : workerFinalize (.ready before (some prepared)) receipts = (next, .accepted height tip)) :
    ∃ block after, next = .ready after none ∧ SourceLedgerDelta before block prepared.feeTotal after := by
  obtain ⟨block, receivedAt, after, preparedOk, finalized, installed, _⟩ :=
    workerFinalize_accepted_sound before prepared receipts next height tip reachable accepted
  exact ⟨block, after, installed, acceptedStep_ledger_sound before block receivedAt prepared receipts after
    (workerReachable_ready_history before (some prepared) reachable) preparedOk finalized⟩

/-- Independent source-genesis field consequences. They state the source
claims directly, rather than inheriting an executable constructor. -/
private theorem GenesisOrigin.fieldFacts {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) :
    state.transparentValueBalance = 0 ∧ state.sprout.valueBalance = 0 ∧
      state.sapling.valueBalance = 0 ∧ state.deferredValueBalance = 0 ∧
        state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert
          profile.consensus.genesis.emptySproutRoot {
            root := profile.consensus.genesis.emptySproutRoot
            frontier := profile.consensus.genesis.emptySproutFrontier
            leafCount := 0
          } ∧
          state.sapling.anchors = (∅ : HashSet).insert profile.consensus.genesis.emptySaplingRoot
            profile.consensus.genesis.emptySaplingRoot ∧
            state.orchard = emptyOrchardState ∧ state.ironwood = emptyOrchardState := by
  rcases origin with ⟨_, _, _, _, _, _, _, source⟩
  dsimp only [SourceGenesisState] at source
  rcases source with ⟨_, _, _, _, _, _, sproutAnchors, _, sproutBalance,
    _, _, saplingAnchors, _, saplingBalance, orchard, ironwood, _, transparent, deferred, _⟩
  exact ⟨transparent, sproutBalance, saplingBalance, deferred, sproutAnchors, saplingAnchors, orchard, ironwood⟩

theorem GenesisOrigin.transparentValueBalance_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.transparentValueBalance = 0 :=
  (GenesisOrigin.fieldFacts origin).1

theorem GenesisOrigin.sproutValueBalance_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.sprout.valueBalance = 0 :=
  (GenesisOrigin.fieldFacts origin).2.1

theorem GenesisOrigin.saplingValueBalance_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.sapling.valueBalance = 0 :=
  (GenesisOrigin.fieldFacts origin).2.2.1

theorem GenesisOrigin.deferredValueBalance_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.deferredValueBalance = 0 :=
  (GenesisOrigin.fieldFacts origin).2.2.2.1

/-- The independent source genesis starts with no stored NSM reserve. -/
theorem GenesisOrigin.nsmValueBalance_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.nsmValueBalance = 0 := by
  rcases origin with ⟨_, _, _, _, _, _, _, source⟩
  dsimp only [SourceGenesisState] at source
  rcases source with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nsm, _⟩
  exact nsm

theorem GenesisOrigin.sproutAnchors {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) :
    state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert
      profile.consensus.genesis.emptySproutRoot {
        root := profile.consensus.genesis.emptySproutRoot
        frontier := profile.consensus.genesis.emptySproutFrontier
        leafCount := 0
      } :=
  (GenesisOrigin.fieldFacts origin).2.2.2.2.1

theorem GenesisOrigin.saplingAnchors {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) :
    state.sapling.anchors = (∅ : HashSet).insert profile.consensus.genesis.emptySaplingRoot
      profile.consensus.genesis.emptySaplingRoot :=
  (GenesisOrigin.fieldFacts origin).2.2.2.2.2.1

private theorem GenesisOrigin.orchard_empty {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.orchard = emptyOrchardState :=
  (GenesisOrigin.fieldFacts origin).2.2.2.2.2.2.1

private theorem GenesisOrigin.ironwood_empty {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : state.ironwood = emptyOrchardState :=
  (GenesisOrigin.fieldFacts origin).2.2.2.2.2.2.2

/-- The complete independent source genesis has no tracked ledger value. -/
theorem GenesisOrigin.trackedLedgerValue_zero {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : trackedLedgerValue state = 0 := by
  have transparent := GenesisOrigin.transparentValueBalance_zero origin
  have sprout := GenesisOrigin.sproutValueBalance_zero origin
  have sapling := GenesisOrigin.saplingValueBalance_zero origin
  have deferred := GenesisOrigin.deferredValueBalance_zero origin
  have orchard := GenesisOrigin.orchard_empty origin
  have ironwood := GenesisOrigin.ironwood_empty origin
  simp [trackedLedgerValue, transparent, sprout, sapling, deferred, orchard, ironwood, emptyOrchardState]

private theorem scheduledTotal_next (amountAt : Nat → Int) (height : Nat) :
    scheduledTotal amountAt (height + 1) = scheduledTotal amountAt height + amountAt (height + 1) := by
  simp [scheduledTotal, List.range_succ, List.map_append, List.sum_append]

/-- Before NU7, the original height-only deferred recurrence remains exact.
The guard is on the actual source history, not a caller-supplied prepared
outcome. -/
theorem SourceAcceptedHistory.deferred_monetary_sound_before_nu7
    (primitives : HistoricalPrimitives) (state : State)
    (history : SourceAcceptedHistory primitives state)
    (inactive : sourceNsmActive state.profile.consensus state.height = false) :
    state.deferredValueBalance =
      scheduledTotal (fun height => sourceDeferredNetChange state.profile.consensus height
        (sourceBlockSubsidy state.profile.consensus height)) state.height := by
  induction history with
  | genesis raw profile block receipt state origin projection provider =>
      have height := origin.2.1
      have deferred := GenesisOrigin.deferredValueBalance_zero origin
      simp [height, deferred, scheduledTotal]
  | step raw before block receivedAt receipts after ancestor transition ih =>
      obtain ⟨_, prepared, step, _⟩ := transition
      obtain ⟨afterProfile, afterHeight, _⟩ := step.nsm_installation
      have childInactive : sourceNsmActive before.profile.consensus (before.height + 1) = false := by
        simpa [afterProfile, afterHeight] using inactive
      have parentInactive : sourceNsmActive before.profile.consensus before.height = false := by
        cases scheduled : before.profile.consensus.nu7 with
        | none =>
            simp [sourceNsmActive, scheduled]
        | some parameters =>
            cases activation : before.profile.consensus.activations.nu7 with
            | none =>
                simp [sourceNsmActive, scheduled, activation]
            | some activation =>
                simp [sourceNsmActive, scheduled, activation, sourceActiveAt] at childInactive ⊢
                omega
      have earlierDeferred := ih parentInactive
      have totalScheduled :
          sourceTotalBlockSubsidy before.profile.consensus (before.height + 1) before.nsmValueBalance =
            sourceBlockSubsidy before.profile.consensus (before.height + 1) := by
        cases scheduled : before.profile.consensus.nu7 <;>
          simp [sourceTotalBlockSubsidy, sourceAdditionalBlockSubsidy,
            sourceNsmReissuanceActive, scheduled, childInactive,
            Zcash.Accounting.Historical.nsmAdditionalSubsidy]
      rw [afterProfile, afterHeight, scheduledTotal_next, step.deferred_installation,
        step.admission.deferredNetChange_eq, step.admission.totalSubsidy_eq, totalScheduled,
        earlierDeferred]

/-- An actual source history ending before NU7 has no stored reserve. -/
theorem SourceAcceptedHistory.nsm_zero_before_nu7 (primitives : HistoricalPrimitives) (state : State)
    (history : SourceAcceptedHistory primitives state)
    (inactive : sourceNsmActive state.profile.consensus state.height = false) :
    state.nsmValueBalance = 0 := by
  induction history with
  | genesis raw profile block receipt state origin projection provider =>
      exact GenesisOrigin.nsmValueBalance_zero origin
  | step raw before block receivedAt receipts after ancestor transition ih =>
      obtain ⟨_, prepared, step, _⟩ := transition
      obtain ⟨afterProfile, afterHeight, _⟩ := step.nsm_installation
      have childInactive : sourceNsmActive before.profile.consensus (before.height + 1) = false := by
        simpa [afterProfile, afterHeight] using inactive
      exact step.nsm_zero_before_nu7 childInactive

/-- Every source history has a genesis-derived issued-plus-stored-reserve
conservation law. The seed appears once as an explicit stored credit at
activation; its predecessor-only logical projection is not an additional
issuance. Loss witnesses come exclusively from independent source steps, so
this theorem has no executable initialization or successful-prepare premise. -/
theorem SourceAcceptedHistory.monetary_sound (primitives : HistoricalPrimitives) (state : State)
    (history : SourceAcceptedHistory primitives state) :
    ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
      trackedLedgerValue state + state.nsmValueBalance =
        scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height +
          storedNsmSeedCredit state.profile.consensus state.height - losses.sum := by
  induction history with
  | genesis raw profile block receipt state origin projection provider =>
      have height := origin.2.1
      have ledgerZero := GenesisOrigin.trackedLedgerValue_zero origin
      have reserveZero := GenesisOrigin.nsmValueBalance_zero origin
      have profileBound := origin.1
      have seedZero : storedNsmSeedCredit profile.consensus 0 = 0 := by
        cases scheduled : profile.consensus.nu7 <;>
          cases activationPresent : profile.consensus.activations.nu7 <;>
            simp [storedNsmSeedCredit, scheduled, activationPresent] <;> omega
      exact ⟨[], by simp [height], by simp,
        by simpa [height, scheduledTotal, ledgerZero, reserveZero, profileBound] using seedZero.symm⟩
  | step raw before block receivedAt receipts after ancestor transition ih =>
      obtain ⟨losses, len, nonnegative, earlierTotal⟩ := ih
      obtain ⟨_, prepared, step, _⟩ := transition
      obtain ⟨_, _, _, loss, _, _, _, _, lossNonnegative, issued, _, _⟩ := step.ledgerDelta
      obtain ⟨afterProfile, afterHeight, _⟩ := step.nsm_installation
      have reserve := step.stored_nsm_delta
      refine ⟨losses ++ [loss], ?_, ?_, ?_⟩
      · simp [afterHeight, len]
      · intro value member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with beforeValue | rfl
        · exact nonnegative value beforeValue
        · exact lossNonnegative
      · rw [afterProfile, afterHeight, scheduledTotal_next, List.sum_append]
        simp only [List.sum_cons, List.sum_nil, Int.add_zero]
        omega

/-- The inherited issued-only accounting statement is retained in its exact
pre-NU7 scope; neither the logical seed nor the stored reserve is folded into
the six issued coordinates. -/
theorem SourceAcceptedHistory.issued_monetary_sound_before_nu7
    (primitives : HistoricalPrimitives) (state : State)
    (history : SourceAcceptedHistory primitives state)
    (inactive : sourceNsmActive state.profile.consensus state.height = false) :
    ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
      trackedLedgerValue state =
        scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height - losses.sum := by
  obtain ⟨losses, len, nonnegative, conservation⟩ :=
    SourceAcceptedHistory.monetary_sound primitives state history
  have storedZero := SourceAcceptedHistory.nsm_zero_before_nu7 primitives state history inactive
  have seedZero : storedNsmSeedCredit state.profile.consensus state.height = 0 := by
    cases scheduled : state.profile.consensus.nu7 with
    | none =>
        simp [storedNsmSeedCredit, scheduled]
    | some parameters =>
        cases activationPresent : state.profile.consensus.activations.nu7 with
        | none =>
            simp [storedNsmSeedCredit, scheduled, activationPresent]
        | some activationHeight =>
            have beforeActivation : ¬ activationHeight ≤ state.height := by
              simpa [sourceNsmActive, scheduled, activationPresent, sourceActiveAt] using inactive
            simp [storedNsmSeedCredit, scheduled, activationPresent, beforeActivation]
  exact ⟨losses, len, nonnegative, by omega⟩

/-- The global scheduled-supply bound needs an explicit provenance bridge:
the stored seed credit for this history must be covered by its earlier
unclaimed scheduled issuance. It is intentionally not a consequence of
source admission alone. -/
def SourceSeedToUnclaim (state : State) (losses : List Int) : Prop :=
  storedNsmSeedCredit state.profile.consensus state.height ≤ losses.sum

theorem sourceScheduledSupplyBound (state : State) (losses : List Int)
    (conservation :
      trackedLedgerValue state + state.nsmValueBalance =
        scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height +
          storedNsmSeedCredit state.profile.consensus state.height - losses.sum)
    (seedToUnclaim : SourceSeedToUnclaim state losses) :
    trackedLedgerValue state + state.nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height := by
  unfold SourceSeedToUnclaim at seedToUnclaim
  omega

/-- Executable histories refine the independent source-history conservation
law through the existing execution-to-source bridge. -/
theorem interpretedExecutionHistory_monetary_sound (primitives : HistoricalPrimitives) (state : State)
    (observed : InterpretedExecutionHistory primitives state) :
    SourceAcceptedHistory primitives state ∧
      ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
        trackedLedgerValue state + state.nsmValueBalance =
          scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height +
            storedNsmSeedCredit state.profile.consensus state.height - losses.sum := by
  have source := (interpretedExecutionHistory_sound primitives state observed).2.1
  exact ⟨source, SourceAcceptedHistory.monetary_sound primitives state source⟩

end Zcash.Chain.Historical
