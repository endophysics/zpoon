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

private theorem noOrchard_before_nu5 {c : Consensus} {era : Era} {height time : Nat} {tx : Transaction}
    (inactive : era.hasOrchard = false) (supported : era ≠ .unsupportedNu7)
    (admitted : SourceTransaction c era height time tx) : tx.orchard = none := by
  have format := admitted.2.1
  have notV5 : tx.version ≠ 5 := by
    intro version
    cases era <;> simp_all [Era.hasOrchard, SourceTransactionFormat]
  have notV6 : tx.version ≠ 6 := by
    intro version
    cases era <;> simp_all [Era.hasOrchard, SourceTransactionFormat]
  have auth := admitted.2.2.1
  simp [SourceBranchAuthorization, notV5, notV6] at auth
  exact auth.2.2.2

private theorem inactiveOrchard_ordinary {state : State} {height : Nat} {before after : Fold}
    {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after)
    (absent : ∀ tx ∈ txs, tx.orchard = none) : after.orchardValueDelta = before.orchardValueDelta := by
  induction ordered with
  | empty => rfl
  | @append first middle last tx txs step ordered ih =>
      rw [ih (fun later member => absent later (List.mem_cons_of_mem tx member)), step.orchardDelta]
      simp [absent tx (by simp), balance]

private theorem noIronwood_before_nu6_3 {c : Consensus} {era : Era} {height time : Nat} {tx : Transaction}
    (inactive : era.hasIronwood = false) (supported : era ≠ .unsupportedNu7)
    (admitted : SourceTransaction c era height time tx) : tx.ironwood = none := by
  have format := admitted.2.1
  have notV6 : tx.version ≠ 6 := by
    intro version
    cases era <;> simp_all [Era.hasIronwood, SourceTransactionFormat]
  have authorization := admitted.2.2.1
  simpa [notV6] using authorization.1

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
    (postNu6_3 : prepared.era.hasIronwood = true) :
    after.orchard.valueBalance ≤ before.orchard.valueBalance := by
  have nu6_3Era : prepared.era = .nu6_3 := by
    cases era : prepared.era <;> simp_all [Era.hasIronwood]
  have selected : eraAt before.profile.consensus (before.height + 1) = some .nu6_3 := by
    simpa [nu6_3Era] using step.admission.eraSelected
  have nu6_3Active : activeAt before.profile.consensus.activations.nu6_3 (before.height + 1) = true :=
    Zcash.Upgrades.Historical.eraAt_nu6_3_active before.profile.consensus (before.height + 1) selected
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
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, orchard, _, _, _, _, _, ironwood, _, _⟩ := completed
  have bound := step.binding.1
  simp only [SourceCompletionEffects, bound] at effects
  obtain ⟨_, _, _, _, _, _, _, _, _, sproutAfter, _, _, _, _, saplingAfter, transparentAfter, deferredAfter, _⟩ := effects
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
  let loss := sourceBlockSubsidy consensus height + prepared.feeTotal - claimed -
    sourceDeferredNetChange consensus height
  have claim := checkedClaim.claim
  refine ⟨coinbase, ordinary, claimed, loss, txs, checked, checkedClaim, rfl, ?_, ?_, ?_, ?_⟩
  · cases active : sourceActiveAt consensus.activations.nu6 height <;>
      simp [SourceCoinbaseClaim, ← show consensus = before.profile.consensus by rfl,
        ← show height = before.height + 1 by rfl, active] at claim
    · have zero : sourceDeferredNetChange consensus height = 0 := by
        simp [sourceDeferredNetChange, sourceDeferredContribution, sourceDeferredDisbursement, active]
      dsimp only [loss]
      omega
    · dsimp only [loss]
      omega
  · rw [net, step.admission.deferredNetChange_eq]
    dsimp only [loss, consensus, height]
    omega
  · intro active
    change sourceActiveAt consensus.activations.nu6 height = true at active
    change SourceCoinbaseClaim consensus height claimed prepared.feeTotal at claim
    simp [SourceCoinbaseClaim, active] at claim
    dsimp only [loss]
    omega
  · intro active
    change sourceActiveAt consensus.activations.nu6 height = false at active
    have zero : sourceDeferredNetChange consensus height = 0 := by
      simp [sourceDeferredNetChange, sourceDeferredContribution, sourceDeferredDisbursement, active]
    simp only [loss, zero, Int.sub_zero] <;> rfl

theorem SourceLedgerDelta.nu6 {before after : State} {block : Block} {fees : Int}
    (delta : SourceLedgerDelta before block fees after)
    (active : sourceActiveAt before.profile.consensus.activations.nu6 (before.height + 1) = true) :
    trackedLedgerValue after - trackedLedgerValue before =
      sourceBlockSubsidy before.profile.consensus (before.height + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, effect, exactClaim, _⟩ := delta
  simpa [exactClaim active] using effect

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

/-- Every source history has a genesis-derived deferred balance and tracked
ledger total. The loss witnesses come from independent `SourcePreparedStep`
certificates, so no executable initialization or transition is used here. -/
theorem SourceAcceptedHistory.monetary_sound (primitives : HistoricalPrimitives) (state : State)
    (history : SourceAcceptedHistory primitives state) :
    state.deferredValueBalance = scheduledTotal (sourceDeferredNetChange state.profile.consensus) state.height ∧
    ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
      trackedLedgerValue state = scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height - losses.sum := by
  induction history with
  | genesis raw profile block receipt state origin projection provider =>
      have height := origin.2.1
      have zero := GenesisOrigin.trackedLedgerValue_zero origin
      have deferred := GenesisOrigin.deferredValueBalance_zero origin
      exact ⟨by simp [height, deferred, scheduledTotal], [], by simp [height, scheduledTotal, zero]⟩
  | step raw before block receivedAt receipts after ancestor transition ih =>
      obtain ⟨earlierDeferred, losses, len, nonnegative, earlierTotal⟩ := ih
      obtain ⟨_, prepared, step, _⟩ := transition
      obtain ⟨_, _, _, loss, _, _, _, _, lossNonnegative, delta, _⟩ := step.ledgerDelta
      obtain ⟨_, _, completed⟩ := step.completion
      obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := completed
      simp only [SourceCompletionEffects, step.binding.1] at effects
      obtain ⟨afterProfile, afterHeight, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferred, _⟩ := effects
      refine ⟨?_, losses ++ [loss], ?_, ?_, ?_⟩
      · rw [afterProfile, afterHeight, scheduledTotal_next, deferred, step.admission.deferredNetChange_eq,
          earlierDeferred]
      · simp [afterHeight, len]
      · intro value member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with beforeValue | rfl
        · exact nonnegative value beforeValue
        · exact lossNonnegative
      · rw [afterProfile, afterHeight, scheduledTotal_next, List.sum_append]
        simp only [List.sum_cons, List.sum_nil, Int.add_zero]
        omega

/-- The executable history theorem is a refinement corollary of the source
history theorem through the existing execution-to-source soundness bridge. -/
theorem interpretedExecutionHistory_monetary_sound (primitives : HistoricalPrimitives) (state : State)
    (observed : InterpretedExecutionHistory primitives state) :
    SourceAcceptedHistory primitives state ∧
    state.deferredValueBalance = scheduledTotal (sourceDeferredNetChange state.profile.consensus) state.height ∧
    ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
      trackedLedgerValue state = scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height - losses.sum := by
  have source := (interpretedExecutionHistory_sound primitives state observed).2.1
  exact ⟨source, SourceAcceptedHistory.monetary_sound primitives state source⟩

end Zcash.Chain.Historical
