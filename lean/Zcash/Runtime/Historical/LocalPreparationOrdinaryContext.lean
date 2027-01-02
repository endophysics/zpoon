module

public import Zcash.Runtime.Historical.LocalPreparationNullifiers
public import Zcash.Runtime.Historical.LocalPreparationSpend
import Zcash.Runtime.Historical.LocalPreparationTransaction
import Zcash.Validation.Historical.StateInvariant

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Historical (Bundle balance)

/-- The selected checked input total and the independently summed output
value. These operands, not an arbitrary pair of amounts, are compared by
the ordinary conservation and running fee rules. -/
def PreparationAmounts (consensus : Consensus) (transparentInputs : Int) (tx : Transaction)
    (valueIn valueOut : Int) : Prop :=
  ∃ shieldedIn, sourceShieldedIn consensus tx = some shieldedIn ∧
    sourceCheckedAdd consensus transparentInputs shieldedIn = some valueIn ∧
    sourceValueOut consensus tx = some valueOut

/-- Zebra-signed values after the failed ordinary transaction's contribution
to the block prefix. Sprout's source delta sums the two serialized fields
separately. -/
def OrdinaryPoolPrefixAmounts (state : State) (before : Fold) (tx : Transaction)
    (transparentInputs added : Int) : Prop :=
  SourceSignedPoolAmounts state.profile.consensus
    (-(before.transparentValueDelta + (added - transparentInputs)))
    (-(before.sproutValueDelta + ((tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
      (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum)))
    (-(before.saplingValueDelta - tx.saplingBalance))
    (-(before.orchardValueDelta - balance tx.orchard))
    (-(before.ironwoodValueDelta - balance tx.ironwood))

/-- Context-sensitive failures after transaction-local checks, at the exact
pre-transaction fold. The four nullifier paths retain separate source pools. -/
inductive OrdinaryContextFault (state : State) (height : Nat) (fold : Fold)
    (tx : Transaction) : RejectReason → Prop where
  | coinbase : isCoinbase tx = true → OrdinaryContextFault state height fold tx .coinbase
  | saplingAnchor {spend : Zcash.Pools.Sapling.Spend} :
      spend ∈ tx.saplingSpends → ¬SourceKnownSaplingAnchor state spend.anchor →
      OrdinaryContextFault state height fold tx .unknownAnchor
  | orchardAnchor {bundle : Bundle} : tx.orchard = some bundle → ¬SourceKnownOrchardBundleAnchor state bundle →
      OrdinaryContextFault state height fold tx .unknownAnchor
  | ironwoodAnchor {bundle : Bundle} : tx.ironwood = some bundle → ¬SourceKnownIronwoodBundleAnchor state bundle →
      OrdinaryContextFault state height fold tx .unknownAnchor
  | spend {reason} : SpendInputFault state.profile.consensus height fold.utxos tx.inputs reason →
      OrdinaryContextFault state height fold tx reason
  | coinbaseShielding {spent transparentInputs spentCoinbase} :
      PreparationInputValues state.profile.consensus height fold.utxos tx.inputs spent transparentInputs spentCoinbase →
      ¬SourceShieldedSpendPolicy state.profile.consensus spentCoinbase tx →
      OrdinaryContextFault state height fold tx .coinbase
  | shieldedInputAmount : sourceShieldedIn state.profile.consensus tx = none →
      OrdinaryContextFault state height fold tx .amount
  | aggregateInputAmount {spent transparentInputs spentCoinbase shieldedIn} :
      PreparationInputValues state.profile.consensus height fold.utxos tx.inputs spent transparentInputs spentCoinbase →
      sourceShieldedIn state.profile.consensus tx = some shieldedIn →
      sourceCheckedAdd state.profile.consensus transparentInputs shieldedIn = none →
      OrdinaryContextFault state height fold tx .amount
  | outputAmount : sourceValueOut state.profile.consensus tx = none → OrdinaryContextFault state height fold tx .amount
  | conservation {spent transparentInputs spentCoinbase valueIn valueOut} :
      PreparationInputValues state.profile.consensus height fold.utxos tx.inputs spent transparentInputs spentCoinbase →
      PreparationAmounts state.profile.consensus transparentInputs tx valueIn valueOut →
      valueIn < valueOut → OrdinaryContextFault state height fold tx .conservation
  | fees {spent transparentInputs spentCoinbase valueIn valueOut} :
      PreparationInputValues state.profile.consensus height fold.utxos tx.inputs spent transparentInputs spentCoinbase →
      PreparationAmounts state.profile.consensus transparentInputs tx valueIn valueOut →
      valueOut ≤ valueIn → ¬SourceMoney state.profile.consensus (fold.fees + (valueIn - valueOut)) →
      OrdinaryContextFault state height fold tx .amount
  | sproutNullifier : NullifierInsertConflict fold.sproutNullifiers
      (tx.joinSplits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2]) →
      OrdinaryContextFault state height fold tx .duplicateNullifier
  | saplingNullifier : NullifierInsertConflict fold.saplingNullifiers
      (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) →
      OrdinaryContextFault state height fold tx .duplicateNullifier
  | orchardNullifier {reason} : OrchardInsertFault fold.orchardNullifiers tx.orchard reason →
      OrdinaryContextFault state height fold tx reason
  | ironwoodNullifier {reason} : OrchardInsertFault fold.ironwoodNullifiers tx.ironwood reason →
      OrdinaryContextFault state height fold tx reason
  | poolPrefix {spent transparentInputs spentCoinbase after added} :
      PreparationInputValues state.profile.consensus height fold.utxos tx.inputs spent transparentInputs spentCoinbase →
      SourceOutputInsertion tx height false 0 spent 0 tx.outputs after added →
      SourceZebraPoolScope state.profile height → ¬OrdinaryPoolPrefixAmounts state fold tx transparentInputs added →
      OrdinaryContextFault state height fold tx .amount

private theorem failedBind {α β : Type} {action : Except RejectReason α} {next : α → Except RejectReason β}
    {reason : RejectReason} (failed : (action >>= next) = .error reason) :
    action = .error reason ∨ ∃ value, action = .ok value ∧ next value = .error reason := by
  cases action <;> simp_all [bind, Except.bind]

private theorem failedGuard {α : Type} {condition : Bool} {err reason : RejectReason} {next : Except RejectReason α}
    (failed : (require condition err >>= fun _ => next) = .error reason) :
    (condition = false ∧ reason = err) ∨ (condition = true ∧ next = .error reason) := by
  cases condition <;> simp_all [require, bind, Except.bind]

private theorem failedAmount {α : Type} {value : Option Int} {next : Int → Except RejectReason α} {reason : RejectReason}
    (failed : (match value with
      | none => Except.error RejectReason.amount >>= next
      | some amount => Except.ok amount >>= next) = .error reason) :
    (value = none ∧ reason = .amount) ∨ ∃ amount, value = some amount ∧ next amount = .error reason := by
  cases value <;> simp_all [bind, Except.bind]

private theorem sproutDelta_eq (splits : List Zcash.Pools.Sprout.JoinSplit) :
    sproutDelta splits = (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
      (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
  have go (splits : List Zcash.Pools.Sprout.JoinSplit) (start : Int) :
      splits.foldl (fun total split => total + split.vpubOld - split.vpubNew) start =
        start + (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum - (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
    induction splits generalizing start with
    | nil => simp
    | cons split splits ih =>
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega
  simpa [sproutDelta] using go splits 0

private theorem failedBundleAnchor {anchors : HashSet} {bundle : Option Bundle}
    (failed : (bundle.all fun b => anchors.contains b.anchor) = false) :
    ∃ b, bundle = some b ∧ anchors.contains b.anchor ≠ true := by
  cases bundle with
  | none => cases failed
  | some b => exact ⟨b, rfl, Bool.eq_false_iff.mp failed⟩

private theorem failedPoolPrefix {state : State} {height : Nat} {fold : Fold} {tx : Transaction}
    {transparentInputs added : Int}
    (failed : blockPoolPrefixInRange state.profile height
      (fold.transparentValueDelta + (added - transparentInputs))
      (fold.sproutValueDelta + sproutDelta tx.joinSplits) (fold.saplingValueDelta - tx.saplingBalance)
      (fold.orchardValueDelta - balance tx.orchard) (fold.ironwoodValueDelta - balance tx.ironwood) = false) :
    SourceZebraPoolScope state.profile height ∧ ¬OrdinaryPoolPrefixAmounts state fold tx transparentInputs added := by
  cases enabled : checkedChainPoolsAt state.profile height with
  | false => simp [blockPoolPrefixInRange, enabled] at failed
  | true =>
    refine ⟨(checkedChainPoolsAt_source _ _).mp enabled, ?_⟩
    intro amounts
    have ok := (signedPoolAmounts_source _ _ _ _ _ _).mpr
      ((sourceSignedPoolAmounts_neg_iff _ _ _ _ _ _).mp amounts)
    simp [blockPoolPrefixInRange, enabled, sproutDelta_eq, ok] at failed

set_option maxHeartbeats 600000 in
theorem ordinaryContextFault {state selected height time fold tx reason}
    (checked : transactionChecks state.profile.consensus selected height time tx = .ok ())
    (failed : applyOrdinary state selected height time fold tx = .error reason) :
    OrdinaryContextFault state height fold tx reason := by
  unfold applyOrdinary at failed
  have contextual := (failedBind failed).resolve_left (by simp [checked])
  obtain ⟨⟨⟩, _, failed⟩ := contextual
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · exact .coinbase (by simpa using bad)
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · by_contra known
    have pass : knownSaplingAnchors state.sapling.anchors tx.saplingSpends = true := by
      apply List.all_eq_true.mpr
      intro spend belongs
      by_contra failure
      exact known (.saplingAnchor belongs failure)
    simp [pass] at bad
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨bundle, h, bad⟩ := failedBundleAnchor bad
    exact .orchardAnchor h bad
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · obtain ⟨bundle, h, bad⟩ := failedBundleAnchor bad
    exact .ironwoodAnchor h bad
  rcases failedBind failed with spendFailed | ⟨⟨spent, previous, transparentInputs, spentCoinbase⟩, spentOk, failed⟩
  · exact .spend (spendInputFault spendFailed)
  have resolved := spendInputValues spentOk
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · apply OrdinaryContextFault.coinbaseShielding resolved
    rintro (off | notCoinbase | noOutputs)
    · simp [off] at bad
    · simp [notCoinbase] at bad
    · simp [noOutputs] at bad
  rcases failedAmount failed with ⟨bad, rfl⟩ | ⟨shieldedIn, shieldedEq, failed⟩
  · exact .shieldedInputAmount (by simpa only [preparationShieldedIn_eq] using bad)
  rcases failedAmount failed with ⟨bad, rfl⟩ | ⟨valueIn, inputEq, failed⟩
  · exact .aggregateInputAmount resolved (by simpa only [preparationShieldedIn_eq] using shieldedEq)
      (by simpa only [preparationCheckedAdd_eq] using bad)
  rcases failedAmount failed with ⟨bad, rfl⟩ | ⟨valueOut, outputEq, failed⟩
  · exact .outputAmount (by simpa only [preparationValueOut_eq] using bad)
  have amounts : PreparationAmounts state.profile.consensus transparentInputs tx valueIn valueOut :=
    ⟨shieldedIn, by simpa only [preparationShieldedIn_eq] using shieldedEq,
      by simpa only [preparationCheckedAdd_eq] using inputEq, by simpa only [preparationValueOut_eq] using outputEq⟩
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨conserved, failed⟩
  · exact .conservation resolved amounts (by simpa using bad)
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, failed⟩
  · exact .fees resolved amounts (by simpa using conserved) (by simpa [moneyRange, SourceMoney] using bad)
  rcases failedBind failed with bad | ⟨_, _, failed⟩
  · obtain ⟨rfl, conflict⟩ := sproutInsertConflict bad
    exact .sproutNullifier conflict
  rcases failedBind failed with bad | ⟨_, _, failed⟩
  · obtain ⟨rfl, conflict⟩ := saplingInsertConflict bad
    exact .saplingNullifier conflict
  rcases failedBind failed with bad | ⟨_, _, failed⟩
  · exact .orchardNullifier (orchardInsertFault bad)
  rcases failedBind failed with bad | ⟨_, _, failed⟩
  · exact .ironwoodNullifier (orchardInsertFault bad)
  rcases failedGuard failed with ⟨bad, rfl⟩ | ⟨_, impossible⟩
  · obtain ⟨scope, outOfRange⟩ := failedPoolPrefix bad
    exact .poolPrefix resolved (addOutputs_source_insertion _ _ _ _ _ _ _ _) scope outOfRange
  · cases impossible

end Zcash.Runtime.Historical.BranchProbe.LocalSource
