module

public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.Proofs
public import Zcash.Accounting.Historical.Proofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical (balance Bundle Action SourceCanonicalProofLength canonicalProofLengthValid_iff)
open Zcash.Transaction.Historical (Format expiryHeightInRange expired)

attribute [local simp] bind pure Except.bind Except.pure

/-- Source transaction validity for a canonical policy, even if the caller
supplies the era directly rather than deriving it from the activation schedule.
The extra Orchard proof-length case is independent of the executable check. -/
structure SourceTransactionAdmission (consensus : Consensus) (era : Era) (height time : Nat)
    (transaction : Transaction) : Prop where
  source : SourceTransaction consensus era height time transaction
  ironwoodEraOrchardProof : era.hasIronwood = true → SourceCanonicalProofLength transaction.orchard

/-- A selected Ironwood-era policy is already past the NU6.2 activation. -/
private theorem activeNu62_of_selected_ironwood {consensus : Consensus} {era : Era} {height : Nat}
    (selected : sourceEraAt consensus height = some era) (ironwood : era.hasIronwood = true) :
    activeAt consensus.activations.nu6_2 height = true := by
  rw [← eraAt_matches_source] at selected
  cases valid : validActivations consensus.activations
  · simp [eraAt, valid] at selected
  cases nu62 : activeAt consensus.activations.nu6_2 height
  · have nu63 := notActiveNu63_of_notActiveNu62 _ _ valid nu62
    have nu7 := notActiveNu7_of_notActiveNu63 _ _ valid nu63
    have nu8 := notActiveNu8_of_notActiveNu7 _ _ valid nu7
    have earlier : eraAtUnchecked consensus.activations height = era := by
      simpa [eraAt, valid, nu8, nu7, nu63] using selected
    rw [← earlier] at ironwood
    simp only [eraAtUnchecked] at ironwood
    repeat' (first | contradiction | split at ironwood)
  · rfl

/-- The extra direct-policy gate introduces no new premise when the era is
selected from the source deployment. -/
theorem SourceTransactionAdmission.of_selected {consensus : Consensus} {era : Era} {height time : Nat}
    {transaction : Transaction} (selected : sourceEraAt consensus height = some era)
    (source : SourceTransaction consensus era height time transaction) :
    SourceTransactionAdmission consensus era height time transaction :=
  ⟨source, fun ironwood => source.1.1 (activeNu62_of_selected_ironwood selected ironwood)⟩

private theorem checkedAdd_matches_source (consensus : Consensus) (left right : Int) :
    checkedAdd consensus left right = sourceCheckedAdd consensus left right := by
  simp [sourceCheckedAdd, checkedAdd, moneyRange, Bool.and_assoc]

private theorem sumMoney_matches_source (consensus : Consensus) (values : List Int) :
    sumMoney consensus values = sourceSumMoney consensus values := by
  induction values with
  | nil => rfl
  | cons value values tail => simp [sumMoney, sourceSumMoney, tail, checkedAdd_matches_source]

private theorem valueOut_matches_source (consensus : Consensus) (transaction : Transaction) :
    transactionValueOut consensus transaction = sourceValueOut consensus transaction := by
  simp [transactionValueOut, outputValue, sourceValueOut, sumMoney_matches_source, checkedAdd_matches_source] <;> rfl

private theorem shieldedIn_matches_source (consensus : Consensus) (transaction : Transaction) :
    transactionShieldedIn consensus transaction = sourceShieldedIn consensus transaction := by
  simp [transactionShieldedIn, sourceShieldedIn, sumMoney_matches_source, checkedAdd_matches_source] <;> rfl

private theorem require_ok_iff {ε : Type} (condition : Bool) (reason : ε) :
    require condition reason = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem require_bind_ok_iff {ε α : Type} (condition : Bool) (reason : ε)
    (next : Except ε α) (value : α) :
    (require condition reason >>= fun _ => next) = .ok value ↔ condition = true ∧ next = .ok value := by
  cases condition <;> simp [require]

/-- The same projected transaction passes every non-parent-dependent guard,
including the separately applicable Orchard and Ironwood proof-length rules. -/
theorem transactionChecks_of_source {consensus : Consensus} {era : Era} {height time : Nat}
    {transaction : Transaction} (admission : SourceTransactionAdmission consensus era height time transaction) :
    transactionChecks consensus (policy consensus height era) height time transaction = .ok () := by
  have ⟨source, ironwoodEraOrchardProof⟩ := admission
  rcases source with ⟨⟨proofLength, ironwoodLength, nonnegative⟩, format, branch, expiry, sapling,
    ⟨orchard, orchardFlags⟩, ironwood, inputs, outputs, counts, outputMoney, joinSplitMoney, valueOut,
    shieldedIn, size, unique, nullifiers, deposits, finality, restriction⟩
  simp only [transactionChecks, orchardCrossAddressCheck, require_bind_ok_iff, require_ok_iff]
  refine ⟨?_, ?_, ?_, (validTransactionFormat_iff_source _ _ _ _).mpr format,
    (validBranch_iff_source _ _).mpr branch, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (canonicalProofLengthValid_iff _).mpr ironwoodLength, ?_, unique,
    (uniqueNullifiers_iff_source _ _).mpr nullifiers, ?_, ?_, finality, ?_, ?_, ?_⟩
  · simp only [transactionShape, decide_eq_true_eq]
    split at size
    · exact Nat.le_trans size (by decide)
    · exact size
  · simpa [SourceTransactionInputs, shieldedInputs, or_assoc] using inputs
  · simpa [SourceTransactionOutputs, shieldedOutputs, or_assoc] using outputs
  · cases era <;> simpa [policy, Format.maxBytes] using size
  · exact List.all_eq_true.mpr (fun out h => by simpa [moneyRange, SourceMoney] using outputMoney out h)
  · apply List.all_eq_true.mpr
    intro js member
    simpa [Zcash.Pools.Sprout.validJoinSplit, SourceJoinSplitMoney, SourceMoney, and_assoc] using
      joinSplitMoney js member
  · simpa [Zcash.Pools.Sapling.validBalance, SourceSaplingBalance, and_assoc, or_assoc] using sapling
  · rw [Bool.and_eq_true]
    exact ⟨(Zcash.Pools.Orchard.Historical.validBundle_iff _ _).mpr orchard,
      (Zcash.Pools.Orchard.Historical.validBundle_iff _ _).mpr ironwood⟩
  · cases present : transaction.orchard with
    | none => rfl
    | some bundle => simpa using orchardFlags bundle present
  · rw [Bool.or_eq_true]
    by_cases active : (policy consensus height era).orchardCanonicalProofs = true
    · refine Or.inr ((canonicalProofLengthValid_iff _).mpr ?_)
      simp only [policy, Bool.or_eq_true] at active
      exact active.elim proofLength ironwoodEraOrchardProof
    · simp [active]
  · simpa [policy, SourceSaplingComponentBounds] using counts
  · simp [valueOut_matches_source, shieldedIn_matches_source, valueOut, shieldedIn]
  · cases era <;> cases coinbase : isCoinbase transaction <;>
      simpa [SourceExpiry, Era.hasOrchard, policy, coinbase, Format.enforcesExpiry,
        expiryHeightInRange, expired, Nat.not_lt, or_assoc] using expiry
  · by_cases restricted : era = .canopy ∨ era.hasOrchard = true
    · simpa [policy, Zcash.Pools.Sprout.DepositPolicy.accepts, restricted] using deposits restricted
    · simp [policy, Zcash.Pools.Sprout.DepositPolicy.accepts, restricted]
  · by_cases disabled : orchardActionsDisabled consensus height = true
    · simpa [policy, disabled] using restriction ((orchardActionsDisabled_source _ _).mp disabled)
    · simp [policy, disabled]
  · by_cases active : activeAt consensus.activations.nu6_3 height = true
    · simpa [active] using nonnegative active
    · simp [active]

/-- Ordered lookup/removal with checked contributions realizes exactly the
source's previous-output vector, value sum and coinbase-spend flag. -/
theorem spendInputs_of_source {consensus : Consensus} {height : Nat} {transaction : Transaction}
    {table after : UtxoTable} {inputs : List TxInput} {previous : List Output} {total : Int} {flag : Bool}
    (resolved : SourceResolvedInputs consensus height table inputs after previous total flag) :
    spendInputs consensus height transaction table inputs = .ok (after, previous, total, flag) := by
  induction resolved with
  | empty => rfl
  | @spend table input inputs after previous total spentCoinbase utxo amount found mature resolved sum ih =>
    have allowed : (utxo.coinbase && utxo.originHeight + consensus.subsidy.coinbaseMaturity > height) = false := by
      cases flag : utxo.coinbase <;> simp_all [SourceMature, Nat.not_lt]
    simp [spendInputs, found.1, allowed, ih, checkedAdd_matches_source, sum]

private theorem spendable_iff (output : Output) :
    unspendableOutput output = false ↔ SourceSpendable output := by
  cases leading : output.scriptPubKey.data[0]? <;>
    simp [unspendableOutput, SourceSpendable, leading, Nat.not_lt]

/-- Skipped outputs still advance the serialized output index and contribute
value. Installed outputs retain the source transaction's version and height. -/
theorem addOutputs_of_source {transaction : Transaction} {height : Nat} {coinbase : Bool}
    {index : Nat} {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (inserted : SourceOutputInsertion transaction height coinbase index table amount outputs after total)
    (bound : index + outputs.length ≤ UInt32.size) :
    addOutputs transaction height coinbase index table amount outputs bound = (after, total) := by
  induction inserted with
  | empty => rfl
  | @skip index table amount output outputs after total skip inserted ih =>
    have excluded : unspendableOutput output = true := by
      cases check : unspendableOutput output with
      | false => exact (skip ((spendable_iff _).mp check)).elim
      | true => rfl
    simpa only [addOutputs, excluded, ite_true] using ih (by simp only [List.length_cons] at bound; omega)
  | @insert index table amount output outputs after total bounded spendable inserted ih =>
    simpa only [addOutputs, (spendable_iff _).mpr spendable, Bool.false_eq_true, ite_false] using
      ih (by simp only [List.length_cons] at bound; omega)

private theorem addSproutNullifiers_of_source {before after : HashSet} {splits : List Zcash.Pools.Sprout.JoinSplit}
    (fresh : SourceFreshEntries before (splits.flatMap fun s => [s.nullifiers.1, s.nullifiers.2]) after) :
    addSproutNullifiers RejectReason.duplicateNullifier before splits = .ok after := by
  induction splits generalizing before with
  | nil => cases fresh; rfl
  | cons split splits ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at fresh
    cases fresh with
    | add first tail =>
      cases tail with
      | add second rest => simp [addSproutNullifiers, freshNullifier, first, second, ih rest]

private theorem addSaplingNullifiers_of_source {before after : HashSet} {spends : List Zcash.Pools.Sapling.Spend}
    (fresh : SourceFreshEntries before (spends.map Zcash.Pools.Sapling.Spend.nullifier) after) :
    addSaplingNullifiers RejectReason.duplicateNullifier before spends = .ok after := by
  induction spends generalizing before with
  | nil => cases fresh; rfl
  | cons spend spends ih =>
    cases fresh with
    | add absent rest => simp [addSaplingNullifiers, freshNullifier, absent, ih rest]

private theorem addOrchardActions_of_source {before after : HashSet} {actions : List Action}
    (fresh : SourceFreshEntries before (actions.map Action.nullifier) after) :
    actions.foldlM (fun (set : HashSet) (action : Action) =>
      if set.contains action.nullifier then Except.error RejectReason.duplicateNullifier
      else Except.ok (set.insert action.nullifier action.nullifier)) before = .ok after := by
  induction actions generalizing before with
  | nil => cases fresh; rfl
  | cons action actions ih =>
    cases fresh with
    | add absent rest =>
      have notContained : before.contains action.nullifier = false := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, absent]
        rfl
      simpa only [List.foldlM, notContained, Bool.false_eq_true, ite_false, bind, Except.bind] using ih rest

/-- Every serialized Action nullifier enters the namespace supplied by the
caller; Orchard and Ironwood use this same routine over different maps. -/
theorem addOrchardNullifiers_of_source {before after : HashSet} {bundle : Option Bundle}
    (fresh : SourceFreshEntries before (SourceOrchardNullifiers bundle) after) :
    addOrchardNullifiers before bundle = .ok after := by
  cases bundle with
  | none => cases fresh; rfl
  | some bundle => exact addOrchardActions_of_source fresh

theorem knownOrchardAnchor_of_source {state : State} {bundle : Option Bundle}
    (known : SourceOrchardBundleAnchor state bundle) :
    bundle.all (fun b => state.orchard.anchors.contains b.anchor) = true := by
  cases bundle with
  | none => rfl
  | some _ => exact known

theorem knownIronwoodAnchor_of_source {state : State} {bundle : Option Bundle}
    (known : SourceIronwoodBundleAnchor state bundle) :
    bundle.all (fun b => state.ironwood.anchors.contains b.anchor) = true := by
  cases bundle with
  | none => rfl
  | some _ => exact known

theorem blockPoolPrefixInRange_of_source {profile : Profile} {height : Nat} {fold : Fold}
    (inRange : SourceBlockPoolPrefix profile height fold) :
    blockPoolPrefixInRange profile height fold.transparentValueDelta fold.sproutValueDelta
      fold.saplingValueDelta fold.orchardValueDelta fold.ironwoodValueDelta = true := by
  cases enabled : checkedChainPoolsAt profile height with
  | false => simp [blockPoolPrefixInRange, enabled]
  | true =>
    have scope := (checkedChainPoolsAt_source profile height).mp enabled
    have amounts := (sourceSignedPoolAmounts_neg_iff _ _ _ _ _ _).mp (inRange scope)
    simpa [blockPoolPrefixInRange, enabled] using (signedPoolAmounts_source _ _ _ _ _ _).mpr amounts

private theorem sproutDelta_matches_sum (splits : List Zcash.Pools.Sprout.JoinSplit) :
    sproutDelta splits = (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
      (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
  have go (splits : List Zcash.Pools.Sprout.JoinSplit) (start : Int) :
      splits.foldl (fun total split => total + split.vpubOld - split.vpubNew) start =
        start + (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
          (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
    induction splits generalizing start with
    | nil => simp
    | cons split splits tail =>
      simp only [List.foldl_cons, tail, List.map_cons, List.sum_cons]
      omega
  simpa [sproutDelta] using go splits 0

/-- A source ordinary step determines the entire executable next fold. The
parent supplies the anchors, whereas inputs and freshness use the current
block prefix's indexes. Contexts come from the same resolution as the fee. -/
theorem applyOrdinary_of_source {state : State} {era : Era} {height time : Nat} {before after : Fold}
    {transaction : Transaction}
    (admission : SourceTransactionAdmission state.profile.consensus era height time transaction)
    (effects : SourceOrdinaryStep state height transaction before after) :
    applyOrdinary state (policy state.profile.consensus height era) height time before transaction = .ok after := by
  rcases effects.spendAndReplace with ⟨spent, previous, inputs, flag, fee, added, resolved, shieldedSpend,
    ⟨shielded, valueIn, valueOut, shieldedEq, valueInEq, valueOutEq, conserved, feeEq, _⟩,
    insertion, contexts, fees, transparent⟩
  have anchors : knownSaplingAnchors state.sapling.anchors transaction.saplingSpends = true := by
    simpa [knownSaplingAnchors, SourceKnownSaplingAnchor, List.all_eq_true] using effects.knownSapling
  have shielding : (!(state.profile.consensus.subsidy.coinbaseMustBeShielded && flag &&
      !transaction.outputs.isEmpty)) = true := by
    cases rule : state.profile.consensus.subsidy.coinbaseMustBeShielded <;> cases flag <;>
      simp_all [SourceShieldedSpendPolicy]
  have feeRange : moneyRange state.profile.consensus after.fees = true := by
    simpa [moneyRange, SourceMoney] using effects.feeMoney
  have spend := spendInputs_of_source (transaction := transaction) resolved
  have insert := addOutputs_of_source insertion (by simpa using transaction.outputsBounded)
  simp only [applyOrdinary, transactionChecks_of_source admission, effects.ordinary, Bool.not_false,
    knownOrchardAnchor_of_source effects.knownOrchard, knownIronwoodAnchor_of_source effects.knownIronwood,
    anchors, spend, shielding, shieldedIn_matches_source, shieldedEq, checkedAdd_matches_source, valueInEq,
    valueOut_matches_source, valueOutEq, decide_eq_true conserved, require, ite_true, bind, Except.bind,
    ← feeEq, ← fees, feeRange, addSproutNullifiers_of_source effects.sproutFresh,
    addSaplingNullifiers_of_source effects.saplingFresh, addOrchardNullifiers_of_source effects.orchardFresh,
    addOrchardNullifiers_of_source effects.ironwoodFresh, insert, sproutDelta_matches_sum,
    ← effects.sproutDelta, ← effects.saplingDelta, ← effects.orchardDelta, ← effects.ironwoodDelta,
    ← transparent, blockPoolPrefixInRange_of_source effects.poolPrefix, ← contexts]
  rfl

/-- Realize the chronological source fold, including in-block output spends,
without supplying successful executor steps or reinterpreting their parent. -/
theorem applyOrdinaries_of_source {state : State} {era : Era} {height time : Nat} {before after : Fold}
    {transactions : List Transaction}
    (admission : ∀ tx ∈ transactions, SourceTransactionAdmission state.profile.consensus era height time tx)
    (effects : SourceOrdinaries state height before transactions after) :
    applyOrdinaries state (policy state.profile.consensus height era) height time before transactions = .ok after := by
  induction effects with
  | empty => rfl
  | append step rest ih =>
    rw [applyOrdinaries, applyOrdinary_of_source (admission _ (List.mem_cons_self ..)) step]
    exact ih fun tx member => admission tx (List.mem_cons_of_mem _ member)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
