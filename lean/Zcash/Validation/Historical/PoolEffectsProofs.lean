module

public import Zcash.Validation.Historical.PoolEffectsSpec
public import Zcash.Validation.Historical.StateInvariant

@[expose] public section

namespace Zcash.Validation.Historical.PoolEffects

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Accounting.PoolEffects

/-- Successful checked addition exposes its mathematical operand result without
forgetting the range checks retained by the equality premise. -/
theorem checkedAdd_eq {consensus : Consensus} {left right total : Int}
    (checked : sourceCheckedAdd consensus left right = some total) : total = left + right := by
  unfold sourceCheckedAdd at checked
  dsimp only at checked
  split at checked <;> simp_all

/-- Successful signed subtraction exposes its mathematical result while its
signed intermediate checks remain represented by `checked`. -/
theorem checkedSignedSub_eq {consensus : Consensus} {left right total : Int}
    (checked : sourceCheckedSignedSub consensus left right = some total) : total = left - right := by
  unfold sourceCheckedSignedSub at checked
  dsimp only at checked
  split at checked <;> simp_all

/-- The ordered checked-money recursion agrees with the ordinary list sum; it
does not license replacing a failed checked schedule with an unchecked sum. -/
theorem checkedSum_eq {consensus : Consensus} {values : List Int} {total : Int}
    (checked : sourceSumMoney consensus values = some total) : total = values.sum := by
  induction values generalizing total with
  | nil => simpa [sourceSumMoney, eq_comm] using checked
  | cons value values ih =>
      simp only [sourceSumMoney, bind, Option.bind_eq_some_iff] at checked
      obtain ⟨restTotal, restChecked, added⟩ := checked
      simpa only [List.sum_cons, ih restChecked] using checkedAdd_eq added

/-- The resolved previous-output sequence is preserved in input order, and its
recorded total is exactly the sum of those retained output values. -/
theorem SourceResolvedInputs.total_readback {consensus : Consensus} {height : Nat}
    {table : UtxoTable} {inputs : List TxInput} {after : UtxoTable} {previous : List Output}
    {total : Int} {spentCoinbase : Bool}
    (resolved : SourceResolvedInputs consensus height table inputs after previous total spentCoinbase) :
    total = (previous.map Output.value).sum := by
  induction resolved with
  | empty => rfl
  | spend _ _ _ added ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [checkedAdd_eq added, ih]

/-- Output insertion sums every serialized output even when its script makes
it unspendable and therefore absent from the UTXO table. -/
theorem SourceOutputInsertion.total_readback {transaction : Transaction} {height index : Nat}
    {coinbase : Bool} {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (insertion : SourceOutputInsertion transaction height coinbase index table amount outputs after total) :
    total = amount + (outputs.map Output.value).sum := by
  induction insertion with
  | empty => simp
  | skip _ _ ih => simpa [Int.add_assoc] using ih
  | insert _ _ _ ih => simpa [Int.add_assoc] using ih

/-- Compatibility-friendly spelling for the source output insertion readback. -/
theorem outputInsertion_value {transaction : Transaction} {height index : Nat}
    {coinbase : Bool} {table after : UtxoTable} {amount total : Int} {outputs : List Output}
    (insertion : SourceOutputInsertion transaction height coinbase index table amount outputs after total) :
    total = amount + (outputs.map Output.value).sum :=
  SourceOutputInsertion.total_readback insertion

private theorem sourceStagedOut_eq {consensus : Consensus} {before after : Int}
    (orchard ironwood : Option Zcash.Pools.Orchard.Historical.Bundle)
    (checked :
      (match orchard with
      | none =>
          (some before).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some bundle => sourceCheckedAdd consensus withOrchard (max (-bundle.valueBalance) 0)
      | some bundle =>
          (sourceCheckedAdd consensus before (max (-bundle.valueBalance) 0)).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some nested => sourceCheckedAdd consensus withOrchard (max (-nested.valueBalance) 0)) = some after) :
    after = before + max (-Zcash.Pools.Orchard.Historical.balance orchard) 0 +
      max (-Zcash.Pools.Orchard.Historical.balance ironwood) 0 := by
  cases orchard with
  | none =>
      cases ironwood with
      | none =>
          simp [bind] at checked
          simpa [Zcash.Pools.Orchard.Historical.balance] using checked.symm
      | some bundle =>
          have added : sourceCheckedAdd consensus before (max (-bundle.valueBalance) 0) = some after := by
            simpa [bind] using checked
          simpa [Zcash.Pools.Orchard.Historical.balance] using checkedAdd_eq added
  | some orchard =>
      cases ironwood with
      | none =>
          cases orchardResult : sourceCheckedAdd consensus before (max (-orchard.valueBalance) 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              simp [bind, orchardResult] at checked
              rw [← checked, checkedAdd_eq orchardResult]
              simp [Zcash.Pools.Orchard.Historical.balance]
      | some ironwood =>
          cases orchardResult : sourceCheckedAdd consensus before (max (-orchard.valueBalance) 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              cases ironwoodResult : sourceCheckedAdd consensus withOrchard
                  (max (-ironwood.valueBalance) 0) with
              | none => simp [bind, orchardResult, ironwoodResult] at checked
              | some result =>
                  simp [bind, orchardResult, ironwoodResult] at checked
                  rw [← checked, checkedAdd_eq ironwoodResult, checkedAdd_eq orchardResult]
                  simp [Zcash.Pools.Orchard.Historical.balance]

private theorem sourceStagedIn_eq {consensus : Consensus} {before after : Int}
    (orchard ironwood : Option Zcash.Pools.Orchard.Historical.Bundle)
    (checked :
      (match orchard with
      | none =>
          (some before).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some bundle => sourceCheckedAdd consensus withOrchard (max bundle.valueBalance 0)
      | some bundle =>
          (sourceCheckedAdd consensus before (max bundle.valueBalance 0)).bind fun withOrchard =>
            match ironwood with
            | none => some withOrchard
            | some nested => sourceCheckedAdd consensus withOrchard (max nested.valueBalance 0)) = some after) :
    after = before + max (Zcash.Pools.Orchard.Historical.balance orchard) 0 +
      max (Zcash.Pools.Orchard.Historical.balance ironwood) 0 := by
  cases orchard with
  | none =>
      cases ironwood with
      | none =>
          simp [bind] at checked
          simpa [Zcash.Pools.Orchard.Historical.balance] using checked.symm
      | some bundle =>
          have added : sourceCheckedAdd consensus before (max bundle.valueBalance 0) = some after := by
            simpa [bind] using checked
          simpa [Zcash.Pools.Orchard.Historical.balance] using checkedAdd_eq added
  | some orchard =>
      cases ironwood with
      | none =>
          cases orchardResult : sourceCheckedAdd consensus before (max orchard.valueBalance 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              simp [bind, orchardResult] at checked
              rw [← checked, checkedAdd_eq orchardResult]
              simp [Zcash.Pools.Orchard.Historical.balance]
      | some ironwood =>
          cases orchardResult : sourceCheckedAdd consensus before (max orchard.valueBalance 0) with
          | none => simp [bind, orchardResult] at checked
          | some withOrchard =>
              cases ironwoodResult : sourceCheckedAdd consensus withOrchard (max ironwood.valueBalance 0) with
              | none => simp [bind, orchardResult, ironwoodResult] at checked
              | some result =>
                  simp [bind, orchardResult, ironwoodResult] at checked
                  rw [← checked, checkedAdd_eq ironwoodResult, checkedAdd_eq orchardResult]
                  simp [Zcash.Pools.Orchard.Historical.balance]

private theorem sourceValueOut_eq {consensus : Consensus} {transaction : Transaction} {value : Int}
    (checked : sourceValueOut consensus transaction = some value) :
    value = (transaction.outputs.map Output.value).sum +
      (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum +
      (if transaction.saplingBalance < 0 then -transaction.saplingBalance else 0) +
        max (-Zcash.Pools.Orchard.Historical.balance transaction.orchard) 0 +
          max (-Zcash.Pools.Orchard.Historical.balance transaction.ironwood) 0 := by
  simp only [sourceValueOut, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨transparent, transparentChecked, sprout, sproutChecked, withSprout, sproutAdded,
    withSapling, saplingAdded, final⟩ := checked
  have subtotal := checkedAdd_eq saplingAdded
  rw [checkedAdd_eq sproutAdded, checkedSum_eq transparentChecked, checkedSum_eq sproutChecked] at subtotal
  have staged := sourceStagedOut_eq transaction.orchard transaction.ironwood final
  rw [staged, subtotal]

private theorem sourceShieldedIn_eq {consensus : Consensus} {transaction : Transaction} {value : Int}
    (checked : sourceShieldedIn consensus transaction = some value) :
    value = (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum +
      (if transaction.saplingBalance > 0 then transaction.saplingBalance else 0) +
        max (Zcash.Pools.Orchard.Historical.balance transaction.orchard) 0 +
          max (Zcash.Pools.Orchard.Historical.balance transaction.ironwood) 0 := by
  simp only [sourceShieldedIn, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨sprout, sproutChecked, withSapling, saplingAdded, final⟩ := checked
  have subtotal := checkedAdd_eq saplingAdded
  rw [checkedSum_eq sproutChecked] at subtotal
  have staged := sourceStagedIn_eq transaction.orchard transaction.ironwood final
  rw [staged, subtotal]

/-- The five independently projected contribution deltas reproduce the source
transaction's signed public value-flow expression. -/
theorem SourceTransactionContributions.delta_total {transaction : Transaction} {previous : List Output}
    {flows : Contributions} (readback : SourceTransactionContributions transaction previous flows) :
    flows.deltas.total =
      ((transaction.outputs.map Output.value).sum - (previous.map Output.value).sum) +
        ((transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
          (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum) -
          transaction.saplingBalance - Zcash.Pools.Orchard.Historical.balance transaction.orchard -
            Zcash.Pools.Orchard.Historical.balance transaction.ironwood := by
  change Flow.delta flows.transparent + Flow.delta flows.sprout + Flow.delta flows.sapling +
      Flow.delta flows.orchard + Flow.delta flows.ironwood = _
  rw [readback.transparent, readback.sprout, readback.sapling, readback.orchard, readback.ironwood]
  rw [Flow.ofBalance_delta transaction.saplingBalance,
    Flow.ofBalance_delta (Zcash.Pools.Orchard.Historical.balance transaction.orchard),
    Flow.ofBalance_delta (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)]
  simp only [Flow.delta]
  omega

/-- C2: source checked conservation over the same resolved inputs yields the
negative-fee sum of the five gross-flow deltas. -/
theorem sourceContributions_cancel_fee {consensus : Consensus} {transaction : Transaction}
    {previous : List Output} {transparentInputs fee : Int} {flows : Contributions}
    (readback : SourceTransactionContributions transaction previous flows)
    (schedule : SourceCheckedSchedule consensus transparentInputs transaction fee)
    (resolvedTotal : transparentInputs = (previous.map Output.value).sum) :
    flows.deltas.total = -fee := by
  obtain ⟨shieldedIn, valueIn, valueOut, shieldedInStage, inputStage, outputStage, ordered,
    feeValue, feeMoney⟩ := schedule
  have inputValue := checkedAdd_eq inputStage
  rw [sourceShieldedIn_eq shieldedInStage] at inputValue
  have outputValue := sourceValueOut_eq outputStage
  have projected := readback.delta_total
  rw [projected]
  simp only [Int.max_def] at inputValue outputValue
  split at inputValue <;> split at inputValue <;> split at inputValue <;>
    split at outputValue <;> split at outputValue <;> split at outputValue <;> omega

/-- Construct the rich per-occurrence certificate directly from the existing
source ordinary-step relation. -/
theorem sourceOrdinaryEffect_of_step {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} (step : SourceOrdinaryStep state height transaction before after) :
    ∃ previous flows fee, SourceOrdinaryEffect state height before transaction previous flows fee after := by
  obtain ⟨spent, previous, transparentInputs, spentCoinbase, fee, added, resolved, _, conservation,
    insertion, contexts, feeUpdate, transparentUpdate⟩ := step.spendAndReplace
  exact ⟨previous, sourceContributions transaction previous, fee,
    .make step resolved (sourceCheckedSchedule_iff _ _ _ _ |>.mpr conservation) insertion contexts
      feeUpdate transparentUpdate sourceContributions_sound⟩

/-- Every indexed effect retains the actual Script previous-output vector. -/
theorem SourceOrdinaryEffect.context {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} {previous : List Output} {flows : Contributions} {fee : Int}
    (effect : SourceOrdinaryEffect state height before transaction previous flows fee after) :
    after.contextsRev = previous :: before.contextsRev := by
  cases effect with
  | make _ _ _ _ contexts _ _ _ => exact contexts

/-- Unpack one effect without losing the relation between its resolved previous
outputs, its contribution readback, and its checked conservation stages. -/
theorem SourceOrdinaryEffect.evidence {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} {previous : List Output} {flows : Contributions} {fee : Int}
    (effect : SourceOrdinaryEffect state height before transaction previous flows fee after) :
    ∃ spent transparentInputs spentCoinbase added,
      SourceResolvedInputs state.profile.consensus height before.utxos transaction.inputs spent previous
        transparentInputs spentCoinbase ∧
      SourceTransactionContributions transaction previous flows ∧
      SourceCheckedSchedule state.profile.consensus transparentInputs transaction fee ∧
      SourceConservation state.profile.consensus transparentInputs transaction fee ∧
      SourceOutputInsertion transaction height false 0 spent 0 transaction.outputs after.utxos added := by
  cases effect with
  | make step resolved schedule insertion contexts feeUpdate transparentUpdate readback =>
      exact ⟨_, _, _, _, resolved, readback, schedule,
        (sourceCheckedSchedule_iff _ _ _ _).mp schedule, insertion⟩

/-- Lift every source ordinary occurrence to the indexed contribution/fee
trace without dropping duplicate transaction occurrences. -/
theorem sourceOrdinaryEffects_of_ordinaries {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} (ordered : SourceOrdinaries state height before transactions after) :
    ∃ contributions fees, SourceOrdinaryEffects state height before transactions contributions fees after := by
  induction ordered with
  | empty fold => exact ⟨[], [], .empty fold⟩
  | @append before middle after transaction transactions step remaining ih =>
      obtain ⟨previous, flows, fee, effect⟩ := sourceOrdinaryEffect_of_step step
      obtain ⟨contributions, fees, effects⟩ := ih
      exact ⟨flows :: contributions, fee :: fees, .append effect effects⟩

/-- Every ordinary suffix appends exactly one Script context for each source
occurrence; it never rewrites the contexts preceding that suffix. -/
theorem SourceOrdinaryEffects.context_extension {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {contributions : List Contributions} {fees : List Int}
    (effects : SourceOrdinaryEffects state height before transactions contributions fees after) :
    ∃ contexts, after.contextsRev.reverse = before.contextsRev.reverse ++ contexts ∧
      contexts.length = transactions.length := by
  induction effects with
  | empty fold => exact ⟨[], by simp, rfl⟩
  | @append before middle after transaction transactions previous flows contributions fee fees effect remaining ih =>
      obtain ⟨contexts, extension, length⟩ := ih
      refine ⟨previous :: contexts, ?_, ?_⟩
      · rw [extension, effect.context]
        simp [List.append_assoc]
      · simp [length]

/-- Select one exact occurrence from an indexed ordinary suffix, retaining its
prefix and suffix traces as well as its own resolved-output index. -/
theorem SourceOrdinaryEffects.occurrence {state : State} {height : Nat} {start final : Fold}
    {transactions : List Transaction} {contributions : List Contributions} {fees : List Int}
    (effects : SourceOrdinaryEffects state height start transactions contributions fees final)
    {index : Nat} {transaction : Transaction} (selected : transactions[index]? = some transaction) :
    ∃ (leading trailing : List Transaction) (before middle after : Fold)
      (leadingContributions trailingContributions : List Contributions) (leadingFees trailingFees : List Int)
      (previous : List Output) (flows : Contributions) (fee : Int),
      transactions = leading ++ transaction :: trailing ∧ leading.length = index ∧
        SourceOrdinaryEffects state height start leading leadingContributions leadingFees before ∧
          SourceOrdinaryEffect state height before transaction previous flows fee middle ∧
            SourceOrdinaryEffects state height middle trailing trailingContributions trailingFees after ∧ after = final := by
  induction effects generalizing index transaction with
  | empty fold => simp at selected
  | @append before middle after head tail previous flows tailContributions fee tailFees effect remaining ih =>
      cases index with
      | zero =>
          have headEq : head = transaction := by simpa using selected
          subst transaction
          exact ⟨[], tail, before, middle, after, [], tailContributions, [], tailFees, previous, flows, fee,
            by simp, rfl, .empty before, effect, remaining, rfl⟩
      | succ index =>
          have selectedTail : tail[index]? = some transaction := by simpa using selected
          obtain ⟨leading, trailing, selectedBefore, selectedMiddle, selectedAfter,
            leadingContributions, trailingContributions, leadingFees, trailingFees, selectedPrevious,
            selectedFlows, selectedFee, split, leadingLength, leadingEffects, selectedEffect,
            trailingEffects, finalEq⟩ := ih selectedTail
          refine ⟨head :: leading, trailing, selectedBefore, selectedMiddle, selectedAfter,
            flows :: leadingContributions, trailingContributions, fee :: leadingFees, trailingFees,
            selectedPrevious, selectedFlows, selectedFee, ?_, ?_, .append effect leadingEffects,
            selectedEffect, trailingEffects, finalEq⟩
          · simpa [split]
          · simp [leadingLength]

/-- The fee list in an indexed ordinary trace is exactly the ordered fee
accumulator change. -/
theorem SourceOrdinaryEffects.fee_total {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {contributions : List Contributions} {fees : List Int}
    (effects : SourceOrdinaryEffects state height before transactions contributions fees after) :
    after.fees = before.fees + fees.sum := by
  induction effects with
  | empty fold => simp
  | @append before middle after transaction transactions previous flows contributions fee fees effect remaining ih =>
      cases effect with
      | make step resolved schedule insertion contexts feeUpdate transparentUpdate readback =>
          simp only [List.sum_cons]
          omega

/-- A rich occurrence advances the five-value fold exactly by its named
contribution deltas. -/
theorem SourceOrdinaryEffect.fold_delta {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} {previous : List Output} {flows : Contributions} {fee : Int}
    (effect : SourceOrdinaryEffect state height before transaction previous flows fee after) :
    foldDeltas after = Deltas.add (foldDeltas before) flows.deltas := by
  cases effect with
  | make step resolved schedule insertion contexts feeUpdate transparentUpdate readback =>
      have resolvedTotal := SourceResolvedInputs.total_readback resolved
      have insertedTotal := SourceOutputInsertion.total_readback insertion
      simp only [foldDeltas, Deltas.add, Coordinates.zipWith, Contributions.deltas, Coordinates.map]
      rw [step.sproutDelta, step.saplingDelta, step.orchardDelta, step.ironwoodDelta, transparentUpdate]
      rw [readback.transparent, readback.sprout, readback.sapling, readback.orchard, readback.ironwood]
      rw [resolvedTotal, insertedTotal]
      rw [Flow.ofBalance_delta transaction.saplingBalance,
        Flow.ofBalance_delta (Zcash.Pools.Orchard.Historical.balance transaction.orchard),
        Flow.ofBalance_delta (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)]
      simp only [Flow.delta]
      simp only [Coordinates.mk.injEq]
      exact ⟨by omega, True.intro, by omega, by omega, by omega⟩

theorem SourceOrdinaryEffect.negative_fee {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} {previous : List Output} {flows : Contributions} {fee : Int}
    (effect : SourceOrdinaryEffect state height before transaction previous flows fee after) :
    flows.deltas.total = -fee := by
  obtain ⟨_, _, _, _, resolved, readback, schedule, _, _⟩ := effect.evidence
  exact sourceContributions_cancel_fee readback schedule (SourceResolvedInputs.total_readback resolved)

/-- A rich occurrence preserves fold-delta-plus-fee, using its checked
conservation schedule rather than a second arithmetic derivation. -/
theorem SourceOrdinaryEffect.cancel {state : State} {height : Nat} {before after : Fold}
    {transaction : Transaction} {previous : List Output} {flows : Contributions} {fee : Int}
    (effect : SourceOrdinaryEffect state height before transaction previous flows fee after) :
    (foldDeltas after).total + after.fees = (foldDeltas before).total + before.fees := by
  have delta := effect.fold_delta
  have cancellation := effect.negative_fee
  cases effect with
  | make _ _ _ _ _ feeUpdate _ _ =>
      rw [delta, Deltas.add_total, feeUpdate, cancellation]
      omega

/-- The total of an ordered suffix's five-coordinate contribution deltas is
exactly the negated sum of its per-occurrence fees. -/
theorem SourceOrdinaryEffects.total_delta {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {contributions : List Contributions} {fees : List Int}
    (effects : SourceOrdinaryEffects state height before transactions contributions fees after) :
    (Deltas.sum (contributions.map Contributions.deltas)).total = -fees.sum := by
  induction effects with
  | empty fold => simp [Deltas.sum, Deltas.zero_total]
  | @append before middle after transaction transactions previous flows contributions fee fees effect remaining ih =>
      simp only [List.map_cons, List.sum_cons, Deltas.sum, Deltas.add_total]
      rw [effect.negative_fee, ih]
      omega

/-- Pointwise composition records the exact cumulative contribution delta. -/
theorem SourceOrdinaryEffects.fold_delta {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction} {contributions : List Contributions} {fees : List Int}
    (effects : SourceOrdinaryEffects state height before transactions contributions fees after) :
    foldDeltas after = Deltas.add (foldDeltas before)
      (Deltas.sum (contributions.map Contributions.deltas)) := by
  induction effects with
  | empty fold => simp [Deltas.sum, Deltas.add_zero]
  | @append before middle after transaction transactions previous flows contributions fee fees effect remaining ih =>
      rw [ih, effect.fold_delta]
      simp only [List.map_cons, Deltas.sum]
      exact Deltas.add_assoc _ _ _

/-- Cross-parent accounting API: ordinary cancellation is derived from the
new checked contribution composition, retaining the witness-bearing trace. -/
theorem ordinary_cancel {state : State} {height : Nat} {before after : Fold}
    {txs : List Transaction} (ordered : SourceOrdinaries state height before txs after) :
    (foldDeltas after).total + after.fees = (foldDeltas before).total + before.fees := by
  obtain ⟨contributions, fees, effects⟩ := sourceOrdinaryEffects_of_ordinaries ordered
  clear ordered
  induction effects with
  | empty fold => rfl
  | @append before middle after transaction transactions previous flows contributions fee fees effect remaining ih =>
      exact ih.trans effect.cancel

/-- C3: unpack one `SourcePreparedFold` into the occurrence-preserving checked
composition and all exact prepared candidate fields. -/
theorem SourcePreparedFold.composition {state : State} {block : Block} {prepared : Prepared}
    (source : SourcePreparedFold state block prepared) :
    SourcePreparedComposition state block prepared := by
  let original := source
  obtain ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchardNullifiers,
    coinbaseIronwoodNullifiers, folded, transactions, coinbaseInsertion, _, _, _, _, initialPrefix,
    ordered, candidateUtxos, candidateSproutNullifiers, candidateSaplingNullifiers,
    candidateOrchardNullifiers, candidateIronwoodNullifiers, scriptContexts, feeTotal, sproutDelta,
    saplingDelta, orchardDelta, ironwoodDelta, transparentDelta, sproutCommitments,
    saplingCommitments, orchardCommitments, ironwoodCommitments⟩ := source
  obtain ⟨contributions, fees, effects⟩ := sourceOrdinaryEffects_of_ordinaries ordered
  refine ⟨original, ?_⟩
  exact ⟨coinbase, ordinary, coinbaseTable, coinbaseAmount, coinbaseOrchardNullifiers,
    coinbaseIronwoodNullifiers,
    sourceCoinbaseFold state coinbase coinbaseTable coinbaseAmount coinbaseOrchardNullifiers
      coinbaseIronwoodNullifiers,
    folded, contributions, fees, transactions, coinbaseInsertion, rfl, initialPrefix, effects,
    candidateUtxos, candidateSproutNullifiers, candidateSaplingNullifiers, candidateOrchardNullifiers,
    candidateIronwoodNullifiers, scriptContexts, feeTotal, sproutDelta, saplingDelta, orchardDelta,
    ironwoodDelta, transparentDelta, sproutCommitments, saplingCommitments, orchardCommitments,
    ironwoodCommitments⟩

/-- Public direct bridge from the existing preparation certificate. -/
theorem prepared_composition {state : State} {block : Block} {prepared : Prepared} :
    SourcePreparedFold state block prepared → SourcePreparedComposition state block prepared :=
  SourcePreparedFold.composition

/-- Read one non-coinbase occurrence from the same prepared fold that fixed
the candidate Script contexts.  The returned prefix, occurrence, and suffix
are the packed checked trace; no separate resolution witness is accepted. -/
theorem SourcePreparedComposition.ordinaryAt {state : State} {block : Block} {prepared : Prepared}
    (composition : SourcePreparedComposition state block prepared) {ordinal : Nat} {transaction : Transaction}
    (ordinary : 0 < ordinal) (atTransaction : block.transactions[ordinal]? = some transaction) :
    ∃ (previous : List Output) (before middle after start : Fold) (flows : Contributions) (fee : Int)
      (coinbase : Transaction) (leading trailing : List Transaction)
      (leadingContributions trailingContributions : List Contributions) (leadingFees trailingFees : List Int),
      prepared.scriptContexts[ordinal]? = some previous ∧
      block.transactions = coinbase :: (leading ++ transaction :: trailing) ∧
      leading.length + 1 = ordinal ∧
      SourceOrdinaryEffects state (state.height + 1) start leading leadingContributions leadingFees before ∧
      SourceOrdinaryEffect state (state.height + 1) before transaction previous flows fee middle ∧
      SourceOrdinaryEffects state (state.height + 1) middle trailing trailingContributions trailingFees after := by
  obtain ⟨coinbase, all, _, _, _, _, start, folded, _, _, layout, _, startEq,
    _, effects, _, _, _, _, _, scriptContexts, _⟩ := composition.ordered
  cases ordinal with
  | zero => exact (Nat.not_lt_zero _ ordinary).elim
  | succ index =>
      have selected : all[index]? = some transaction := by simpa [layout] using atTransaction
      obtain ⟨leading, trailing, before, middle, after, leadingContributions, trailingContributions,
        leadingFees, trailingFees, previous, flows, fee, split, leadingLength, leadingEffects,
        selectedEffect, trailingEffects, afterFold⟩ := effects.occurrence selected
      obtain ⟨leadingContexts, leadingExtension, leadingContextLength⟩ := leadingEffects.context_extension
      obtain ⟨trailingContexts, trailingExtension, _⟩ := trailingEffects.context_extension
      have startContexts : start.contextsRev.reverse = [[]] := by
        rw [startEq]
        rfl
      have foldedContexts : folded.contextsRev.reverse =
          ([] :: leadingContexts) ++ previous :: trailingContexts := by
        rw [← afterFold, trailingExtension, selectedEffect.context, List.reverse_cons, leadingExtension, startContexts]
        simp [List.append_assoc]
      have prefixLength : ([] :: leadingContexts).length = index + 1 := by
        simp [leadingContextLength, leadingLength]
      have contextAt : prepared.scriptContexts[index + 1]? = some previous := by
        rw [scriptContexts, foldedContexts, List.getElem?_append_right (Nat.le_of_eq prefixLength)]
        simp [prefixLength]
      exact ⟨previous, before, middle, after, start, flows, fee, coinbase, leading, trailing,
        leadingContributions, trailingContributions, leadingFees, trailingFees, contextAt,
        layout.trans (congrArg (coinbase :: ·) split), congrArg (· + 1) leadingLength,
        leadingEffects, selectedEffect, trailingEffects⟩

/-- The executable preparation bridge uses the existing accepted-state
invariant, not an invariant manufactured from the desired composition. -/
theorem prepareBlock_success_composition (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (invariant : StateInvariant state)
    (success : prepareBlock state block receivedAt = .ok prepared) :
    SourcePreparedComposition state block prepared := by
  have source := (prepareBlock_success_foldInvariant state block receivedAt prepared invariant success).1
  exact prepared_composition source

end Zcash.Validation.Historical.PoolEffects
