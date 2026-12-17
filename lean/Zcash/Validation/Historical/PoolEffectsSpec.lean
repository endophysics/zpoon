module

public import Zcash.Accounting.PoolEffects.Spec
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical.PoolEffects

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Accounting.PoolEffects

/-- The five chain-pool deltas accumulated by a preparation fold. -/
def foldDeltas (fold : Fold) : Deltas :=
  ⟨fold.transparentValueDelta, fold.sproutValueDelta, fold.saplingValueDelta,
    fold.orchardValueDelta, fold.ironwoodValueDelta⟩

/-- Direct, pure readback of gross public flows from one transaction and its
actual ordered resolution.  Every serialized transparent output participates,
independently of whether it is inserted into the spendable index. -/
def sourceContributions (transaction : Transaction) (previous : List Output) : Contributions :=
  ⟨⟨(previous.map Output.value).sum, (transaction.outputs.map Output.value).sum⟩,
    ⟨(transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum,
      (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum⟩,
    Flow.ofBalance transaction.saplingBalance,
    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard),
    Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)⟩

/-- Field-level, independently inspectable meaning of `sourceContributions`. -/
structure SourceTransactionContributions (transaction : Transaction) (previous : List Output)
    (flows : Contributions) : Prop where
  transparent : flows.transparent =
    { release := (previous.map Output.value).sum, deposit := (transaction.outputs.map Output.value).sum }
  sprout : flows.sprout =
    { release := (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum,
      deposit := (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum }
  sapling : flows.sapling = Flow.ofBalance transaction.saplingBalance
  orchard : flows.orchard = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.orchard)
  ironwood : flows.ironwood = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance transaction.ironwood)

/-- The readback is definitionally tied to all five source projections. -/
theorem sourceContributions_sound {transaction : Transaction} {previous : List Output} :
    SourceTransactionContributions transaction previous (sourceContributions transaction previous) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The exact checked operands and intermediate stages of ordinary
conservation.  It intentionally has the same truth conditions as
`SourceConservation`, while making the retained schedule explicit. -/
def SourceCheckedSchedule (consensus : Consensus) (transparentInputs : Int)
    (transaction : Transaction) (fee : Int) : Prop :=
  ∃ shieldedIn valueIn valueOut,
    sourceShieldedIn consensus transaction = some shieldedIn ∧
      sourceCheckedAdd consensus transparentInputs shieldedIn = some valueIn ∧
        sourceValueOut consensus transaction = some valueOut ∧
          valueOut ≤ valueIn ∧ fee = valueIn - valueOut ∧ SourceMoney consensus fee

theorem sourceCheckedSchedule_iff (consensus : Consensus) (transparentInputs : Int)
    (transaction : Transaction) (fee : Int) :
    SourceCheckedSchedule consensus transparentInputs transaction fee ↔
      SourceConservation consensus transparentInputs transaction fee := by
  rfl

/-- One occurrence in an ordinary fold, indexed by its exact before/after
folds.  The constructor retains resolution, output insertion, checked stages,
and gross contribution readback rather than only a net equation. -/
inductive SourceOrdinaryEffect (state : State) (height : Nat) :
    Fold → Transaction → List Output → Contributions → Int → Fold → Prop where
  | make {before after : Fold} {transaction : Transaction} {spent : UtxoTable}
      {previous : List Output} {transparentInputs : Int} {spentCoinbase : Bool} {fee added : Int}
      {flows : Contributions} :
      SourceOrdinaryStep state height transaction before after →
      SourceResolvedInputs state.profile.consensus height before.utxos transaction.inputs spent previous
        transparentInputs spentCoinbase →
      SourceCheckedSchedule state.profile.consensus transparentInputs transaction fee →
      SourceOutputInsertion transaction height false 0 spent 0 transaction.outputs after.utxos added →
      after.contextsRev = previous :: before.contextsRev →
      after.fees = before.fees + fee →
      after.transparentValueDelta = before.transparentValueDelta + (added - transparentInputs) →
      SourceTransactionContributions transaction previous flows →
      SourceOrdinaryEffect state height before transaction previous flows fee after

/-- An occurrence-preserving ordinary suffix.  The contribution and fee lists
are indexed by the same transaction list, so multiplicity and order remain
observable. -/
inductive SourceOrdinaryEffects (state : State) (height : Nat) :
    Fold → List Transaction → List Contributions → List Int → Fold → Prop where
  | empty (fold : Fold) : SourceOrdinaryEffects state height fold [] [] [] fold
  | append {before middle after : Fold} {transaction : Transaction} {transactions : List Transaction}
      {previous : List Output} {flows : Contributions} {contributions : List Contributions}
      {fee : Int} {fees : List Int} :
      SourceOrdinaryEffect state height before transaction previous flows fee middle →
      SourceOrdinaryEffects state height middle transactions contributions fees after →
      SourceOrdinaryEffects state height before (transaction :: transactions) (flows :: contributions)
        (fee :: fees) after

/-- C3's source-bound account of the coinbase prefix and the exact ordinary
suffix.  Deferred funding and the reserve deliberately remain block-bound
outside `contributions`. -/
structure SourcePreparedComposition (state : State) (block : Block) (prepared : Prepared) : Prop where
  source : SourcePreparedFold state block prepared
  ordered : ∃ (coinbase : Transaction) (ordinary : List Transaction) (coinbaseTable : UtxoTable)
    (coinbaseAmount : Int) (coinbaseOrchardNullifiers coinbaseIronwoodNullifiers : HashSet)
    (start folded : Fold) (contributions : List Contributions) (fees : List Int),
    block.transactions = coinbase :: ordinary ∧
      SourceOutputInsertion coinbase (state.height + 1) true 0 state.utxos 0
        coinbase.outputs coinbaseTable coinbaseAmount ∧
        start = sourceCoinbaseFold state coinbase coinbaseTable coinbaseAmount
          coinbaseOrchardNullifiers coinbaseIronwoodNullifiers ∧
          SourceBlockPoolPrefix state.profile (state.height + 1) start ∧
            SourceOrdinaryEffects state (state.height + 1) start ordinary contributions fees folded ∧
              prepared.candidateUtxos = folded.utxos ∧
                prepared.candidateSproutNullifiers = folded.sproutNullifiers ∧
                  prepared.candidateSaplingNullifiers = folded.saplingNullifiers ∧
                    prepared.candidateOrchardNullifiers = folded.orchardNullifiers ∧
                      prepared.candidateIronwoodNullifiers = folded.ironwoodNullifiers ∧
                        prepared.scriptContexts = folded.contextsRev.reverse ∧
                          prepared.feeTotal = folded.fees ∧
                            prepared.sproutDelta = folded.sproutValueDelta ∧
                              prepared.saplingDelta = folded.saplingValueDelta ∧
                                prepared.orchardDelta = folded.orchardValueDelta ∧
                                  prepared.ironwoodDelta = folded.ironwoodValueDelta ∧
                                    prepared.transparentDelta = folded.transparentValueDelta ∧
                                      prepared.sproutCommitments =
                                        (semanticAllJoinSplits block.transactions).length * 2 ∧
                                        prepared.saplingCommitments =
                                          (block.transactions.map fun tx => tx.saplingCommitments.length).sum ∧
                                          prepared.orchardCommitments =
                                            (block.transactions.map fun tx =>
                                              Zcash.Pools.Orchard.Historical.actionCount tx.orchard).sum ∧
                                            prepared.ironwoodCommitments =
                                              (block.transactions.map fun tx =>
                                                Zcash.Pools.Orchard.Historical.actionCount tx.ironwood).sum

end Zcash.Validation.Historical.PoolEffects
