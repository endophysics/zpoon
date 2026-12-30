module

public import Zcash.Chain.Historical.Monetary.Action
public import Zcash.Chain.Historical.Monetary.Sapling

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement (OrderedActions)
open Zcash.Pools.Orchard.Historical (Action)
open ShieldedEvents
open ActionAuthorization (Pool)
open UtxoProvenance (prepared_sapling_delta)

/-- Read the installed values by the same namespace as the note occurrence. -/
def ShieldedPool.balance : ShieldedPool → State → Int
  | .sapling, s => s.sapling.valueBalance
  | .orchard, s => s.orchard.valueBalance
  | .ironwood, s => s.ironwood.valueBalance

def PoolValues.empty : PoolValues := ⟨[], []⟩

def actionKeys (pool : Pool) (f : Action → Hash32) (tx : Transaction) : List Hash32 :=
  (pool.projected tx).elim [] (fun b => b.actions.map f)

def PoolInputKeys : ShieldedPool → Transaction → List Hash32
  | .sapling, tx => tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier
  | .orchard, tx => actionKeys .orchard Action.nullifier tx
  | .ironwood, tx => actionKeys .ironwood Action.nullifier tx

def PoolOutputKeys : ShieldedPool → Transaction → List Hash32
  | .sapling, tx => tx.saplingCommitments
  | .orchard, tx => actionKeys .orchard Action.commitment tx
  | .ironwood, tx => actionKeys .ironwood Action.commitment tx

def PoolNetValue : ShieldedPool → Transaction → Int
  | .sapling, tx => tx.saplingBalance
  | .orchard, tx => Lifecycle.publicNet .orchard tx
  | .ironwood, tx => Lifecycle.publicNet .ironwood tx

/-- A fixed sequence of weights for each transaction ordinal, not a choice
of a new witness for each consumer. This function is restricted to the
original transaction list when taking totals. -/
def rowsFrom (atOrdinal : Nat → PoolValues) (start : Nat) : List Transaction → List PoolValues
  | [] => []
  | _ :: rest => atOrdinal start :: rowsFrom atOrdinal (start + 1) rest

theorem rowsFrom_ordered {atOrdinal : Nat → PoolValues} {start : Nat} {txs : List Transaction}
    {pool : ShieldedPool}
    (read : ∀ i tx, txs[i]? = some tx →
      (atOrdinal (start + i)).Readback (PoolInputKeys pool tx) (PoolOutputKeys pool tx) (PoolNetValue pool tx)) :
    OrderedActions (fun tx row => row.Readback (PoolInputKeys pool tx) (PoolOutputKeys pool tx) (PoolNetValue pool tx))
      txs (rowsFrom atOrdinal start txs) := by
  induction txs generalizing start with
  | nil => exact .nil
  | cons tx rest ih =>
    refine .cons (by simpa using read 0 tx rfl) (ih ?_)
    intro i next selected
    simpa only [show start + 1 + i = start + (i + 1) by omega] using read (i + 1) next selected

/-- Readback is computed over every original transaction in block order,
including absent bundles and coinbase. -/
theorem blockValues_readback {atOrdinal : Nat → PoolValues} {e : Branch.Edge} {pool : ShieldedPool}
    (read : ∀ i tx, e.result.commitments.projection.block.transactions[i]? = some tx →
      (atOrdinal i).Readback (PoolInputKeys pool tx) (PoolOutputKeys pool tx) (PoolNetValue pool tx)) :
    (PoolValues.concat (rowsFrom atOrdinal 0 e.result.commitments.projection.block.transactions)).Readback
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool))
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool))
      (e.result.commitments.projection.block.transactions.map (PoolNetValue pool)).sum :=
  PoolValues.concat_readback (rowsFrom_ordered (start := 0) (by simpa using read))

theorem emptySaplingValues {consensus era height time tx}
    (admission : SourceTransaction consensus era height time tx) (empty : semanticHasSaplingBundle tx = false) :
    PoolValues.empty.Readback (PoolInputKeys .sapling tx) (PoolOutputKeys .sapling tx) (PoolNetValue .sapling tx) := by
  have none : tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
    simpa [semanticHasSaplingBundle] using empty
  have balance := admission.2.2.2.2.1.2.2
  exact ⟨by simp [PoolValues.empty, PoolInputKeys, none.1], by simp [PoolValues.empty, PoolOutputKeys, none.2],
    by simpa [PoolNetValue, PoolValues.empty, PoolValues.net, PoolValues.spendValue, PoolValues.outputValue,
      none.1, none.2] using balance⟩

theorem emptyActionValues (pool : Pool) {tx : Transaction} (empty : pool.projected tx = none) :
    PoolValues.empty.Readback (PoolInputKeys (actionPool pool) tx) (PoolOutputKeys (actionPool pool) tx)
      (PoolNetValue (actionPool pool) tx) := by
  cases pool <;>
    simpa [PoolValues.empty, PoolInputKeys, PoolOutputKeys, PoolNetValue, actionPool, actionKeys, Lifecycle.publicNet,
      Zcash.Pools.Orchard.Historical.balance, empty, PoolValues.net, PoolValues.spendValue, PoolValues.outputValue]
      using (show PoolValues.empty.Readback [] [] 0 from ⟨rfl, rfl, rfl⟩)

/-- New positions are allocated from the actual parent's current leaf counts.
Neither the caller nor an extractor supplies an accounting position. -/
def ShieldedPool.leafCount : ShieldedPool → State → Nat
  | .sapling, s => s.sapling.current.leafCount
  | .orchard, s => s.orchard.current.leafCount
  | .ironwood, s => s.ironwood.current.leafCount

def Batch.append (a b : Batch) : Batch := ⟨a.spends ++ b.spends, a.creations ++ b.creations⟩

/-- Pool namespaces are kept separate; within each pool the original order
is retained. Independent notes with equal encodings are never deduplicated. -/
def openedBatch (e : Branch.Edge) (rows : ShieldedPool → PoolValues)
    (origins : ShieldedPool → Hash32 → Option Occurrence) : Batch :=
  let collect := fun pool => (rows pool).batch pool e.result.commitments.projection.block.hash
    (pool.leafCount e.before) (origins pool)
  (collect .sapling).append ((collect .orchard).append (collect .ironwood))

private theorem spend_batch_sum (rows : List (Hash32 × Nat)) (pool q : ShieldedPool)
    (origin : Hash32 → Option Occurrence) :
    ((rows.map (fun x => (⟨pool, x.1, x.2, if x.2 = 0 then none else origin x.1⟩ : Spend).amount q)).sum : Int) =
      if pool = q then (rows.map fun x => (x.2 : Int)).sum else 0 := by
  induction rows with
  | nil => simp
  | cons x xs ih => by_cases same : pool = q <;> simp [same, Spend.amount, Function.comp_def]

private theorem creation_batch_sum (rows : List (Hash32 × Nat)) (pool q : ShieldedPool)
    (creator : Hash32) (start : Nat) :
    ((((rows.mapIdx fun i x => (⟨⟨pool, creator, start + i⟩, x.1, x.2⟩ : Note)).map (Note.amount q)).sum : Nat) : Int) =
      if pool = q then (rows.map fun x => (x.2 : Int)).sum else 0 := by
  induction rows generalizing start with
  | nil => simp
  | cons x xs ih =>
    have shift : (fun i (x : Hash32 × Nat) => (⟨⟨pool, creator, start + (i + 1)⟩, x.1, x.2⟩ : Note)) =
        fun i x => ⟨⟨pool, creator, (start + 1) + i⟩, x.1, x.2⟩ := by
      funext i x; congr 2; omega
    simp only [List.mapIdx_cons, Nat.add_zero, shift, List.map_cons, List.sum_cons, Int.natCast_add, ih]
    by_cases same : pool = q <;> simp [Note.amount, same]

theorem openedBatch_delta (e : Branch.Edge) (rows : ShieldedPool → PoolValues)
    (origins : ShieldedPool → Hash32 → Option Occurrence) (pool : ShieldedPool) :
    (openedBatch e rows origins).delta pool = -(rows pool).net := by
  unfold openedBatch Batch.append Batch.delta PoolValues.batch
  simp only [List.map_append, List.sum_append, Int.natCast_add, List.map_map, Function.comp_def]
  simp only [spend_batch_sum, creation_batch_sum]
  cases pool <;> simp [PoolValues.net, PoolValues.outputValue, PoolValues.spendValue]

/-- These equalities concern actual installed values; the inventory recurrence
will follow separately by consuming previously unconsumed occurrences. -/
structure ShieldedReadback (e : Branch.Edge) (batch : Batch) : Prop where
  saplingDelta : e.after.sapling.valueBalance = e.before.sapling.valueBalance + batch.delta .sapling
  orchardDelta : e.after.orchard.valueBalance = e.before.orchard.valueBalance + batch.delta .orchard
  ironwoodDelta : e.after.ironwood.valueBalance = e.before.ironwood.valueBalance + batch.delta .ironwood

theorem ShieldedReadback.balance {e : Branch.Edge} {batch : Batch} (h : ShieldedReadback e batch)
    (pool : ShieldedPool) : pool.balance e.after = pool.balance e.before + batch.delta pool := by
  cases pool
  · exact h.saplingDelta
  · exact h.orchardDelta
  · exact h.ironwoodDelta

/-- Derive the exact three hidden inventory increments from the independent
prepared fold and its actual installation, regardless of validation route. -/
theorem installedShieldedReadback {e : Branch.Edge} {rows : ShieldedPool → PoolValues} {origins}
    (era : ActionEra e.result.prepared) (bound : e.result.prepared.before = e.before)
    (fold : SourcePreparedFold e.before e.result.commitments.projection.block e.result.prepared)
    (installed : SourceCompletionRules e.result.prepared e.result.completion e.after)
    (weights : ∀ pool, (rows pool).Readback
      (e.result.commitments.projection.block.transactions.flatMap (PoolInputKeys pool))
      (e.result.commitments.projection.block.transactions.flatMap (PoolOutputKeys pool))
      (e.result.commitments.projection.block.transactions.map (PoolNetValue pool)).sum) :
    ShieldedReadback e (openedBatch e rows origins) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, orchard, _, _, _, _, _, ironwood, _, _, _⟩ := installed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sapling, _⟩ := effects
  obtain ⟨orchardDelta, ironwoodDelta⟩ := ActionAuthorization.prepared_modern_deltas fold
  have saplingDelta := prepared_sapling_delta fold
  have so := (weights .sapling).balance_eq
  have oo := (weights .orchard).balance_eq
  have io := (weights .ironwood).balance_eq
  change (e.result.commitments.projection.block.transactions.map Transaction.saplingBalance).sum = _ at so
  change (e.result.commitments.projection.block.transactions.map fun tx =>
    Zcash.Pools.Orchard.Historical.balance tx.orchard).sum = _ at oo
  change (e.result.commitments.projection.block.transactions.map fun tx =>
    Zcash.Pools.Orchard.Historical.balance tx.ironwood).sum = _ at io
  refine ⟨?_, ?_, ?_⟩
  · rwa [openedBatch_delta, ← so, ← saplingDelta, ← bound]
  · rw [openedBatch_delta, ← oo, ← orchardDelta, ← bound]
    have active : e.result.prepared.era.hasOrchard = true := by
      rcases era with h | h <;> simp [h, Era.hasOrchard]
    simp only [SourceOrchardEffects, active, ite_true] at orchard
    exact orchard.2.2.2.2.2.2
  · rw [openedBatch_delta, ← io, ← ironwoodDelta, ← bound]
    have active : e.result.prepared.era.hasIronwood = true := by
      rcases era with h | h <;> simp [h, Era.hasIronwood]
    simp only [SourceIronwoodEffects, active, ite_true] at ironwood
    exact ironwood.2.2.2.2.2.2

end Zcash.Chain.Historical.Monetary
