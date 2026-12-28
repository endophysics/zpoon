module

public import Zcash.Chain.Historical.SaplingAuthorityProofs
public import Zcash.Chain.Historical.SaplingLifecycle.Nullifier

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance.SaplingRepeat

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical
open CheckedHistory (AcceptedOccurrence)
open SaplingHistory (nullifiers spends inventory)
open MixedBlockValidation (Accepted)

/-- Source indices within one particular accepted block list. These are not
transaction IDs, block heights, anchor cuts or old note positions. -/
structure Coordinate where
  block : Nat
  transaction : Nat
  spend : Nat
  deriving DecidableEq

def Insertion (blocks : List AcceptedOccurrence) (coordinate : Coordinate) (spend : Zcash.Pools.Sapling.Spend) : Prop :=
  ∃ block tx, blocks[coordinate.block]? = some block ∧
    block.block.transactions[coordinate.transaction]? = some tx ∧ tx.saplingSpends[coordinate.spend]? = some spend

/-- The current block's transaction and Spend indices are represented in the
very same occurrence list as all prior insertions. -/
theorem Insertion.next {blocks : List AcceptedOccurrence} {before : State} {raw : ByteArray}
    {result : Accepted} {ordinal index : Nat} {tx : Transaction} {spend : Zcash.Pools.Sapling.Spend}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingSpends[index]? = some spend) :
    Insertion (blocks ++ [saplingRecord before raw result]) ⟨blocks.length, ordinal, index⟩ spend :=
  ⟨saplingRecord before raw result, tx, by simp, atTx, selected⟩

/-- Extending an accepted prefix preserves the same source coordinates. -/
theorem Insertion.append {blocks more : List AcceptedOccurrence} {a : Coordinate} {spend : Zcash.Pools.Sapling.Spend}
    (selected : Insertion blocks a spend) : Insertion (blocks ++ more) a spend := by
  obtain ⟨block, tx, atBlock, atTx, atSpend⟩ := selected
  exact ⟨block, tx, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atBlock).1], atTx, atSpend⟩

private theorem sameGroup {rows : List α} {f : α → List β} {i j : Nat} {x y : α} {key : β}
    (unique : (rows.flatMap f).Nodup) (atX : rows[i]? = some x) (atY : rows[j]? = some y)
    (first : key ∈ f x) (second : key ∈ f y) : i = j ∧ (f x).Nodup := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp atX
  obtain ⟨hj, hy⟩ := List.getElem?_eq_some_iff.mp atY
  have p := List.pairwise_flatMap.mp (show (rows.flatMap f).Pairwise (· ≠ ·) from unique)
  refine ⟨?_, p.1 x (List.mem_of_getElem? atX)⟩
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have apart := p.2.rel_getElem_of_lt hi hj lt
    rw [hx, hy] at apart
    exact (apart key first key second rfl).elim
  · exact eq
  · have apart := p.2.rel_getElem_of_lt hj hi gt
    rw [hy, hx] at apart
    exact (apart key second key first rfl).elim

private def transactionKeys (tx : Transaction) : List Hash32 :=
  tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier

private def blockKeys (b : AcceptedOccurrence) : List Hash32 :=
  b.block.transactions.flatMap transactionKeys

/-- `Inventory.unique` excludes repetition by source occurrence even when the
two Spends are in the same transaction. No distinct-payload premise is used. -/
theorem sameInsertion {blocks state a b first second} (inv : SaplingHistory.Inventory blocks state)
    (atA : Insertion blocks a first) (atB : Insertion blocks b second)
    (same : first.nullifier = second.nullifier) : a = b := by
  obtain ⟨blockA, txA, aBlock, aTx, aSpend⟩ := atA
  obtain ⟨blockB, txB, bBlock, bTx, bSpend⟩ := atB
  have unique := inv.unique
  simp only [nullifiers, spends, List.map_flatMap] at unique
  change (blocks.flatMap blockKeys).Nodup at unique
  have txKeyA : first.nullifier ∈ transactionKeys txA := List.mem_map_of_mem (List.mem_of_getElem? aSpend)
  have txKeyB : first.nullifier ∈ transactionKeys txB := same.symm ▸
    List.mem_map_of_mem (List.mem_of_getElem? bSpend)
  have blockKeyA : first.nullifier ∈ blockKeys blockA :=
    List.mem_flatMap.mpr ⟨txA, List.mem_of_getElem? aTx, txKeyA⟩
  have blockKeyB : first.nullifier ∈ blockKeys blockB :=
    List.mem_flatMap.mpr ⟨txB, List.mem_of_getElem? bTx, txKeyB⟩
  obtain ⟨blockIndex, blockUnique⟩ := sameGroup unique aBlock bBlock blockKeyA blockKeyB
  rw [blockIndex] at aBlock
  cases Option.some.inj (aBlock.symm.trans bBlock)
  obtain ⟨txIndex, txUnique⟩ := sameGroup blockUnique aTx bTx txKeyA txKeyB
  rw [txIndex] at aTx
  cases Option.some.inj (aTx.symm.trans bTx)
  have left : (transactionKeys txA)[a.spend]? = some first.nullifier := by
    simp only [transactionKeys, List.getElem?_map, aSpend, Option.map_some]
  have right : (transactionKeys txA)[b.spend]? = some first.nullifier := by
    simp only [transactionKeys, List.getElem?_map, bSpend, Option.map_some, ← same]
  have spendIndex := (txUnique.getElem?_inj (List.getElem?_eq_some_iff.mp left).1).mp (left.trans right.symm)
  cases a; cases b
  cases blockIndex; cases txIndex; cases spendIndex
  rfl

/-- Scope the exclusion to the accepted history whose exact current
inventory is used, not to an older anchor or another branch. -/
theorem excludesRepeat {blocks state a b first second} {w v : SpendWitness}
    (inv : SaplingHistory.Inventory blocks state)
    (atA : Insertion blocks a first) (atB : Insertion blocks b second)
    (distinct : a ≠ b) (nfA : first.nullifier = (Concrete.derive w).nullifier)
    (nfB : second.nullifier = (Concrete.derive v).nullifier) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage v := fun equal =>
  distinct (sameInsertion inv atA atB (nfA.trans ((SaplingNullifier.repeatPreimage equal).trans nfB.symm)))

/-- In particular, selection from a currently accepted block and its prior
prefix supplies this inventory with no assumptions about private witnesses. -/
theorem excludesRepeatInStep {sha hash p blocks before raw time result a b first second} {w v : SpendWitness}
    (history : FixedSaplingHistory sha hash p blocks before)
    (observed : FixedSaplingStep sha hash p before raw time result)
    (atA : Insertion (blocks ++ [saplingRecord before raw result]) a first)
    (atB : Insertion (blocks ++ [saplingRecord before raw result]) b second)
    (distinct : a ≠ b) (nfA : first.nullifier = (Concrete.derive w).nullifier)
    (nfB : second.nullifier = (Concrete.derive v).nullifier) :
    SaplingNullifier.preimage w ≠ SaplingNullifier.preimage v :=
  excludesRepeat (inventory (history.step observed).mixed.sourceShieldedHistory) atA atB distinct nfA nfB

/-- A stronger exclusion for two openings paired with the same creator at
its exact note position. The encoded nullifier-key premise is independent. -/
theorem excludesSameNote {blocks state a b first second} {w v : SpendWitness}
    {creator : OutputWitness} {position : Nat}
    (inv : SaplingHistory.Inventory blocks state)
    (atA : Insertion blocks a first) (atB : Insertion blocks b second)
    (distinct : a ≠ b) (nfA : first.nullifier = (Concrete.derive w).nullifier)
    (nfB : second.nullifier = (Concrete.derive v).nullifier)
    (openingA : SaplingOpening.Agrees creator w) (openingB : SaplingOpening.Agrees creator v)
    (posA : w.path.position.toNat = position) (posB : v.path.position.toNat = position)
    (keys : SaplingNullifier.KeyConsistent w v) : False :=
  excludesRepeat inv atA atB distinct nfA nfB (SaplingNullifier.sameNotePreimage openingA openingB posA posB keys)

/-- Read the computed nullifier back at the actual insertion cut. The
preceding transactions and the current Spend prefix are included, even if
its anchor was registered much earlier. -/
theorem currentFresh {sha hash blocks before raw time result ordinal index tx transaction spend
    source receipt plan inputs proof signature} {w : SpendWitness}
    (atSpend : ConcreteSpendAt sha hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (meaning : SpendMeaning Coordinates.group Concrete.primitives inputs w) :
    (Concrete.derive w).nullifier ∉ nullifiers blocks ++
      (result.commitments.projection.block.transactions.take ordinal).flatMap
        (fun t => t.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) ++
      (tx.saplingSpends.take index).map Zcash.Pools.Sapling.Spend.nullifier ∧
    result.after.sapling.nullifiers[(Concrete.derive w).nullifier]? = some (Concrete.derive w).nullifier := by
  have nf := atSpend.nullifier.symm.trans (Concrete.spendEquations meaning).nullifier
  obtain ⟨_, _, _, cut, exactCut, absent, installed⟩ := atSpend.state
  rw [← nf]
  exact ⟨(exactCut.absent_iff spend.nullifier).mp absent, installed⟩

end Zcash.Validation.Historical.UtxoProvenance.SaplingRepeat
