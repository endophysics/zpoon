module

public import Zcash.Chain.Historical.Monetary.Sprout
public import Zcash.Chain.Historical.SproutLifecycle.Effects

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement
open MixedBlockValidation

private theorem delta_sum (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (splits.map fun j => j.vpubOld - j.vpubNew).sum =
      (splits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum - (splits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum := by
  induction splits with
  | nil => rfl
  | cons j rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem transaction_sum (ordinal start : Nat) (splits : List Zcash.Pools.Sprout.JoinSplit) :
    ((semanticAllJoinSplits.forTransaction ordinal start splits).map fun j => j.2.2.vpubOld - j.2.2.vpubNew).sum =
      (splits.map fun j => j.vpubOld - j.vpubNew).sum := by
  induction splits generalizing start with
  | nil => rfl
  | cons j rest ih => simp [semanticAllJoinSplits.forTransaction, ih]

private theorem block_sum (start : Nat) (txs : List Transaction) :
    ((semanticAllJoinSplits.go start txs).map fun j => j.2.2.vpubOld - j.2.2.vpubNew).sum =
      (txs.map fun tx => (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
        (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum).sum := by
  induction txs generalizing start with
  | nil => rfl
  | cons tx rest ih =>
    simp [semanticAllJoinSplits.go, List.map_append, List.sum_append, transaction_sum, delta_sum, ih]

private theorem no_semantic_rows {txs : List Transaction}
    (empty : ∀ tx ∈ txs, tx.joinSplits = []) (start : Nat) :
    semanticAllJoinSplits.go start txs = [] := by
  induction txs generalizing start with
  | nil => rfl
  | cons tx rest ih =>
    rw [semanticAllJoinSplits.go, empty tx List.mem_cons_self]
    exact ih (fun item mem => empty item (List.mem_cons_of_mem _ mem)) (start + 1)

/-- The freeze constrains original bytes, not just the signed net. The
semantic and physical manifests are both empty on this actual edge. -/
theorem SproutFrozen.noSites {p : Branch.Interpreters} {script : ScriptLocal.Profile}
    {path : Branch.Path} {edge : Branch.Edge}
    (empty : SproutFrozen edge.result.commitments.projection.block)
    (history : Branch.SproutHistory p script path) (member : edge ∈ path.records) :
    edge.sproutSites = [] := by
  have source := (history.edgeSource member).1
  obtain ⟨_, plan, _⟩ := source.construction
  have triples := plan.triples
  change edge.sproutSites.map SproutSource.Occurrence.triple =
    semanticAllJoinSplits edge.result.prepared.block.transactions at triples
  have block : edge.result.prepared.block = edge.result.commitments.projection.block := source.prepared.binding.2.1
  rw [block, semanticAllJoinSplits, no_semantic_rows empty] at triples
  exact List.length_eq_zero_iff.mp (by simpa using congrArg List.length triples)

/-- The installed balance counts each original JoinSplit exactly once in its
source order, with the signed public values checked during preparation. -/
theorem installedSproutDelta {p : Branch.Interpreters} {script : ScriptLocal.Profile}
    {path : Branch.Path} {edge : Branch.Edge}
    (history : Branch.SproutHistory p script path) (member : edge ∈ path.records) :
    edge.after.sprout.valueBalance - edge.before.sprout.valueBalance =
      (edge.sproutSites.map (fun x => x.description.fields.vpubOld - x.description.fields.vpubNew)).sum := by
  have source := (history.edgeSource member).1
  have installed := history.edgeFold member
  obtain ⟨_, plan, _⟩ := source.construction
  have triples := congrArg (fun js : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) =>
    (js.map fun j => j.2.2.vpubOld - j.2.2.vpubNew).sum) plan.triples
  change ((edge.sproutSites.map SproutSource.Occurrence.triple).map
      (fun j => j.2.2.vpubOld - j.2.2.vpubNew)).sum = _ at triples
  simp only [List.map_map, Function.comp_def, SproutSource.Occurrence.triple] at triples
  change _ = ((semanticAllJoinSplits edge.result.prepared.block.transactions).map
    (fun j => j.2.2.vpubOld - j.2.2.vpubNew)).sum at triples
  have block : edge.result.prepared.block = edge.result.commitments.projection.block := source.prepared.binding.2.1
  rw [block, semanticAllJoinSplits, block_sum] at triples
  have balance := installed.balance
  change edge.after.sprout.valueBalance = _ at balance
  rw [← triples] at balance
  omega

/-- Outside the frozen scope, a block's Sprout coordinate still has a
conditional hidden delta. The list consists of every original JoinSplit's
one chosen assignment; supplying proof-system/setup extraction remains a
caller burden even in NU6.3, and no PHGR knowledge result is asserted. This
is not an inventory theorem for legacy Sprout ancestry. -/
theorem sproutOpenedDelta {p : Branch.Interpreters} {script : ScriptLocal.Profile} {path : Branch.Path}
    {edge : Branch.Edge} {blockIndex : Nat} {native circuit sha512} {opened : List Witness}
    (history : Branch.SproutHistory p script path) (edgeAt : path.records.reverse[blockIndex]? = some edge)
    (size : opened.length = edge.sproutSites.length)
    (selected : ∀ i site, edge.sproutSites[i]? = some site →
      ∃ a : Branch.SproutAssignment native circuit sha512 p.blake path blockIndex i,
        a.call.edge = edge ∧ a.call.row.site = site ∧ opened[i]? = some a.witness) :
    edge.after.sprout.valueBalance = edge.before.sprout.valueBalance + (opened.map Witness.hiddenDelta).sum := by
  have edgeMem := List.mem_reverse.mp (List.mem_of_getElem? edgeAt)
  have read : opened.map Witness.hiddenDelta =
      edge.sproutSites.map (fun x => x.description.fields.vpubOld - x.description.fields.vpubNew) := by
    apply List.ext_getElem (by simpa only [List.length_map] using size)
    intro i inside h
    have bound : i < edge.sproutSites.length := by simpa only [List.length_map] using h
    obtain ⟨a, _, same, found⟩ := selected i edge.sproutSites[i] (List.getElem?_eq_getElem bound)
    obtain ⟨_, value⟩ := List.getElem?_eq_some_iff.mp found
    simpa only [List.getElem_map, value, same] using (a.effects history).hiddenDelta
  have installed := installedSproutDelta history edgeMem
  rw [read]
  omega

end Zcash.Chain.Historical.Monetary
