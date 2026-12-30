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
  have source := (history.edgeSource edgeMem).1
  have installed := source.installed_fold (history.edgeBeforeInvariant edgeMem)
  have read : opened.map Witness.hiddenDelta =
      edge.sproutSites.map (fun x => x.description.fields.vpubOld - x.description.fields.vpubNew) := by
    apply List.ext_getElem (by simpa only [List.length_map] using size)
    intro i inside h
    have bound : i < edge.sproutSites.length := by simpa only [List.length_map] using h
    obtain ⟨a, _, same, found⟩ := selected i edge.sproutSites[i] (List.getElem?_eq_getElem bound)
    obtain ⟨_, value⟩ := List.getElem?_eq_some_iff.mp found
    simpa only [List.getElem_map, value, same] using (a.effects history).hiddenDelta
  obtain ⟨_, model, _⟩ := source.construction
  have triples := congrArg (fun js : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) =>
    (js.map fun j => j.2.2.vpubOld - j.2.2.vpubNew).sum) model.triples
  have summed := block_sum 0 edge.result.commitments.projection.block.transactions
  rw [source.prepared.binding.2.1, semanticAllJoinSplits] at triples
  simp only [List.map_map, Function.comp_def, SproutSource.Occurrence.triple] at triples
  change (edge.sproutSites.map (fun x => x.description.fields.vpubOld - x.description.fields.vpubNew)).sum =
    ((semanticAllJoinSplits.go 0 edge.result.commitments.projection.block.transactions).map
      fun j => j.2.2.vpubOld - j.2.2.vpubNew).sum at triples
  change edge.result.after.sprout.valueBalance = _
  rw [installed.balance, read, triples, summed]

end Zcash.Chain.Historical.Monetary
