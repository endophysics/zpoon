module

public import Zcash.Chain.Historical.SproutLifecycle.Trace

@[expose] public section

namespace Zcash.Chain.Historical.SproutLifecycle

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open SproutConstruction
open SproutSource (Occurrence)

/-- The expected tag index is the ordinal of the physical JoinSplit row in
its original block manifest, even when the local tree skips global outputs. -/
theorem planInput_at {α scope result} (source : PlanSource scope result)
    {retained : TreeState → List α → Prop} (pair : Nat → Occurrence → List α)
    (lookup : ∀ (key : Hash32) state, scope.prepared.before.sprout.anchors[key]? = some state →
      ∃ tags, retained state tags)
    {index : Nat} {row : TraceRow} (indexed : result.rows[index]? = some row) :
    ∃ tags, TraceInput scope.prepared.before.sprout retained pair result.rows index row tags :=
  traceInput_at source.trace pair lookup indexed

private theorem zipIdx_order {α : Type} (items : List α) :
    (items.zipIdx).Pairwise (fun left right => left.2 < right.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj earlier
  simpa only [List.getElem_zipIdx, Nat.zero_add] using earlier

private theorem orderedSource_order (view : Zcash.Block.Supported.View) :
    (SproutSource.orderedSource view).Pairwise (fun left right =>
      left.txIndex < right.txIndex ∨ left.txIndex = right.txIndex ∧ left.joinSplitIndex < right.joinSplitIndex) := by
  rw [SproutSource.orderedSource, List.pairwise_flatMap]
  constructor
  · intro tx _
    rw [List.pairwise_map]
    exact (zipIdx_order (SproutSource.descriptions tx.1)).imp (fun h => Or.inr ⟨rfl, h⟩)
  · apply (zipIdx_order view.transactions).imp
    intro lhs rhs earlier left inLeft right inRight
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inLeft
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inRight
    exact Or.inl earlier

/-- Strict precedence in the physical block manifest specializes to strict
JoinSplit precedence inside a single transaction. -/
theorem planEarlierSameTx {scope result} (source : PlanSource scope result)
    {i j : Nat} {producer consumer : TraceRow}
    (atProducer : result.rows[i]? = some producer) (atConsumer : result.rows[j]? = some consumer)
    (earlier : i < j) (same : producer.source.txIndex = consumer.source.txIndex) :
    producer.source.joinSplitIndex < consumer.source.joinSplitIndex := by
  have p := source.source_at atProducer
  have c := source.source_at atConsumer
  rw [SproutSource.fromOriginal_ordered] at p c
  obtain ⟨hi, sourceI⟩ := List.getElem?_eq_some_iff.mp p
  obtain ⟨hj, sourceJ⟩ := List.getElem?_eq_some_iff.mp c
  have ordered := List.pairwise_iff_getElem.mp (orderedSource_order scope.commitments.projection.view)
    i j hi hj earlier
  rw [sourceI, sourceJ] at ordered
  exact (ordered.resolve_left (by simp [same])).2

end Zcash.Chain.Historical.SproutLifecycle
