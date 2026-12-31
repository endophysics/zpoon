module

import Zcash.Chain.Historical.Monetary.SproutInventory

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement Zcash.Validation.Historical

private def exampleSite (tx row : Nat) : SproutSource.Occurrence :=
  ⟨tx, row, .phgr ⟨⟨row * 1802, (row + 1) * 1802⟩, 0, 0, 0,
    (0, 0), (1, 1), 0, 0, (0, 0)⟩⟩

private def note (amount : UInt64) : Note := ⟨0, amount, 0, 0⟩
private def dummy (serial : Hash32) : Input := ⟨serial, note 0, none⟩

/-- The accounting model (not a proof-system execution). Both outputs have
identical commitment bytes and the same value; removing the first cannot
remove the second. The next installed outputs include zero-valued change. -/
example (edge : Edge) :
    let first : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 0, note 7⟩
    let second : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 1, note 7⟩
    let change : SproutHolding := ⟨edge.outputTag 1 (exampleSite 0 1) 0, note 3⟩
    let zero : SproutHolding := ⟨edge.outputTag 1 (exampleSite 0 1) 1, note 0⟩
    let old : Slot → Input := fun s => if s = 0 then ⟨13, note 7, some first.origin⟩ else dummy 29
    first.origin.commitment = second.origin.commitment ∧
      Update (fun s => if s = 0 then dummy 31 else dummy 37) first second [] [first, second] ∧
      Update old change zero [first, second] [second, change, zero] ∧
      value [second, change, zero] = 10 ∧ (old 1).nullifier = 29 := by
  dsimp only
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · apply Update.of_inputs (Consume.zero (by decide)) (Consume.zero (by decide))
    · intro same
      exact (by decide : (0 : Slot) ≠ 1) (congrArg TaggedLeaf.slot same)
    · simp
    · simp
  · let retained : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 1, note 7⟩
    refine Update.of_inputs (middle := [retained]) (remaining := [retained]) ?_ ?_ ?_ ?_ ?_
    · apply Consume.positive (left := [])
      · change (7 : UInt64) ≠ 0
        decide
      · rfl
    · exact Consume.zero rfl
    · intro same
      exact (by decide : (0 : Slot) ≠ 1) (congrArg TaggedLeaf.slot same)
    · simp only [Edge.outputTag, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (_ | _) <;> rename_i eq <;> have index := congrArg TaggedLeaf.globalIndex eq <;> simp at index
    · simp only [Edge.outputTag, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (_ | _) <;> rename_i eq <;> have index := congrArg TaggedLeaf.globalIndex eq <;> simp at index
      omega

/-- A row cannot spend the same positive occurrence in both slots, even
with different supplied serials. Zero slots remain monetary no-ops. -/
example (tag : TaggedLeaf) (first second : SproutHolding) (after : SproutInventory)
    (step : Update (fun s => if s = 0 then ⟨1, note 7, some tag⟩ else ⟨2, note 7, some tag⟩)
      first second [⟨tag, note 7⟩] after) : False :=
  step.no_double_input (by simp [Valid])
    (by change (7 : UInt64) ≠ 0; decide) (by change (7 : UInt64) ≠ 0; decide) rfl rfl

/-- Relative accounting carries a signed boundary; an inherited shortfall
is not clipped to zero or regarded as newly opened value. -/
example (state : State) (tag : TaggedLeaf) (zero : state.sprout.valueBalance = 0) :
    discrepancy state [⟨tag, note 7⟩] = -7 := by
  rw [discrepancy, zero]
  rfl

/-- The existing executable cases exercise actual trace-map behavior. Here
the inventory's creator predicate also rejects forward, unrelated, and
sibling use even when every site supplies the same anchor and commitments. -/
example (path : Path) (edge sibling : Edge) (otherEdge : sibling ≠ edge)
    (producer : edge.sproutSites[0]? = some (exampleSite 0 0)) :
    InputCreator path 0 edge 1 (exampleSite 0 1) (edge.outputTag 0 (exampleSite 0 0) 0) ∧
      ¬ InputCreator path 0 edge 0 (exampleSite 0 1) (edge.outputTag 0 (exampleSite 0 0) 0) ∧
      ¬ InputCreator path 0 edge 1 (exampleSite 1 1) (edge.outputTag 0 (exampleSite 0 0) 0) ∧
      ¬ InputCreator path 0 edge 1 (exampleSite 0 1) (sibling.outputTag 0 (exampleSite 0 0) 0) := by
  refine ⟨.inr ⟨0, by decide, rfl, producer, rfl, by change 0 < 1; decide⟩, ?_, ?_, ?_⟩
  · rintro (⟨_, impossible, _⟩ | ⟨_, impossible, _⟩) <;> omega
  · rintro (⟨_, impossible, _⟩ | ⟨_, _, _, _, tx, _⟩)
    · omega
    · cases tx
  · rintro (⟨_, impossible, _⟩ | ⟨_, _, same, _⟩)
    · omega
    · exact otherEdge same

section CrossBlock

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512}
  {full base : Path} {ctx : SproutInventoryContext p script native circuit sha512 full}
  {initial : SproutInventory} {openings : CutOpenings}
  {k j : Nat} {producer : Edge} {site : SproutSource.Occurrence}

/-- Creation in A, removal after B, and an authenticated reuse in C. The
absence after B must produce evidence of the actual spend; the security
premises supply no liveness of a post-cut output at C. -/
example {throughB : Path} {afterB : SproutInventory} {consumer : Edge}
    (prior : History ctx base initial openings throughB afterB)
    (start : base.records.reverse.length ≤ k)
    (ordered : throughB.records.reverse.length = k + 2)
    (atProducer : ctx.EdgeAt k producer) (atRow : producer.sproutSites[j]? = some site) (slot : Slot)
    (removed : output producer site j (ctx.selection atProducer atRow).witness slot ∉ afterB)
    (atC : ctx.EdgeAt throughB.records.reverse.length consumer)
    (reused : ReachedSpend ctx (producer.outputTag j site slot))
    (current : reused.block = throughB.records.reverse.length)
    (security : EdgeSecurity ctx atC base openings) : False := by
  rcases prior.creator_kept_or_spent start (by omega) atProducer atRow slot with live |
    ⟨earlier, block, exactNote⟩
  · exact removed live
  · exact security.no_repeat prior.opening.boundary (.created start atProducer atRow slot)
      reused earlier current exactNote (.inl (current.symm ▸ block))

/-- The abandoned suffix consumed this note. Rewinding to its creator
recovers the exact selected note, not a new opening with matching bytes.
Fresh assignment choices are supplied only for the replacement suffix. -/
example {common next : Path} {abandoned fresh : List Edge} {oldInventory : SproutInventory}
    (old : History ctx base initial openings full oldInventory)
    (oldCut : Suffix common abandoned full) (newCut : Suffix common fresh next)
    (newHistory : SproutHistory p script next)
    (freshChoices : ∀ i j, common.records.reverse.length ≤ i → SproutOriginalAt next i j →
      SproutAssignment native circuit sha512 p.blake next i j)
    (afterCut : base.records.reverse.length ≤ k)
    (lastBlock : k + 1 = common.records.reverse.length) (lastRow : j + 1 = producer.sproutSites.length)
    (atCommon : common.records.reverse[k]? = some producer)
    (atProducer : ctx.EdgeAt k producer) (atRow : producer.sproutSites[j]? = some site) (slot : Slot)
    (removed : output producer site j (ctx.selection atProducer atRow).witness slot ∉ oldInventory) :
    let nextCtx : SproutInventoryContext p script native circuit sha512 next :=
      ⟨ctx.start, newHistory, (ctx.assignments.restrict oldCut).extend newCut freshChoices⟩
    let held := output producer site j (ctx.selection atProducer atRow).witness slot
    SpentBeforeBlock ctx full.records.reverse.length held ∧ ∃ retained,
      History nextCtx base initial openings common retained ∧ held ∈ retained := by
  dsimp only
  let nextCtx : SproutInventoryContext p script native circuit sha512 next :=
    ⟨ctx.start, newHistory, (ctx.assignments.restrict oldCut).extend newCut freshChoices⟩
  have reached : k < full.records.reverse.length := by
    have length := oldCut.sproutLength
    omega
  have spent := (old.creator_kept_or_spent afterCut reached atProducer atRow slot).resolve_left removed
  obtain ⟨retained, prior⟩ := old.at_prefix oldCut (by omega)
  have inherited {i j} (scope : ctx.start ≤ i) (original : SproutOriginalAt common i j) :
      let left := ctx.assignments i j scope (oldCut.sproutOriginalInTip original)
      let right := nextCtx.assignments i j scope (newCut.sproutOriginalInTip original)
      left.call.row = right.call.row ∧ left.witness = right.witness := by
    have exactFamily := (ctx.assignments.restrict oldCut).extend_retained newCut freshChoices scope original
    exact ⟨exactFamily.1.symm, exactFamily.2.2.symm⟩
  have still := prior.onPrefix nextCtx oldCut newCut rfl inherited
  have newAt : nextCtx.EdgeAt k producer := ⟨by
    rw [newCut.sproutChronology, List.getElem?_append_left (show k < common.records.reverse.length by omega)]
    exact atCommon, atProducer.inScope⟩
  have same := (inherited (i := k) (j := j) atProducer.inScope ⟨producer, site, atCommon, atRow⟩).2
  have member := still.last_row_output afterCut lastBlock lastRow newAt atRow slot
  change (ctx.selection atProducer atRow).witness = (nextCtx.selection newAt atRow).witness at same
  rw [← same] at member
  exact ⟨spent, retained, still, member⟩

end CrossBlock

end Zcash.Chain.Historical.Monetary.SproutInventory
