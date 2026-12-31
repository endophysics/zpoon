module

import Zcash.Chain.Historical.Monetary.SproutInventory

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Pools.Sprout.Statement Zcash.Validation.Historical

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

end Zcash.Chain.Historical.Monetary.SproutInventory
