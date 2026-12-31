module

public import Zcash.Chain.Historical.SproutLifecycle.Tag
public import Zcash.Pools.Sprout.Statement.Relation
import Mathlib.Data.List.Nodup

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Zcash.Types
open Zcash.Pools.Sprout.Statement (Note Slot)
open Zcash.Validation.Historical (State)

/-- A monetary opening of one original tree occurrence. The tag is not a
commitment key: two identical openings in different slots remain distinct. -/
structure SproutHolding where
  origin : TaggedLeaf
  note : Note

abbrev SproutInventory := List SproutHolding

namespace SproutInventory

def value (inventory : SproutInventory) : Int := (inventory.map fun h => (h.note.value.toNat : Int)).sum

def Valid (inventory : SproutInventory) : Prop := (inventory.map SproutHolding.origin).Nodup

def discrepancy (state : State) (inventory : SproutInventory) : Int :=
  state.sprout.valueBalance - inventory.value

@[simp] theorem value_nil : value [] = 0 := rfl

@[simp] theorem value_cons (held : SproutHolding) (rest : SproutInventory) :
    value (held :: rest) = (held.note.value.toNat : Int) + value rest := rfl

@[simp] theorem value_append (left right : SproutInventory) :
    value (left ++ right) = value left + value right := by
  simp [value, List.sum_append]

theorem value_nonneg (inventory : SproutInventory) : 0 ≤ inventory.value := by
  induction inventory with
  | nil => simp
  | cons h t ih => simp only [value_cons]; omega

/-- Even a monetary dummy has the nullifier of its original old slot.
`none` is reserved for a waived path, not for unrecognized provenance. -/
structure Input where
  nullifier : Hash32
  note : Note
  origin : Option TaggedLeaf

/-- Match *both* the occurrence and its carried opening, and erase exactly
that entry. Retain all other entries in their previous order. A value-zero
slot never removes a monetary holding, whether or not its path was used. -/
inductive Consume (input : Input) : SproutInventory → SproutInventory → Prop where
  | zero {live} (isZero : input.note.value = 0) : Consume input live live
  | positive {tag left right} (valued : input.note.value ≠ 0) (origin : input.origin = some tag) :
      Consume input (left ++ ⟨tag, input.note⟩ :: right) (left ++ right)

theorem Consume.value_change {input before after} (step : Consume input before after) :
    after.value = before.value - input.note.value.toNat := by
  cases step with
  | zero isZero => simp [isZero]
  | positive => simp only [value_append, value_cons]; omega

theorem Consume.sublist {input before after} (step : Consume input before after) :
    after.Sublist before := by
  cases step with
  | zero => exact List.Sublist.refl _
  | positive => exact (List.sublist_cons_self _ _).append_left _

theorem Consume.valid {input before after} (step : Consume input before after) (valid : before.Valid) :
    after.Valid := (step.sublist.map SproutHolding.origin).nodup valid

theorem Consume.removed {input before after tag} (step : Consume input before after)
    (valid : before.Valid) (valued : input.note.value ≠ 0) (origin : input.origin = some tag) :
    tag ∉ after.map SproutHolding.origin := by
  cases step with
  | zero isZero => exact (valued isZero).elim
  | @positive other left right _ equal =>
    have same := Option.some.inj (origin.symm.trans equal)
    subst other
    have split := List.nodup_append.mp (show
      ((left.map SproutHolding.origin) ++ tag :: right.map SproutHolding.origin).Nodup by
        simpa [Valid] using valid)
    simp only [List.map_append, List.mem_append]
    exact fun h => h.elim (fun h => split.2.2 _ h _ (by simp) rfl) (List.nodup_cons.mp split.2.1).1

/-- Local checking can establish a consumption directly from a matching
live occurrence, without a postulated inventory transition. -/
theorem Consume.of_mem {input : Input} {before : SproutInventory} {tag : TaggedLeaf}
    (valued : input.note.value ≠ 0) (origin : input.origin = some tag)
    (found : (⟨tag, input.note⟩ : SproutHolding) ∈ before) : ∃ after, Consume input before after := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem found
  exact ⟨_, .positive valued origin⟩

/-- Consume slot 0, then slot 1, then append both outputs in slot order.
Freshness of output identities concerns occurrences, not values or bytes. -/
structure Update (input : Slot → Input) (first second : SproutHolding)
    (before after : SproutInventory) : Prop where
  checked : ∃ middle remaining : SproutInventory,
    Consume (input 0) before middle ∧ Consume (input 1) middle remaining ∧
      ([first, second].map SproutHolding.origin).Nodup ∧
      List.Disjoint (remaining.map SproutHolding.origin) ([first, second].map SproutHolding.origin) ∧
      after = remaining ++ [first, second]

theorem Update.valid {input first second before after} (step : Update input first second before after)
    (valid : before.Valid) : after.Valid := by
  obtain ⟨_, remaining, old₀, old₁, distinct, fresh, rfl⟩ := step.checked
  rw [Valid, List.map_append]
  exact List.nodup_append.mpr ⟨old₁.valid (old₀.valid valid), distinct, fun _ h _ h' eq => fresh h (eq ▸ h')⟩

theorem Update.value_change {input first second before after} (step : Update input first second before after) :
    after.value - before.value = (first.note.value.toNat : Int) + second.note.value.toNat -
      (input 0).note.value.toNat - (input 1).note.value.toNat := by
  obtain ⟨_, _, old₀, old₁, _, _, rfl⟩ := step.checked
  have left := old₀.value_change
  have right := old₁.value_change
  simp only [value_append, value_cons, value_nil]
  omega

theorem Update.no_double_input {input first second before after tag}
    (step : Update input first second before after) (valid : before.Valid)
    (firstValued : (input 0).note.value ≠ 0) (secondValued : (input 1).note.value ≠ 0)
    (firstAt : (input 0).origin = some tag) (secondAt : (input 1).origin = some tag) : False := by
  obtain ⟨_, _, first, second, _, _, _⟩ := step.checked
  have absent := first.removed valid firstValued firstAt
  cases second with
  | zero h => exact secondValued h
  | @positive other left right _ h =>
    cases Option.some.inj (secondAt.symm.trans h)
    exact absent (by simp)

theorem Update.of_inputs {input first second before middle remaining}
    (consume₀ : Consume (input 0) before middle) (consume₁ : Consume (input 1) middle remaining)
    (distinct : first.origin ≠ second.origin)
    (fresh₀ : first.origin ∉ before.map SproutHolding.origin)
    (fresh₁ : second.origin ∉ before.map SproutHolding.origin) :
    Update input first second before (remaining ++ [first, second]) := by
  have sub := (consume₁.sublist.trans consume₀.sublist).map SproutHolding.origin
  refine ⟨_, _, consume₀, consume₁, by simpa using distinct, ?_, rfl⟩
  intro x live new
  rcases (show x = first.origin ∨ x = second.origin by simpa using new) with rfl | rfl
  · exact fresh₀ (sub.subset live)
  · exact fresh₁ (sub.subset live)

end SproutInventory
end Zcash.Chain.Historical.Monetary
