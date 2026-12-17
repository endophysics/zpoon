module

public import Zcash.Pools.Transparent.Historical.ProvenanceSpec

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types

theorem Inventory.empty : Inventory [] (∅ : UtxoTable) where
  lookup key coin := by simp [Live]
  unique a := False.elim a

theorem Inventory.erase (inv : Inventory trace table) (live : Live trace origin)
    (site : Location) : Inventory (.spend site origin :: trace) (table.erase origin.coin.point) where
  lookup key coin := by
    rw [Std.TreeMap.getElem?_erase]
    split
    · rename_i cmp
      have eq := Std.LawfulEqCmp.eq_of_compare cmp
      constructor
      · intro h
        contradiction
      · simp only [Live]
        rintro ⟨a, ⟨ha, different⟩, point, _⟩
        exact (different (inv.unique ha live (point.trans eq.symm))).elim
    · rename_i cmp
      rw [inv.lookup]
      constructor
      · rintro ⟨a, ha, point, full⟩
        refine ⟨a, ⟨ha, ?_⟩, point, full⟩
        rintro rfl
        exact cmp (by rw [point]; simp)
      · rintro ⟨a, ⟨ha, _⟩, point, full⟩
        exact ⟨a, ha, point, full⟩
  unique a b same := inv.unique a.1 b.1 same

theorem Inventory.insert (inv : Inventory trace table)
    (fresh : table[origin.coin.point]? = none) :
    Inventory (.create origin :: trace) (table.insert origin.coin.point origin.coin) := by
  have different : ∀ a, Live trace a → a.coin.point ≠ origin.coin.point := by
    intro a ha same
    have found := (inv.lookup _ _).mpr ⟨a, ha, same, rfl⟩
    rw [fresh] at found
    contradiction
  constructor
  · intro key coin
    rw [Std.TreeMap.getElem?_insert]
    split
    · rename_i cmp
      have eq := Std.LawfulEqCmp.eq_of_compare cmp
      constructor
      · intro found
        exact ⟨origin, Or.inl rfl, eq, Option.some.inj found⟩
      · rintro ⟨a, rfl | ha, point, full⟩
        · exact congrArg some full
        · exact (different a ha (point.trans eq.symm)).elim
    · rename_i cmp
      rw [inv.lookup]
      constructor
      · rintro ⟨a, ha, point, full⟩
        exact ⟨a, Or.inr ha, point, full⟩
      · rintro ⟨a, rfl | ha, point, full⟩
        · exact (cmp (by rw [point]; simp)).elim
        · exact ⟨a, ha, point, full⟩
  · intro a b ha hb same
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (different b hb same.symm).elim
    · exact (different a ha same).elim
    · exact inv.unique ha hb same

theorem Live.spend_other (different : origin.coin.point ≠ spent.coin.point) :
    Live (.spend site spent :: trace) origin ↔ Live trace origin :=
  ⟨And.left, fun live => ⟨live, fun eq => different (congrArg (fun a : Creation => a.coin.point) eq)⟩⟩

theorem Live.create_other (different : origin.coin.point ≠ created.coin.point) :
    Live (.create created :: trace) origin ↔ Live trace origin :=
  ⟨fun h => h.elim (fun eq => (different (congrArg (fun a : Creation => a.coin.point) eq)).elim) id,
    Or.inr⟩

end Zcash.Validation.Historical.UtxoProvenance
