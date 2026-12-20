module

public import Zcash.Experimental.NU8.ShieldedState.InventoryExec
public import Zcash.Validation.Historical.ShieldedInventory

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState.Inventory

open Zcash.Types Zcash.Validation.Historical

/-- Anchor membership retains the parent's stored value, which need not equal the key. -/
def AnchorsKnown (parent : NotePoolState) (ks : List Hash32) : Prop :=
  ∀ key ∈ ks, ∃ value, parent.anchors[key]? = some value

theorem checkAnchors_iff (parent : NotePoolState) (ks : List Hash32) :
    checkAnchors parent ks = true ↔ AnchorsKnown parent ks := by
  unfold checkAnchors AnchorsKnown
  rw [List.all_eq_true]
  constructor <;> intro h key mem
  · have found := h key mem
    cases v : parent.anchors[key]? with
    | none => simp [v] at found
    | some value => exact ⟨value, rfl⟩
  · obtain ⟨value, found⟩ := h key mem
    simp [found]

/-- The executable fold is exactly the independent historical ordered freshness relation. -/
theorem insertFresh_iff (table after : HashSet) (ks : List Hash32) :
    insertFresh table ks = some after ↔ SourceFreshEntries table ks after := by
  induction ks generalizing table with
  | nil =>
      simp only [insertFresh, Option.some.injEq]
      constructor
      · intro h; subst after; exact .empty _
      · intro h; cases h; rfl
  | cons key ks ih =>
      cases h : table[key]? with
      | none =>
          simp only [insertFresh, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          constructor
          · exact SourceFreshEntries.add h
          · intro fresh; cases fresh with | add _ rest => exact rest
      | some value =>
          simp only [insertFresh, h, Option.isSome_some, ↓reduceIte]
          constructor
          · intro impossible; cases impossible
          · intro fresh
            cases fresh with
            | add absent _ => rw [h] at absent; contradiction

/-- Independent owning-parent admission and three ordered insertion relations. -/
def Valid (s : State) (rows : List Events) (out : Triple HashSet) : Prop :=
  (anchorsPresent .sapling rows = true ∧ AnchorsKnown s.sapling (anchors .sapling rows)) ∧
  (anchorsPresent .orchard rows = true ∧ AnchorsKnown s.orchard (anchors .orchard rows)) ∧
  (anchorsPresent .ironwood rows = true ∧ AnchorsKnown s.ironwood (anchors .ironwood rows)) ∧
  SourceFreshEntries s.sapling.nullifiers (keys .sapling rows) out.sapling ∧
  SourceFreshEntries s.orchard.nullifiers (keys .orchard rows) out.orchard ∧
  SourceFreshEntries s.ironwood.nullifiers (keys .ironwood rows) out.ironwood

/-- Soundness and supported completeness for all three pools. -/
theorem check_iff (s : State) (rows : List Events) (out : Triple HashSet) :
    check s rows = .ok out ↔ Valid s rows out := by
  cases out with
  | mk sa orc iro =>
    simp only [Valid, ← checkAnchors_iff, ← insertFresh_iff]
    cases pa : anchorsPresent .sapling rows <;>
    cases pb : anchorsPresent .orchard rows <;>
    cases pc : anchorsPresent .ironwood rows <;>
    cases ha : checkAnchors s.sapling (anchors .sapling rows) <;>
    cases hb : checkAnchors s.orchard (anchors .orchard rows) <;>
    cases hc : checkAnchors s.ironwood (anchors .ironwood rows) <;>
    cases hs : insertFresh s.sapling.nullifiers (keys .sapling rows) <;>
    cases ho : insertFresh s.orchard.nullifiers (keys .orchard rows) <;>
    cases hi : insertFresh s.ironwood.nullifiers (keys .ironwood rows) <;>
    simp_all [check, checkedInsert, bind, Except.bind, pure, Except.pure]

/-- Every selected nullifier has an exact fresh prefix cut. -/
theorem fresh_prefix {table after : HashSet} {leading trailing : List Hash32} {key : Hash32}
    (fresh : SourceFreshEntries table (leading ++ key :: trailing) after) :
    ∃ middle, SourceFreshEntries table leading middle ∧ middle[key]? = none ∧
      SourceFreshEntries (middle.insert key key) trailing after :=
  Zcash.Validation.Historical.ShieldedInventory.fresh_cut fresh

/-- Exact lookup including arbitrary parent values and absence of fabricated entries. -/
theorem fresh_lookup {table after : HashSet} {ks : List Hash32}
    (fresh : SourceFreshEntries table ks after) (key value : Hash32) :
    after[key]? = some value ↔
      (key ∈ ks ∧ value = key) ∨ (key ∉ ks ∧ table[key]? = some value) := by
  induction fresh with
  | empty => simp
  | @add table k ks after absent rest ih =>
      rw [ih, Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        have same := Std.LawfulEqCmp.eq_of_compare eq
        subst key
        by_cases member : k ∈ ks <;> simp [member, eq_comm]
      · rename_i ne
        have diff : k ≠ key := fun h => ne (by subst key; simp)
        simp [diff, Ne.symm diff]

/-- Registering the final tree affects exactly its root; all other values are framed. -/
theorem register_lookup (parent : NotePoolState) (tree : TreeState) (key : Hash32) :
    (register parent tree)[key]? =
      if tree.root = key then some tree.root else parent.anchors[key]? := by
  rw [register, Std.TreeMap.getElem?_insert]
  split <;> split
  all_goals simp_all [Std.LawfulEqCmp.eq_of_compare]

/-- Each pool has exactly its own original entries plus its own serialized keys. -/
theorem check_lookup {s : State} {rows : List Events} {out : Triple HashSet}
    (accepted : check s rows = .ok out) (p : Pool) (key value : Hash32) :
    (out.get p)[key]? = some value ↔
      (key ∈ keys p rows ∧ value = key) ∨
      (key ∉ keys p rows ∧ (p.parent s).nullifiers[key]? = some value) := by
  have valid := (check_iff s rows out).1 accepted
  cases p with
  | sapling => exact fresh_lookup valid.2.2.2.1 key value
  | orchard => exact fresh_lookup valid.2.2.2.2.1 key value
  | ironwood => exact fresh_lookup valid.2.2.2.2.2 key value

theorem check_anchor_presence {s : State} {rows : List Events} {out : Triple HashSet}
    (accepted : check s rows = .ok out) (p : Pool) :
    anchorsPresent p rows = true := by
  have valid := (check_iff s rows out).1 accepted
  cases p with
  | sapling => exact valid.1.1
  | orchard => exact valid.2.1.1
  | ironwood => exact valid.2.2.1.1

theorem check_anchors {s : State} {rows : List Events} {out : Triple HashSet}
    (accepted : check s rows = .ok out) (p : Pool) :
    AnchorsKnown (p.parent s) (anchors p rows) := by
  have valid := (check_iff s rows out).1 accepted
  cases p with
  | sapling => exact valid.1.2
  | orchard => exact valid.2.1.2
  | ironwood => exact valid.2.2.1.2

end Zcash.Experimental.NU8.ShieldedState.Inventory
