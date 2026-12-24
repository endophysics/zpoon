module

public import Zcash.Experimental.NU8.Resources.State

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkTree

open Std.DTreeMap.Internal

structure Run (β : Type) where
  result : Option β
  comparisons : Nat

/-- The actual standard-library constant-value tree lookup, with one charge
per reached non-leaf comparator. No balancing or update cost is included. -/
def lookup [Ord α] : Impl α (fun _ => β) → α → Run β
  | .leaf, _ => ⟨none, 0⟩
  | .inner _ k v l r, key =>
    match compare key k with
    | .lt => let q := lookup l key; ⟨q.result, q.comparisons + 1⟩
    | .gt => let q := lookup r key; ⟨q.result, q.comparisons + 1⟩
    | .eq => ⟨some v, 1⟩

theorem lookup_result [Ord α] (tree : Impl α (fun _ => β)) (key : α) :
    (lookup tree key).result = Impl.Const.get? tree key := by
  induction tree with
  | leaf => rfl
  | inner sz k v l r il ir =>
    simp only [lookup, Impl.Const.get?]
    cases compare key k <;> simp_all

theorem lookup_bound [Ord α] (tree : Impl α (fun _ => β)) (key : α) :
    (lookup tree key).comparisons ≤ tree.toListModel.length := by
  induction tree with
  | leaf => simp [lookup]
  | inner sz k v l r il ir =>
    simp only [lookup, Impl.toListModel_inner, List.length_append, List.length_cons]
    cases compare key k <;> simp only <;> omega

def lookupMap {cmp : α → α → Ordering} (m : Std.TreeMap α β cmp) (key : α) : Run β :=
  letI : Ord α := ⟨cmp⟩
  lookup m.inner.inner key

theorem lookupMap_result {cmp : α → α → Ordering} (m : Std.TreeMap α β cmp) (key : α) :
    (lookupMap m key).result = m[key]? := by
  letI : Ord α := ⟨cmp⟩
  exact lookup_result m.inner.inner key

theorem lookupMap_bound {cmp : α → α → Ordering} (m : Std.TreeMap α β cmp) (key : α) :
    (lookupMap m key).comparisons ≤ m.size := by
  letI : Ord α := ⟨cmp⟩
  have h := lookup_bound m.inner.inner key
  rw [← Impl.size_eq_length m.inner.inner m.inner.wf.balanced] at h
  exact h

structure ContainsRun where
  result : Bool
  comparisons : Nat

def contains [Ord α] : Impl α β → α → ContainsRun
  | .leaf, _ => ⟨false, 0⟩
  | .inner _ k _ l r, key =>
    match compare key k with
    | .lt => let q := contains l key; ⟨q.result, q.comparisons + 1⟩
    | .gt => let q := contains r key; ⟨q.result, q.comparisons + 1⟩
    | .eq => ⟨true, 1⟩

theorem contains_result [Ord α] (tree : Impl α β) (key : α) :
    (contains tree key).result = tree.contains key := by
  induction tree with
  | leaf => rfl
  | inner sz k v l r il ir =>
    simp only [contains, Impl.contains]
    cases compare key k <;> simp_all

theorem contains_bound [Ord α] (tree : Impl α β) (key : α) :
    (contains tree key).comparisons ≤ tree.toListModel.length := by
  induction tree with
  | leaf => simp [contains]
  | inner sz k v l r il ir =>
    simp only [contains, Impl.toListModel_inner, List.length_append, List.length_cons]
    cases compare key k <;> simp only <;> omega

/-- Production `TreeSet.contains` walks this very tree. -/
def containsSet {cmp : α → α → Ordering} (s : Std.TreeSet α cmp) (key : α) : ContainsRun :=
  letI : Ord α := ⟨cmp⟩
  contains s.inner.inner.inner key

theorem containsSet_result {cmp : α → α → Ordering} (s : Std.TreeSet α cmp) (key : α) :
    (containsSet s key).result = s.contains key := by
  letI : Ord α := ⟨cmp⟩
  exact contains_result s.inner.inner.inner key

theorem containsSet_bound {cmp : α → α → Ordering} (s : Std.TreeSet α cmp) (key : α) :
    (containsSet s key).comparisons ≤ s.size := by
  letI : Ord α := ⟨cmp⟩
  have h := contains_bound s.inner.inner.inner key
  rw [← Impl.size_eq_length s.inner.inner.inner s.inner.inner.wf.balanced] at h
  exact h

/-- Fixed key widths, excluding implementation overhead and variable-sized
coin payloads. Outpoints consist of a 256-bit identity and a 32-bit index. -/
def hashKeyBits : Nat := 256
def outpointKeyBits : Nat := 256 + 32

/-- Instantiation at the actual coin and shielded map owners. -/
theorem coinLookup (t : Zcash.Experimental.NU8.Coins.Table) (key : Zcash.Types.OutPoint) :
    (lookupMap t key).result = t[key]? ∧ (lookupMap t key).comparisons ≤ t.size :=
  ⟨lookupMap_result t key, lookupMap_bound t key⟩

theorem inventoryLookup (t : Zcash.Validation.Historical.HashSet) (key : Zcash.Types.Hash32) :
    (lookupMap t key).result = t[key]? ∧ (lookupMap t key).comparisons ≤ t.size :=
  ⟨lookupMap_result t key, lookupMap_bound t key⟩

theorem identityLookup (t : Zcash.Experimental.NU8.Coins.Ids) (key : Zcash.Types.Hash32) :
    (containsSet t key).result = t.contains key ∧ (containsSet t key).comparisons ≤ t.size :=
  ⟨containsSet_result t key, containsSet_bound t key⟩

end Zcash.Experimental.NU8.Resources.WalkTree
