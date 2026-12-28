module

public import Zcash.Pools.Sprout.NoteTree.Codec
public import Zcash.Pools.Orchard.NoteTree.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree.Codec

open Zcash.Types
open Zcash.Pools.Orchard.NoteTree (Tip)

/-- The two bottom slots, independent of the upper path. -/
def bottom : {h : Nat} → Tip Hash32 (h + 1) → Bottom
  | 0, .left (.leaf leaf) => .even leaf
  | 0, .right left (.leaf right) => .odd left right
  | _ + 1, .left child => bottom child
  | _ + 1, .right _ child => bottom child

/-- One slot per level, including absent upper levels. Slot zero is the
completed subtree of size two when its position bit is set. -/
def slots : {h : Nat} → Tip Hash32 (h + 1) → List (Option Hash32)
  | 0, _ => []
  | _ + 1, .left child => slots child ++ [none]
  | _ + 1, .right sibling child => slots child ++ [some sibling]

def trim (parents : List (Option Hash32)) : List (Option Hash32) :=
  (parents.reverse.dropWhile Option.isNone).reverse

@[simp] theorem slots_length (tip : Tip Hash32 (h + 1)) : (slots tip).length = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases tip with
    | left child => simp [slots, ih child]
    | right sibling child => simp [slots, ih child]

@[simp] theorem trim_absent (parents : List (Option Hash32)) : trim (parents ++ [none]) = trim parents := by
  simp [trim, List.reverse_append]

@[simp] theorem trim_present (parents : List (Option Hash32)) (node : Hash32) :
    trim (parents ++ [some node]) = parents ++ [some node] := by
  simp [trim, List.reverse_append]

theorem trim_length (parents : List (Option Hash32)) : (trim parents).length ≤ parents.length := by
  simpa only [trim, List.length_reverse] using
    (List.dropWhile_suffix Option.isNone (l := parents.reverse)).sublist.length_le

theorem trim_last (parents : List (Option Hash32)) : (trim parents).getLast? = none ∨
    ∃ node, (trim parents).getLast? = some (some node) := by
  have prop := List.head?_dropWhile_not Option.isNone parents.reverse
  cases hs : (parents.reverse.dropWhile Option.isNone).head? with
  | none => left; simp [trim, List.getLast?_reverse, hs]
  | some value =>
    cases value with
    | none => simp [hs] at prop
    | some node => exact Or.inr ⟨node, by simp [trim, List.getLast?_reverse, hs]⟩

private theorem parts_acc (tip : Tip Hash32 (h + 1)) (slot : Option Hash32)
    (rest : List (Option Hash32)) : parts tip (slot :: rest) =
      (bottom tip, slots tip ++ slot :: rest) := by
  induction h generalizing slot rest with
  | zero => cases tip <;> rename_i child <;> cases child <;> rfl
  | succ h ih =>
    cases tip with
    | left child => simp [parts, ih child, bottom, slots, List.append_assoc]
    | right sibling child => simp [parts, ih child, bottom, slots, List.append_assoc]

/-- The one-pass writer emits exactly the full vector with its absent suffix
removed, not a subsequence of present parents. -/
theorem parts_nil (tip : Tip Hash32 (h + 1)) : parts tip [] = (bottom tip, trim (slots tip)) := by
  induction h with
  | zero => cases tip <;> rename_i child <;> cases child <;> rfl
  | succ h ih =>
    cases tip with
    | left child => simp [parts, ih child, bottom, slots]
    | right sibling child => simp [parts, parts_acc, bottom, slots]

private theorem assemble_append (base : Tip Hash32 1) (xs ys : List (Option Hash32))
    (h : Nat) (bound : h ≤ xs.length) : assemble base (xs ++ ys) h = assemble base xs h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [assemble, List.getElem?_append_left (by omega : h < xs.length), ih (by omega)]

private theorem assemble_append_none (base : Tip Hash32 1) (xs : List (Option Hash32)) (h : Nat) :
    assemble base (xs ++ [none]) h = assemble base xs h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [assemble, ih]
    by_cases bound : h < xs.length
    · rw [List.getElem?_append_left bound]
    · have large : xs.length ≤ h := Nat.le_of_not_gt bound
      rw [List.getElem?_eq_none large, List.getElem?_append_right large]
      by_cases last : h = xs.length
      · simp [last]
      · have : ([none] : List (Option Hash32))[h - xs.length]? = none := by
          apply List.getElem?_eq_none
          simp
          omega
        simp [this]

theorem assemble_trim (base : Tip Hash32 1) (parents : List (Option Hash32)) (h : Nat) :
    assemble base (trim parents) h = assemble base parents h := by
  have law (rev : List (Option Hash32)) :
      assemble base (rev.dropWhile Option.isNone).reverse h = assemble base rev.reverse h := by
    induction rev with
    | nil => rfl
    | cons slot rest ih =>
      cases slot with
      | none => simpa [List.reverse_cons, assemble_append_none] using ih
      | some node => rfl
  simpa only [trim, List.reverse_reverse] using law parents.reverse

/-- All 28 parent bits, including the omitted absent suffix, reconstruct the
original depth-indexed rightmost path. -/
theorem assemble_shortest (tip : Tip Hash32 (h + 1)) :
    assemble (bottom tip).tip (trim (slots tip)) h = tip := by
  rw [assemble_trim]
  induction h with
  | zero => cases tip <;> rename_i child <;> cases child <;> rfl
  | succ h ih =>
    cases tip with
    | left child =>
      simp only [slots, bottom, assemble]
      rw [assemble_append _ _ _ _ (by simp), ih child]
      simp
    | right sibling child =>
      simp only [slots, bottom, assemble]
      rw [assemble_append _ _ _ _ (by simp), ih child]
      simp

@[simp] theorem bottom_assemble (base : Bottom) (parents : List (Option Hash32)) (h : Nat) :
    bottom (assemble base.tip parents h) = base := by
  induction h with
  | zero => cases base <;> rfl
  | succ h ih =>
    simp only [assemble]
    cases parents[h]? with
    | none => exact ih
    | some slot => cases slot <;> exact ih

theorem slots_assemble_take (base : Tip Hash32 1) (parents : List (Option Hash32)) (h : Nat)
    (bound : h ≤ parents.length) : slots (assemble base parents h) = parents.take h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have short : h < parents.length := by omega
    rw [List.take_succ_eq_append_getElem short]
    cases bit : parents[h] <;> simp [assemble, List.getElem?_eq_getElem short, bit, slots, ih (by omega)]

private theorem trim_assemble (base : Tip Hash32 1) (parents : List (Option Hash32)) (h : Nat) :
    trim (slots (assemble base parents h)) = trim (parents.take h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases atH : parents[h]? with
    | none =>
      have short : parents.length ≤ h := List.getElem?_eq_none_iff.mp atH
      simp [assemble, atH, slots, ih, List.take_of_length_le short,
        List.take_of_length_le (Nat.le_succ_of_le short)]
    | some slot =>
      have extend : parents.take (h + 1) = parents.take h ++ [slot] := by
        rw [List.take_add_one, atH, Option.toList_some]
      have ⟨len, _⟩ := List.getElem?_eq_some_iff.mp atH
      rw [extend]
      cases slot <;> simp only [assemble, atH, slots, slots_assemble_take _ _ _ (Nat.le_of_lt len)]

/-- Re-parsing written slots preserves their exact geometry. For a readable
slot vector the writer deletes only the redundant absent suffix. -/
theorem parts_assemble (base : Bottom) (parents : List (Option Hash32)) (h : Nat)
    (bound : parents.length ≤ h) : parts (assemble base.tip parents h) [] = (base, trim parents) := by
  simp [parts_nil, trim_assemble, List.take_of_length_le bound]

theorem trim_eq_self {parents : List (Option Hash32)}
    (last : parents.getLast? = none ∨ ∃ node, parents.getLast? = some (some node)) : trim parents = parents := by
  rcases last with absent | ⟨node, present⟩
  · simp [List.getLast?_eq_none_iff.mp absent, trim]
  · have head : parents.reverse.head? = some (some node) := by simpa [List.head?_reverse] using present
    cases rev : parents.reverse with
    | nil => simp [rev] at head
    | cons hd tl =>
      have eq : hd = some node := by simpa [rev] using head
      subst hd
      unfold trim
      rw [rev]
      change (some node :: tl).reverse = parents
      exact (congrArg List.reverse rev).symm.trans (List.reverse_reverse parents)

/-- The right leaf is present exactly at odd rightmost positions. -/
theorem bottom_parity (tip : Tip Hash32 (h + 1)) :
    (match bottom tip with | .even _ => 0 | .odd _ _ => 1) = tip.position % 2 := by
  induction h with
  | zero => cases tip <;> rename_i child <;> cases child <;> rfl
  | succ h ih =>
    cases tip with
    | left child => exact ih child
    | right sibling child =>
      simp only [bottom, Tip.position, Zcash.Pools.Orchard.NoteTree.capacity, Nat.pow_succ, ih child]
      rw [Nat.add_mod]
      simp

/-- Slot `i` is present exactly when rightmost position bit `i+1` is set. -/
theorem slots_position (tip : Tip Hash32 (h + 1)) (i : Nat) (bound : i < h) :
    ((slots tip)[i]?).join.isSome = tip.position.testBit (i + 1) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    cases tip with
    | left child =>
      by_cases low : i < h
      · rw [slots, List.getElem?_append_left (by simpa using low)]
        exact ih child i low
      · have idx : i = h := by omega
        subst i
        have high := Nat.testBit_lt_two_pow child.position_lt
        simp [slots, Tip.position, high]
    | right sibling child =>
      by_cases low : i < h
      · rw [slots, List.getElem?_append_left (by simpa using low), Tip.position,
          Zcash.Pools.Orchard.NoteTree.capacity, Nat.testBit_two_pow_add_gt (by omega : i + 1 < h + 1)]
        exact ih child i low
      · have idx : i = h := by omega
        subst i
        have high : (Zcash.Pools.Orchard.NoteTree.capacity (h + 1) + child.position).testBit (h + 1) = true := by
          have childBound := child.position_lt
          change child.position < 2 ^ (h + 1) at childBound
          rw [Zcash.Pools.Orchard.NoteTree.capacity, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow childBound]
          rfl
        simp [slots, Tip.position, high]

end Zcash.Pools.Sprout.NoteTree.Codec
