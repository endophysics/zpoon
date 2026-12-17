module

public import Zcash.Pools.Orchard.NoteTree.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree

@[simp] theorem capacity_zero : capacity 0 = 1 := rfl

theorem capacity_succ (h : Nat) : capacity (h + 1) = capacity h + capacity h := by
  simp [capacity, Nat.pow_succ, Nat.mul_two]

theorem capacity_pos (h : Nat) : 0 < capacity h := Nat.two_pow_pos h

theorem Tip.position_lt (tip : Tip α h) : tip.position < capacity h := by
  induction tip with
  | leaf => exact Nat.zero_lt_succ 0
  | left _ ih => simp only [position, capacity_succ]; omega
  | right _ _ ih => simp only [position, capacity_succ]; omega

theorem Frontier.count_le (f : Frontier α h) : f.count ≤ capacity h := by
  cases f with
  | none => exact Nat.zero_le _
  | some tip => exact tip.position_lt

@[simp] theorem Tip.singleton_position (h : Nat) (leaf : α) : (singleton h leaf).position = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih

theorem Tip.singleton_represents (merge : Nat → α → α → α) (unfilled : α) (h : Nat) (leaf : α) :
    (singleton h leaf).Represents merge unfilled [leaf] := by
  induction h with
  | zero => exact .leaf leaf
  | succ _ ih => exact .left ih

theorem Tip.Represents.length {tip : Tip α h} (rep : tip.Represents merge unfilled leaves) :
    leaves.length = tip.position + 1 := by
  induction rep with
  | leaf => rfl
  | left _ ih => exact ih
  | right full _ ih => simp only [List.length_append, full, ih, position, Nat.add_assoc]

theorem Represents.length {tree : Frontier α h} (rep : Represents merge unfilled tree leaves) :
    leaves.length = tree.count := by
  cases tree with
  | none => subst leaves; rfl
  | some _ => exact Tip.Represents.length rep

private theorem interval_left (merge : Nat → α → α → α) (unfilled : α)
    (short : leaves.length ≤ capacity h) : interval merge unfilled (h + 1) leaves =
      merge h (interval merge unfilled h leaves) (interval merge unfilled h []) := by
  rw [interval, List.take_of_length_le short, List.drop_eq_nil_of_le short]

private theorem interval_right (merge : Nat → α → α → α)
    (unfilled : α) {earlier later : List α} (size : earlier.length = capacity h) :
    interval merge unfilled (h + 1) (earlier ++ later) =
      merge h (interval merge unfilled h earlier) (interval merge unfilled h later) := by
  rw [interval, List.take_left' size, List.drop_left' size]

/-- The empty-root table supplied to both pools is built, not assumed. -/
inductive EmptyRoots.Correct (merge : Nat → α → α → α) (unfilled : α) : EmptyRoots α h → Prop
  | leaf : Correct merge unfilled (.leaf unfilled)
  | fork {child : EmptyRoots α h} :
      value = interval merge unfilled (h + 1) [] → Correct merge unfilled child →
      Correct merge unfilled (.fork value child)

theorem EmptyRoots.Correct.root {roots : EmptyRoots α h} (ok : roots.Correct merge unfilled) :
    roots.root = interval merge unfilled h [] := by
  cases ok with
  | leaf => rfl
  | fork correct _ => exact correct

theorem EmptyRoots.Correct.lower {child : EmptyRoots α h}
    (ok : (EmptyRoots.fork value child).Correct merge unfilled) : child.Correct merge unfilled := by
  cases ok with
  | fork _ child => exact child

theorem EmptyRoots.build_correct (merge : Nat → α → α → α) (role : ρ) (unfilled : α)
    (h : Nat) (bound : h ≤ d) :
    (Plan.eval (fun l : Fin d => merge l.val) (build role unfilled h bound)).Correct merge unfilled := by
  induction h with
  | zero => exact .leaf
  | succ h ih =>
    have child := ih (by omega)
    simp only [build, Plan.eval_bind, Plan.eval_request, Plan.eval_pure]
    exact .fork (by simp [interval, child.root]) child

theorem Tip.Represents.eval_root {tip : Tip α h} {leaves : List α}
    (rep : tip.Represents merge unfilled leaves) (role : ρ) (bound : h ≤ d)
    (empty : EmptyRoots α h) (correct : empty.Correct merge unfilled) :
    Plan.eval (fun l : Fin d => merge l.val) (tip.root role bound empty) =
      interval merge unfilled h leaves := by
  induction rep with
  | leaf => rfl
  | @left h child leaves rep ih =>
    cases empty with
    | fork _ rest =>
      simp only [Tip.root, Plan.eval_bind, Plan.eval_request]
      rw [ih _ rest correct.lower, correct.lower.root, interval_left merge unfilled]
      exact rep.length ▸ child.position_lt
  | @right h child earlier later size rep ih =>
    cases empty with
    | fork _ rest =>
      simp only [Tip.root, Plan.eval_bind, Plan.eval_request]
      rw [ih _ rest correct.lower, interval_right merge unfilled size]

theorem Represents.eval_root {tree : Frontier α d} (rep : Represents merge unfilled tree leaves)
    (role : ρ) (empty : EmptyRoots α d) (correct : empty.Correct merge unfilled) :
    Plan.eval (fun l : Fin d => merge l.val) (tree.root role empty) =
      interval merge unfilled d leaves := by
  cases tree with
  | none => subst leaves; exact correct.root
  | some _ => exact Tip.Represents.eval_root rep role (Nat.le_refl _) empty correct

private def PushGeometry (tip : Tip α h) : Sum α (Tip α h) → Prop
  | .inl _ => tip.position + 1 = capacity h
  | .inr next => next.position = tip.position + 1

private theorem Tip.push_geometry (merge : Fin d → α → α → α) (role : ρ) (value : α)
    (bound : h ≤ d) (tip : Tip α h) : PushGeometry tip (Plan.eval merge (tip.push role value bound)) := by
  induction tip with
  | leaf => rfl
  | @left h child ih =>
    have smaller : h ≤ d := by omega
    have shape := ih smaller
    cases outcome : Plan.eval merge (child.push role value smaller) <;>
      simp only [outcome, PushGeometry] at shape <;>
      simp [push, outcome, PushGeometry, position, shape]
  | @right h left child ih =>
    have smaller : h ≤ d := by omega
    have shape := ih smaller
    cases outcome : Plan.eval merge (child.push role value smaller) <;>
      simp only [outcome, PushGeometry] at shape <;>
      simp [push, outcome, PushGeometry, position, capacity_succ] <;> omega

private def PushRep (merge : Nat → α → α → α) (unfilled : α) (h : Nat)
    (leaves : List α) (value : α) : Sum α (Tip α h) → Prop
  | .inl full => leaves.length = capacity h ∧ full = interval merge unfilled h leaves
  | .inr tip => tip.Represents merge unfilled (leaves ++ [value])

private theorem Tip.Represents.push {tip : Tip α h} (rep : tip.Represents merge unfilled leaves)
    (role : ρ) (value : α) (bound : h ≤ d) :
    PushRep merge unfilled h leaves value
      (Plan.eval (fun l : Fin d => merge l.val) (tip.push role value bound)) := by
  induction rep with
  | leaf => exact ⟨rfl, rfl⟩
  | @left h child leaves _ ih =>
    have smaller : h ≤ d := by omega
    have next := ih smaller
    cases outcome : Plan.eval (fun l : Fin d => merge l.val) (child.push role value smaller) with
    | inl full =>
      simp only [outcome, PushRep] at next
      simpa only [Tip.push, Plan.eval_bind, Plan.eval_pure, outcome, PushRep, next.2] using
        Tip.Represents.right next.1 (singleton_represents merge unfilled h value)
    | inr advanced =>
      simp only [Tip.push, Plan.eval_bind, Plan.eval_pure, outcome, PushRep] at next ⊢
      exact .left next
  | @right h child earlier later size _ ih =>
    have smaller : h ≤ d := by omega
    have next := ih smaller
    cases outcome : Plan.eval (fun l : Fin d => merge l.val) (child.push role value smaller) with
    | inl full =>
      simp only [outcome, PushRep] at next
      simp only [Tip.push, Plan.eval_bind, Plan.eval_request, Plan.eval_pure, outcome, PushRep]
      exact ⟨by simp [capacity_succ, size, next.1], by rw [interval_right merge unfilled size, next.2]⟩
    | inr advanced =>
      simp only [Tip.push, Plan.eval_bind, Plan.eval_pure, outcome, PushRep] at next ⊢
      rw [List.append_assoc]
      exact .right size next

private theorem appendUnchecked_exists (merge : Fin d → α → α → α) (role : ρ) (value : α)
    (tree : Frontier α d) (space : tree.count < capacity d) :
    ∃ next, Plan.eval merge (appendUnchecked role tree value) = some next ∧ next.count = tree.count + 1 := by
  cases tree with
  | none => exact ⟨_, rfl, by simp [Frontier.count]⟩
  | some tip =>
    have shape := tip.push_geometry merge role value (Nat.le_refl _)
    cases result : Plan.eval merge (tip.push role value (Nat.le_refl d)) with
    | inl full => simp only [result, PushGeometry] at shape; exact False.elim (Nat.ne_of_lt space shape)
    | inr advanced =>
      simp only [result, PushGeometry] at shape
      exact ⟨some advanced, by simp [appendUnchecked, result], by simp [Frontier.count, shape]⟩

private theorem appendUnchecked_represents {tree next : Frontier α d} {value : α}
    (rep : Represents merge unfilled tree leaves) (role : ρ)
    (step : Plan.eval (fun l : Fin d => merge l.val) (appendUnchecked role tree value) = some next) :
    Represents merge unfilled next (leaves ++ [value]) := by
  cases tree with
  | none =>
    have absent : leaves = [] := rep
    subst leaves
    cases Option.some.inj step
    exact Tip.singleton_represents merge unfilled d value
  | some tip =>
    have nextRep := Tip.Represents.push rep role value (Nat.le_refl d)
    cases result : Plan.eval (fun l : Fin d => merge l.val) (tip.push role value (Nat.le_refl d)) with
    | inl full => simp [appendUnchecked, result] at step
    | inr advanced =>
      simp [appendUnchecked, result] at step
      cases step
      simpa only [result, PushRep, Represents] using nextRep

theorem appendSteps_exists (merge : Fin d → α → α → α) (role : Nat → ρ) (position : Nat)
    (tree : Frontier α d) (leaves : List α) (bound : tree.count + leaves.length ≤ capacity d) :
    ∃ next, Plan.eval merge (appendSteps role position tree leaves) = some next ∧
      next.count = tree.count + leaves.length := by
  induction leaves generalizing tree position with
  | nil => exact ⟨tree, rfl, by simp⟩
  | cons value more ih =>
    obtain ⟨one, step, count⟩ := appendUnchecked_exists merge (role position) value tree (by simp at bound; omega)
    obtain ⟨next, steps, total⟩ := ih (position + 1) one (by simp at bound; omega)
    exact ⟨next, by simp [appendSteps, step, steps], by simp [count] at total; simp; omega⟩

theorem appendMany_exists_iff (merge : Fin d → α → α → α) (role : Nat → ρ)
    (tree : Frontier α d) (leaves : List α) :
    (∃ next, Plan.eval merge (appendMany role tree leaves) = some next ∧
      next.count = tree.count + leaves.length) ↔ tree.count + leaves.length ≤ capacity d := by
  by_cases bound : tree.count + leaves.length ≤ capacity d
  · refine ⟨fun _ => bound, fun _ => ?_⟩
    simpa [appendMany, bound] using appendSteps_exists merge role tree.count tree leaves bound
  · simp [appendMany, bound]

theorem appendSteps_represents {tree next : Frontier α d} {earlier later : List α}
    (role : Nat → ρ) (position : Nat) (rep : Represents merge unfilled tree earlier)
    (step : Plan.eval (fun l : Fin d => merge l.val) (appendSteps role position tree later) = some next) :
    Represents merge unfilled next (earlier ++ later) := by
  induction later generalizing tree earlier position with
  | nil => cases Option.some.inj step; simpa using rep
  | cons value later ih =>
    cases first : Plan.eval (fun l : Fin d => merge l.val) (appendUnchecked (role position) tree value) with
    | none => simp [appendSteps, first] at step
    | some one =>
      have kept := appendUnchecked_represents rep (role position) first
      have advanced := ih (position + 1) kept (by simpa [appendSteps, first] using step)
      simpa [List.append_assoc] using advanced

theorem appendMany_represents {tree next : Frontier α d} {earlier later : List α}
    (role : Nat → ρ) (rep : Represents merge unfilled tree earlier)
    (step : Plan.eval (fun l : Fin d => merge l.val) (appendMany role tree later) = some next) :
    Represents merge unfilled next (earlier ++ later) ∧ next.count = earlier.length + later.length := by
  by_cases bound : tree.count + later.length ≤ capacity d
  · have steps : Plan.eval (fun l : Fin d => merge l.val)
        (appendSteps role tree.count tree later) = some next := by
      simpa [appendMany, bound] using step
    have built := appendSteps_represents role tree.count rep steps
    exact ⟨built, by simpa using built.length.symm⟩
  · simp [appendMany, bound] at step

theorem appendOne_represents {tree next : Frontier α d} {earlier : List α} (value : α)
    (role : Nat → ρ) (rep : Represents merge unfilled tree earlier)
    (step : Plan.eval (fun l : Fin d => merge l.val) (appendOne role tree value) = some next) :
    Represents merge unfilled next (earlier ++ [value]) ∧ next.count = earlier.length + 1 :=
  appendMany_represents role rep step

@[simp] theorem appendMany_nil (role : Nat → ρ) (tree : Frontier α d) :
    appendMany role tree [] = pure (some tree) := by
  simp [appendMany, tree.count_le, appendSteps]

private theorem appendSteps_split (merge : Fin d → α → α → α) (role : Nat → ρ)
    (position : Nat) (tree : Frontier α d) (first second : List α) :
    Plan.eval merge (appendSteps role position tree (first ++ second)) =
      (Plan.eval merge (appendSteps role position tree first)).bind fun mid =>
        Plan.eval merge (appendSteps role (position + first.length) mid second) := by
  induction first generalizing tree position with
  | nil => simp [appendSteps]
  | cons leaf first ih =>
    cases outcome : Plan.eval merge (appendUnchecked (role position) tree leaf) <;>
      simp [appendSteps, outcome, ih, Nat.add_assoc, Nat.add_comm 1]

theorem appendMany_split (merge : Fin d → α → α → α) (role : Nat → ρ) (tree : Frontier α d)
    (first second : List α) (bound : tree.count + (first ++ second).length ≤ capacity d) :
    Plan.eval merge (appendMany role tree (first ++ second)) =
      (Plan.eval merge (appendMany role tree first)).bind fun mid =>
        Plan.eval merge (appendMany role mid second) := by
  have partialBound : tree.count + first.length ≤ capacity d := by simp at bound; omega
  obtain ⟨mid, step, count⟩ := appendSteps_exists merge role tree.count tree first partialBound
  have restBound : mid.count + second.length ≤ capacity d := by simp at bound; omega
  have joined : tree.count + (first.length + second.length) ≤ capacity d := by simpa using bound
  have remaining : tree.count + first.length + second.length ≤ capacity d := count ▸ restBound
  simp [appendMany, joined, partialBound, remaining, appendSteps_split, step, count]

theorem EmptyRoots.build_cost (merge : Fin d → α → α → α) (role : ρ) (unfilled : α)
    (h : Nat) (bound : h ≤ d) : Plan.cost merge (build role unfilled h bound) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [build, ih]

theorem Tip.root_cost (merge : Fin d → α → α → α) (role : ρ) (tip : Tip α h) (bound : h ≤ d)
    (empty : EmptyRoots α h) : Plan.cost merge (tip.root role bound empty) = h := by
  induction tip with
  | leaf => rfl
  | left child ih => cases empty; simp [root, ih]
  | right left child ih => cases empty; simp [root, ih]

theorem Frontier.root_cost (merge : Fin d → α → α → α) (role : ρ) (empty : EmptyRoots α d)
    (tree : Frontier α d) : Plan.cost merge (tree.root role empty) ≤ d := by
  cases tree with
  | none => exact Nat.zero_le d
  | some tip => simp [root, tip.root_cost]

private theorem Tip.push_cost (merge : Fin d → α → α → α) (role : ρ) (value : α)
    (tip : Tip α h) (bound : h ≤ d) : Plan.cost merge (tip.push role value bound) ≤ h := by
  induction tip with
  | leaf => exact Nat.le_refl 0
  | @left h child ih =>
    have smaller : h ≤ d := by omega
    have cost := ih smaller
    cases outcome : Plan.eval merge (child.push role value smaller) <;> simp [push, outcome] <;> omega
  | @right h left child ih =>
    have smaller : h ≤ d := by omega
    have cost := ih smaller
    cases outcome : Plan.eval merge (child.push role value smaller) <;> simp [push, outcome] <;> omega

private theorem appendUnchecked_cost (merge : Fin d → α → α → α) (role : ρ)
    (tree : Frontier α d) (value : α) : Plan.cost merge (appendUnchecked role tree value) ≤ d := by
  cases tree with
  | none => exact Nat.zero_le d
  | some tip =>
    have cost := tip.push_cost merge role value (Nat.le_refl d)
    cases outcome : Plan.eval merge (tip.push role value (Nat.le_refl d)) <;>
      simpa [appendUnchecked, outcome] using cost

theorem appendSteps_cost (merge : Fin d → α → α → α) (role : Nat → ρ) (position : Nat)
    (tree : Frontier α d) (leaves : List α) :
    Plan.cost merge (appendSteps role position tree leaves) ≤ leaves.length * d := by
  induction leaves generalizing position tree with
  | nil => simp [appendSteps]
  | cons value leaves ih =>
    have cost := appendUnchecked_cost merge (role position) tree value
    cases result : Plan.eval merge (appendUnchecked (role position) tree value) with
    | none => simp [appendSteps, result, Nat.succ_mul]; omega
    | some next =>
      have rest := ih (position + 1) next
      simp [appendSteps, result, Nat.succ_mul]; omega

theorem appendMany_cost (merge : Fin d → α → α → α) (role : Nat → ρ) (tree : Frontier α d)
    (leaves : List α) : Plan.cost merge (appendMany role tree leaves) ≤ leaves.length * d := by
  by_cases bound : tree.count + leaves.length ≤ capacity d
  · simpa [appendMany, bound] using appendSteps_cost merge role tree.count tree leaves
  · simp [appendMany, bound]

end Zcash.Pools.Orchard.NoteTree
