module

public import Zcash.Experimental.NU8.Resources.Selection
public import Zcash.Experimental.NU8.Resources.Attempt

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Nomination
open Selection
open Zcash.Chain.Historical.Branch (Input)
open Zcash.Chain.Historical.Selection (Limits Status shared choose Dominates)

/-- Compare whole originals, not transaction IDs, and include the mismatch. -/
def common : List Input → List Input → Nat × Nat
  | a :: as, b :: bs =>
    if a = b then let rest := common as bs; (rest.1 + 1,rest.2 + 1) else (0,1)
  | _, _ => (0,0)

theorem common_sound (a b : List Input) :
    (common a b).1 = shared a b ∧ (common a b).2 ≤ b.length := by
  induction b generalizing a with
  | nil => cases a <;> simp [common,shared]
  | cons y ys ih =>
    cases a with
    | nil => simp [common,shared]
    | cons x xs =>
      by_cases eq : x = y <;> simp [common,shared,eq,(ih xs).1,(ih xs).2]

def assessPath (l : Limits) (a b : Path) : Status × Nat :=
  let anchor := anchored l b
  if anchor ≠ .checked then (anchor,0) else
  let r := common (originals a) (originals b)
  if l.retainedFrom > a.image.height - (a.frames.length - r.1) then (.pruned,r.2) else
  let n := if l.maxUndo.isSome then 2 * r.2 else r.2
  if l.maxUndo.any (fun m => decide (a.frames.length - r.1 > m)) then (.horizon,n) else (.checked,n)

theorem assess_sound (l : Limits) (a b : Path) :
    (assessPath l a b).1 = assess l a b ∧ (assessPath l a b).2 ≤ 2 * b.frames.length := by
  obtain ⟨eq,h⟩ := common_sound (originals a) (originals b)
  have len : (originals b).length = b.frames.length := by simp [originals]
  rw [len] at h
  simp only [assessPath,assess,ancestor,cut,eq]
  constructor
  · by_cases anchor : anchored l b ≠ .checked
    · simp [anchor]
    by_cases tooFar : l.retainedFrom > a.image.height - (a.frames.length - shared (originals a) (originals b))
    · simp [anchor,tooFar]
    simp only [ite_eq_right anchor,ite_eq_right tooFar]
    by_cases horizon : l.maxUndo.any (fun n => decide (a.frames.length - shared (originals a) (originals b) > n)) = true
    all_goals simp [horizon, Nat.le_of_not_gt tooFar]
  · repeat' first | omega | split | dsimp only

/-- One preference comparison per non-final eligible tip. -/
def pick : List Tip → Option Tip × Nat
  | [] => (none,0)
  | x :: xs =>
    let r := pick xs
    match r.1 with
    | none => (some x,r.2)
    | some y => (if Dominates score Tip.rank x y then some x else some y,r.2 + 1)

theorem pick_sound (xs : List Tip) :
    (pick xs).1 = choose score Tip.rank xs ∧ (pick xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih =>
    simp only [pick,choose,← ih.1,List.length_cons]
    cases (pick xs).1 <;> exact ⟨rfl,by dsimp only; have := ih.2; omega⟩

def filterTips (l : Limits) (a : Path) : List Tip → List Tip × Nat
  | [] => ([],0)
  | x :: xs =>
    let r := assessPath l a x.path
    let ys := filterTips l a xs
    (if r.1 = .checked then x :: ys.1 else ys.1,r.2 + ys.2)

def paths (xs : List Tip) := (xs.map fun t => 2 * t.path.frames.length).sum

theorem filter_sound (l : Limits) (a : Path) (xs : List Tip) :
    (filterTips l a xs).1 = xs.filter (fun t => decide (assess l a t.path = .checked)) ∧
    (filterTips l a xs).2 ≤ paths xs := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons t xs ih =>
    obtain ⟨eq,h⟩ := assess_sound l a t.path
    simp only [filterTips,List.filter_cons,eq,ih.1,decide_eq_true_eq]
    exact ⟨trivial,Nat.add_le_add h ih.2⟩

def run (s : Book) : Except Status Tip × Nat :=
  let xs := filterTips s.journal.limits s.current.active s.tips
  let best := pick xs.1
  let n := xs.2 + best.2
  match best.1 with
  | none => (if s.journal.limits.anchor = .missing then .error .missingAnchor else .error .empty,n)
  | some t =>
    let r := assessPath s.journal.limits s.current.active s.current.active
    (if r.1 = .checked then .ok t else .error .activeExcluded,n + r.2)

def budget (s : Book) := paths s.tips + s.tips.length + 2 * s.current.active.frames.length

theorem sound (s : Book) : (run s).1 = nominate s ∧ (run s).2 ≤ budget s := by
  have filter := filter_sound s.journal.limits s.current.active s.tips
  have eq : (filterTips s.journal.limits s.current.active s.tips).1 = eligible s := filter.1
  have first := filter.2
  have size : (eligible s).length ≤ s.tips.length := List.length_filter_le ..
  obtain ⟨selected,count⟩ := pick_sound (eligible s)
  obtain ⟨active,last⟩ := assess_sound s.journal.limits s.current.active s.current.active
  simp only [run,eq,selected,nominate,winner,active,budget]
  cases choose score Tip.rank (eligible s) <;> exact ⟨rfl,by dsimp only; omega⟩

end Zcash.Experimental.NU8.Resources.Nomination
