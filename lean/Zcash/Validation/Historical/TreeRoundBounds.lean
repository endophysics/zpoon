module

public import Zcash.Validation.Historical.TreeRounds
public import Zcash.Pools.Orchard.NoteTree.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.TreeRoundBounds

open Zcash.Pools.Orchard.NoteTree
open TreeRounds (Bounded)

theorem bind (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (p : Plan α ρ d β) (f : β → Plan α ρ d γ)
    (hp : Bounded merge valid p) (hf : Bounded merge valid (f (Plan.eval merge p))) :
    Bounded merge valid (p >>= f) := by
  induction p with
  | done a => exact hf
  | call r k ih => exact ⟨hp.1, ih _ hp.2 hf⟩

theorem request (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (level : Fin d) (a b : α) (h : valid role) :
    Bounded merge valid (Plan.request role level a b) := ⟨h, trivial⟩

theorem empty (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (ok : valid role) (value : α) (h : Nat) (bound : h ≤ d) :
    Bounded merge valid (EmptyRoots.build role value h bound) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    apply bind merge valid _ _ (ih (by omega))
    apply bind merge valid
    · exact request merge valid _ _ _ _ ok
    · trivial

theorem tipRoot (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (ok : valid role) (tip : Tip α h) (bound : h ≤ d)
    (empty : EmptyRoots α h) : Bounded merge valid (tip.root role bound empty) := by
  induction tip with
  | leaf => trivial
  | left child ih =>
    cases empty with
    | fork _ rest =>
      apply bind merge valid _ _ (ih (by omega) rest)
      exact request merge valid _ _ _ _ ok
  | right _ child ih =>
    cases empty with
    | fork _ rest =>
      apply bind merge valid _ _ (ih (by omega) rest)
      exact request merge valid _ _ _ _ ok

theorem root (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (ok : valid role) (tree : Frontier α d) (empty : EmptyRoots α d) :
    Bounded merge valid (tree.root role empty) := by
  cases tree with
  | none => trivial
  | some tip => exact tipRoot merge valid role ok tip _ empty

theorem push (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (ok : valid role) (value : α) (tip : Tip α h) (bound : h ≤ d) :
    Bounded merge valid (tip.push role value bound) := by
  induction tip with
  | leaf => trivial
  | left child ih =>
    apply bind merge valid _ _ (ih (by omega))
    split <;> trivial
  | right _ child ih =>
    apply bind merge valid _ _ (ih (by omega))
    split
    · apply bind merge valid
      · exact request merge valid _ _ _ _ ok
      · trivial
    · trivial

theorem unchecked (merge : Fin d → α → α → α) (valid : ρ → Prop)
    (role : ρ) (ok : valid role) (tree : Frontier α d) (value : α) :
    Bounded merge valid (appendUnchecked role tree value) := by
  cases tree with
  | none => trivial
  | some tip =>
    apply bind merge valid _ _ (push merge valid role ok value tip _)
    split <;> trivial

theorem steps (merge : Fin d → α → α → α) (valid : ρ → Prop) (role : Nat → ρ)
    (roles : ∀ position, position < capacity d → valid (role position)) (position : Nat)
    (tree : Frontier α d) (leaves : List α) (bound : position + leaves.length ≤ capacity d) :
    Bounded merge valid (appendSteps role position tree leaves) := by
  induction leaves generalizing tree position with
  | nil => trivial
  | cons value rest ih =>
    apply bind merge valid _ _ (unchecked merge valid _ (roles _ (by simp at bound; omega)) tree value)
    split
    · trivial
    · apply ih
      simp at bound ⊢
      omega

theorem many (merge : Fin d → α → α → α) (valid : ρ → Prop) (role : Nat → ρ)
    (roles : ∀ position, position < capacity d → valid (role position))
    (tree : Frontier α d) (leaves : List α) (bound : tree.count + leaves.length ≤ capacity d) :
    Bounded merge valid (appendMany role tree leaves) := by
  simp only [appendMany, bound, ↓reduceIte]
  exact steps merge valid role roles tree.count tree leaves bound

end Zcash.Validation.Historical.TreeRoundBounds
