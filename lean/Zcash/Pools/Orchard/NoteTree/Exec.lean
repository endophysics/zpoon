module

public import Zcash.Pools.Orchard.NoteTree.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.NoteTree

/-- A provider computes one ordered compression, never frontier geometry. -/
inductive Plan (α ρ : Type) (d : Nat) (β : Type) where
  | done : β → Plan α ρ d β
  | call : Call α ρ d → (α → Plan α ρ d β) → Plan α ρ d β

namespace Plan

def bind (plan : Plan α ρ d β) (next : β → Plan α ρ d γ) : Plan α ρ d γ :=
  match plan with
  | .done value => next value
  | .call request resume => .call request fun digest => bind (resume digest) next

instance : Monad (Plan α ρ d) where
  pure := .done
  bind := bind

def request (role : ρ) (level : Fin d) (left right : α) : Plan α ρ d α :=
  .call ⟨role, level, left, right⟩ .done

def eval (merge : Fin d → α → α → α) : Plan α ρ d β → β
  | .done value => value
  | .call r resume => eval merge (resume (merge r.level r.left r.right))

def cost (merge : Fin d → α → α → α) : Plan α ρ d β → Nat
  | .done _ => 0
  | .call r resume => 1 + cost merge (resume (merge r.level r.left r.right))

@[simp] theorem eval_bind (merge : Fin d → α → α → α) (plan : Plan α ρ d β)
    (next : β → Plan α ρ d γ) : eval merge (plan >>= next) = eval merge (next (eval merge plan)) := by
  induction plan with
  | done _ => rfl
  | call r _ ih => exact ih (merge r.level r.left r.right)

@[simp] theorem eval_pure (merge : Fin d → α → α → α) (value : β) :
    eval (ρ := ρ) merge (pure value) = value := rfl

@[simp] theorem eval_request (merge : Fin d → α → α → α) (role : ρ) (level : Fin d) (a b : α) :
    eval merge (request role level a b) = merge level a b := rfl

@[simp] theorem cost_bind (merge : Fin d → α → α → α) (plan : Plan α ρ d β)
    (next : β → Plan α ρ d γ) :
    cost merge (plan >>= next) = cost merge plan + cost merge (next (eval merge plan)) := by
  induction plan with
  | done _ => simp [cost, eval]; rfl
  | call r resume ih =>
    let node := merge r.level r.left r.right
    change 1 + cost merge (resume node >>= next) =
      (1 + cost merge (resume node)) + cost merge (next (eval merge (resume node)))
    rw [ih, Nat.add_assoc]

@[simp] theorem cost_pure (merge : Fin d → α → α → α) (value : β) :
    cost (ρ := ρ) merge (pure value) = 0 := rfl

@[simp] theorem cost_request (merge : Fin d → α → α → α) (role : ρ) (level : Fin d) (a b : α) :
    cost merge (request role level a b) = 1 := rfl

end Plan

/-- All and only the empty roots for a single construction. Higher levels
are derived from their lower value under the same interpretation. -/
inductive EmptyRoots (α : Type) : Nat → Type where
  | leaf : α → EmptyRoots α 0
  | fork : α → EmptyRoots α h → EmptyRoots α (h + 1)

def EmptyRoots.root : EmptyRoots α h → α
  | .leaf value | .fork value _ => value

def EmptyRoots.build (role : ρ) (unfilled : α) : (h : Nat) → h ≤ d → Plan α ρ d (EmptyRoots α h)
  | 0, _ => pure (.leaf unfilled)
  | h + 1, bound => do
    let child ← build role unfilled h (by omega)
    let root ← Plan.request role ⟨h, by omega⟩ child.root child.root
    pure (.fork root child)

def Tip.singleton : (h : Nat) → α → Tip α h
  | 0, value => .leaf value
  | h + 1, value => .left (singleton h value)

/-- A carry returns the digest of the *old* full interval; otherwise it
returns the new rightmost path. The carried value is never an invented leaf. -/
def Tip.push (role : ρ) (value : α) : {h : Nat} → h ≤ d → Tip α h → Plan α ρ d (Sum α (Tip α h))
  | 0, _, .leaf old => pure (.inl old)
  | h + 1, bound, .left child => do
    match ← child.push role value (by omega) with
    | .inl completed => pure (.inr (.right completed (singleton h value)))
    | .inr next => pure (.inr (.left next))
  | h + 1, bound, .right earlier child => do
    match ← child.push role value (by omega) with
    | .inl carry =>
      let root ← Plan.request role ⟨h, by omega⟩ earlier carry
      pure (.inl root)
    | .inr next => pure (.inr (.right earlier next))

def Tip.root (role : ρ) : {h : Nat} → h ≤ d → Tip α h → EmptyRoots α h → Plan α ρ d α
  | 0, _, .leaf value, _ => pure value
  | h + 1, bound, .left child, .fork _ empty => do
    let left ← child.root role (by omega) empty
    Plan.request role ⟨h, by omega⟩ left empty.root
  | h + 1, bound, .right earlier child, .fork _ empty => do
    let updated ← child.root role (by omega) empty
    Plan.request role ⟨h, by omega⟩ earlier updated

def Frontier.root (role : ρ) (empty : EmptyRoots α d) : Frontier α d → Plan α ρ d α
  | none => pure empty.root
  | some tip => tip.root role (Nat.le_refl _) empty

def appendUnchecked (role : ρ) (tree : Frontier α d) (value : α) :
    Plan α ρ d (Option (Frontier α d)) :=
  match tree with
  | none => pure (some (some (Tip.singleton d value)))
  | some tip => do
      match ← tip.push role value (Nat.le_refl _) with
      | .inl _ => pure none
      | .inr next => pure (some (some next))

/-- Capacity is checked before any requests, including for a supplied full
frontier. An empty batch at capacity is valid and needs no carries. -/
def appendSteps (role : Nat → ρ) : Nat → Frontier α d → List α → Plan α ρ d (Option (Frontier α d))
  | _, tree, [] => pure (some tree)
  | position, tree, value :: rest => do
    match ← appendUnchecked (role position) tree value with
    | none => pure none
    | some next => appendSteps role (position + 1) next rest

def appendMany (role : Nat → ρ) (tree : Frontier α d) (leaves : List α) :
    Plan α ρ d (Option (Frontier α d)) :=
  let count := tree.count
  if count + leaves.length ≤ capacity d then appendSteps role count tree leaves else pure none

def appendOne (role : Nat → ρ) (tree : Frontier α d) (value : α) :
    Plan α ρ d (Option (Frontier α d)) := appendMany role tree [value]

end Zcash.Pools.Orchard.NoteTree
