module

public import Zcash.Pools.Sapling.Circuit.WitnessFill
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessFill

open R1CS Statement Statement.Jubjub Solver

/-- The extra labels need not be justified by an honest SDK constructor. In
    particular this is available when the root equation is waived. -/
theorem spendDomain_exists (i : SpendInputs) (w : SpendWitness)
    (h : SpendMeaning group Concrete.primitives i w) : ∃ currents, SpendDomain i w currents := by
  have lengths (level position : Nat) (node root : BaseField)
      (siblings currents : List MerkleBits) (h : PathTrace level position node siblings currents root) :
      currents.length = siblings.length := by
    induction siblings generalizing currents level position node with
    | nil => cases currents <;> simp_all [PathTrace]
    | cons hd tl ih =>
      cases currents with
      | nil => simp_all [PathTrace]
      | cons hd' tl' =>
        exact congrArg Nat.succ (ih _ _ _ _ h.2)
  rcases h.2.2.pathValidity with z | valid
  · obtain ⟨currents, root, trace⟩ :=
      pathTrace_exists_root 31 w.path.position.toNat w.oldCommitment.u w.path.siblings
    exact ⟨⟨currents.toArray, by simpa [w.path.depth] using lengths _ _ _ _ _ _ trace⟩,
      h, root, trace, .inl z⟩
  · obtain ⟨currents, trace⟩ :=
      (pathTrace_iff 31 w.path.position.toNat w.oldCommitment.u i.anchor w.path.siblings).mpr valid
    exact ⟨⟨currents.toArray, by simpa [w.path.depth] using lengths _ _ _ _ _ _ trace⟩,
      h, i.anchor, trace, .inr rfl⟩

namespace Solver

/-- A field valuation extending the already fixed wires of a partial build. -/
def State.Agrees (s : State) (σ : Var → Fr) : Prop :=
  ∀ v x, s.read v = some x → σ v = x

/-- Interpret the symbolic remainder of a linear combination in any
    extension, not necessarily a satisfying assignment. -/
def Linear.evalAt (p : Linear) (σ : Var → Fr) : Fr :=
  p.known + p.coefficient * (p.fresh.map (σ ∘ Var.aux)).getD 0

theorem Linear.extend_eval (s : State) (σ : Var → Fr) (hs : s.Agrees σ)
    (p q : Linear) (t : Term) (h : p.extend s t = some q) :
    q.evalAt σ = p.evalAt σ + t.coeff * σ t.var := by
  by_cases z : t.coeff = 0
  · unfold Linear.extend at h
    simp [z] at h
    simp [← h, z]
  · unfold Linear.extend at h
    simp only [ite_eq_right z] at h
    cases hv : s.read t.var with
    | some x =>
      simp only [hv, Option.some.injEq] at h
      subst q
      rw [hs _ _ hv]
      simp only [evalAt]
      ring
    | none =>
      simp only [hv] at h
      cases ht : t.var with
      | primary i => simp [ht] at h
      | aux i =>
        cases hp : p.fresh with
        | none =>
          simp only [ht, hp, Option.some.injEq] at h
          subst q
          simp [evalAt, hp, Function.comp_def]
        | some j =>
          simp only [ht, hp] at h
          split at h
          · rename_i eq
            subst j
            cases h
            simp only [evalAt, hp, Option.map_some, Option.getD_some, Function.comp_apply]
            ring
          · simp at h

theorem linear_eval (s : State) (σ : Var → Fr) (hs : s.Agrees σ) (lc : LC) (p : Linear)
    (h : linear s lc = some p) : p.evalAt σ = lc.eval σ := by
  have go (lc : LC) (p q : Linear) (h : lc.foldlM (Linear.extend s) p = some q) :
      q.evalAt σ = p.evalAt σ + lc.eval σ := by
    induction lc generalizing p with
    | nil => simp at h; simp [h]
    | cons t ts ih =>
      simp only [List.foldlM_cons] at h
      cases he : p.extend s t with
      | none => simp [he] at h
      | some mid =>
        simp only [he] at h
        rw [ih _ h, Linear.extend_eval _ _ hs _ _ _ he, LC.eval_cons, add_assoc]
  simpa [Linear.evalAt] using go lc {} p h

/-- The affine solve is both necessary and sufficient at the actual rank-one
    product, including repeated variables in each linear combination. -/
theorem affine_root_iff (a a' b b' c c' x : Fr) (hquad : a' * b' = 0)
    (hlead : a * b' + a' * b - c' ≠ 0) :
    (a + a' * x) * (b + b' * x) = c + c' * x ↔
    x = (c - a * b) / (a * b' + a' * b - c') := by
  rw [eq_div_iff hlead]
  constructor <;> intro h
  · linear_combination h - x^2 * hquad
  · linear_combination h + x^2 * hquad

/-- Linear forms emitted by `linear` either name their fresh variable or have
    no nonconstant coefficient. -/
theorem linear_none_zero (s : State) (lc : LC) (p : Linear) (h : linear s lc = some p)
    (hp : p.fresh = none) : p.coefficient = 0 := by
  have inv (p q : Linear) (t : Term) (h : p.extend s t = some q)
      (hi : p.fresh = none → p.coefficient = 0) : q.fresh = none → q.coefficient = 0 := by
    unfold Linear.extend at h
    split at h
    · simp only [Option.some.injEq] at h
      simpa [← h] using hi
    · split at h
      · simp only [Option.some.injEq] at h
        subst q
        exact hi
      · split at h
        · contradiction
        · split at h
          · cases h
            simp
          · split at h
            · rename_i hsome _
              cases h
              simp [hsome]
            · contradiction
  have fold (lc : LC) (p q : Linear) (h : lc.foldlM (Linear.extend s) p = some q)
      (hi : p.fresh = none → p.coefficient = 0) : q.fresh = none → q.coefficient = 0 := by
    induction lc generalizing p with
    | nil =>
      simp at h
      simpa [← h] using hi
    | cons hd tl ih =>
      simp only [List.foldlM_cons] at h
      cases he : p.extend s hd with
      | none => simp [he] at h
      | some mid =>
        simp only [he] at h
        exact ih _ h (inv _ _ _ he hi)
  exact fold lc {} p h (fun _ => rfl) hp

/-- A left-to-right affine producer returns the unique extension of the named
    wire. All conditions concern the incoming partial linear forms; this
    theorem does not assume the computed row holds. -/
theorem solve_affine (s : State) (r : Constraint) (j target : Nat) (a b c : Linear)
    (ha : linear s r.a = some a) (hb : linear s r.b = some b) (hc : linear s r.c = some c)
    (ht : (a.fresh <|> b.fresh <|> c.fresh) = some target)
    (same : ∀ x ∈ [a.fresh, b.fresh, c.fresh], x = none ∨ x = some target)
    (quad : a.coefficient * b.coefficient = 0)
    (lead : a.known * b.coefficient + a.coefficient * b.known - c.coefficient ≠ 0) :
    let root := (c.known - a.known * b.known) /
      (a.known * b.coefficient + a.coefficient * b.known - c.coefficient)
    solve j s r = .ok (s.write target root) ∧
    ∀ σ, s.Agrees σ → (r.Holds σ ↔ σ (.aux target) = root) := by
  have sameA := same a.fresh (by simp)
  have sameB := same b.fresh (by simp)
  have sameC := same c.fresh (by simp)
  constructor
  · have ht' : a.fresh.or (b.fresh.or c.fresh) = some target := by simpa using ht
    have only (x : Option Nat) (hx : x = none ∨ x = some target) :
        ¬ (x.isSome = true ∧ ¬ x = some target) := by
      rcases hx with rfl | rfl <;> simp
    simp [solve, ha, hb, hc, ht', quad, lead, only _ sameA, only _ sameB, only _ sameC]
    rfl
  · intro σ h
    have read (l : LC) (p : Linear) (hp : linear s l = some p)
        (same : p.fresh = none ∨ p.fresh = some target) :
        l.eval σ = p.known + p.coefficient * σ (.aux target) := by
      rw [← linear_eval _ _ h _ _ hp]
      rcases same with n | t
      · simp [Linear.evalAt, n, linear_none_zero _ _ _ hp n]
      · simp [Linear.evalAt, t, Function.comp_def]
    simpa only [Constraint.Holds, read _ _ ha sameA, read _ _ hb sameB, read _ _ hc sameC] using
      affine_root_iff _ _ _ _ _ _ (σ (.aux target)) quad lead

end Solver

theorem output_public (artifact : Artifact.Validated .output) (i : OutputInputs) (w : OutputWitness)
    (a : Assignment) (h : output artifact i w = .ok a) :
    a.publicInputs = SaplingCircuitKind.output.primary i := by
  unfold output at h
  cases hrun : run artifact.system.rows (outputSeed artifact i w) <;> simp [hrun, Except.map] at h
  rw [← h]
  exact Assignment.publicInputs_forInput ..

theorem spend_public (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : Currents) (a : Assignment) (h : spend artifact i w currents = .ok a) :
    a.publicInputs = SaplingCircuitKind.spend.primary i := by
  unfold spend at h
  cases hrun : run artifact.system.rows (spendSeed artifact i w currents) <;>
    simp [hrun, Except.map] at h
  rw [← h]
  exact Assignment.publicInputs_forInput ..

end Zcash.Pools.Sapling.Circuit.WitnessFill
