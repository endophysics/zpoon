module

public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- Sequence a suspended computation, propagating its failure unchanged. -/
def Plan.bind (p : Plan α) (f : α → Plan β) : Plan β :=
  match p with
  | .done (.error e) => .done (.error e)
  | .done (.ok a) => f a
  | .attempt c next => .attempt c (next.bind f)
  | .hash s a input k => .hash s a input (fun output => (k output).bind f)
  | .verify t k => .verify t (fun b => (k b).bind f)

theorem Runs_bind_iff (p : Plan α) (f : α → Plan β)
    (events : List Event) (result : Except Failure β) :
    Runs (p.bind f) events result ↔
      (∃ e, Runs p events (.error e) ∧ result = .error e) ∨
      (∃ a pre suf, events = pre ++ suf ∧
        Runs p pre (.ok a) ∧ Runs (f a) suf result) := by
  induction p generalizing events result with
  | done r =>
    cases r with
    | error e =>
      simp only [Plan.bind]
      constructor
      · intro h
        cases h
        exact Or.inl ⟨e, .done, rfl⟩
      · intro h
        rcases h with ⟨_, h, he⟩ | ⟨_, _, _, _, h, _⟩
        · cases h
          subst result
          exact .done
        · cases h
    | ok a =>
      simp only [Plan.bind]
      constructor
      · intro h
        exact Or.inr ⟨a, [], events, rfl, .done, h⟩
      · intro h
        rcases h with ⟨_, h, _⟩ | ⟨_, _, _, he, h, hr⟩
        · cases h
        · cases h
          simpa using he ▸ hr
  | attempt c next ih =>
    simp only [Plan.bind]
    constructor
    · intro h
      cases h with
      | attempt h =>
        rcases (ih _ _).mp h with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
        · exact Or.inl ⟨e, .attempt hp, he⟩
        · exact Or.inr ⟨a, .attempt c :: pre, suf, by simp [hs], .attempt hp, hf⟩
    · intro h
      rcases h with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
      · cases hp with
        | attempt hp => exact .attempt ((ih _ _).mpr (Or.inl ⟨e, hp, he⟩))
      · cases hp with
        | attempt hp =>
          simp only [List.cons_append] at hs
          subst events
          exact .attempt ((ih _ _).mpr (Or.inr ⟨a, _, _, rfl, hp, hf⟩))
  | hash s alg input k ih =>
    simp only [Plan.bind]
    constructor
    · intro h
      cases h with
      | hash hw hr =>
        rcases (ih _ _ _).mp hr with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
        · exact Or.inl ⟨e, .hash hw hp, he⟩
        · exact Or.inr ⟨a, .hash s alg input _ :: pre, suf, by simp [hs], .hash hw hp, hf⟩
    · intro h
      rcases h with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
      · cases hp with
        | hash hw hp => exact .hash hw ((ih _ _ _).mpr (Or.inl ⟨e, hp, he⟩))
      · cases hp with
        | hash hw hp =>
          simp only [List.cons_append] at hs
          subst events
          exact .hash hw ((ih _ _ _).mpr (Or.inr ⟨a, _, _, rfl, hp, hf⟩))
  | verify t k ih =>
    simp only [Plan.bind]
    constructor
    · intro h
      cases h with
      | verify hw hr =>
        rcases (ih _ _ _).mp hr with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
        · exact Or.inl ⟨e, .verify hw hp, he⟩
        · exact Or.inr ⟨a, .verify t _ _ :: pre, suf, by simp [hs], .verify hw hp, hf⟩
    · intro h
      rcases h with ⟨e, hp, he⟩ | ⟨a, pre, suf, hs, hp, hf⟩
      · cases hp with
        | verify hw hp => exact .verify hw ((ih _ _ _).mpr (Or.inl ⟨e, hp, he⟩))
      · cases hp with
        | verify hw hp =>
          simp only [List.cons_append] at hs
          subst events
          exact .verify hw ((ih _ _ _).mpr (Or.inr ⟨a, _, _, rfl, hp, hf⟩))

end Zcash.Pools.Transparent.Script.VM
