module

public import Zcash.Pools.Sprout.Circuit.MultiEq

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.Sha256

open MultiEq (exec)

/-- The arithmetic semantics may depend on the trailing MultiEq row, but
    allocation bounds and validity of the bits do not. Keep these separate
    as each part is composed into the one archived scope. -/
structure Checked (s : Build) (q : MultiEq) (p : MultiEq.Program α)
    (bounds : Build → α → Prop) (pre : Lookup → Prop) (good sem : α → Lookup → Prop) : Prop where
  verified : MultiEq.Verified s q p pre good sem
  resultBounds : bounds (exec p s q).2 (exec p s q).1.1

namespace Checked

theorem pure {s : Build} {q : MultiEq} {a : α} {bounds pre good sem}
    (hb : bounds s a) (h : ∀ g, pre g → good a g ∧ sem a g) :
    Checked s q (Pure.pure a) bounds pre good sem :=
  ⟨MultiEq.Verified.pure h, hb⟩

theorem bind {s : Build} {q : MultiEq} {p : MultiEq.Program α} {k : α → MultiEq.Program β}
    {bounds bounds' pre good sem good' sem'} (hp : Checked s q p bounds pre good sem)
    (next : Checked (exec p s q).2 (exec p s q).1.2 (k (exec p s q).1.1)
      bounds' (good (exec p s q).1.1) good' (fun y g => sem (exec p s q).1.1 g → sem' y g))
    (keep : ∀ g h, (exec p s q).2.Agrees g h → sem (exec p s q).1.1 g → sem (exec p s q).1.1 h) :
    Checked s q (p >>= k) bounds' pre good' sem' :=
  ⟨hp.verified.bind next.verified keep, next.resultBounds⟩

theorem transition {s : Build} {q : MultiEq} {p : MultiEq.Program α}
    {bounds pre good sem} (h : Checked s q p bounds pre good sem)
    {a : α} {r : MultiEq} {t : Build} (run : exec p s q = ((a, r), t)) :
    bounds t a ∧ s.Extends t := by
  have hb := h.resultBounds
  have he := h.verified.extends
  rw [run] at hb he
  exact ⟨hb, he⟩

/-- Name the outputs of the first program without unfolding its witness
    allocation functions during a proof of the next program. -/
theorem bind_exec {s : Build} {q : MultiEq} {p : MultiEq.Program α} {k : α → MultiEq.Program β}
    {bounds bounds' pre good sem good' sem'} (hp : Checked s q p bounds pre good sem)
    {a : α} {r : MultiEq} {t : Build} (run : exec p s q = ((a, r), t))
    (next : Checked t r (k a) bounds' (good a) good' (fun y g => sem a g → sem' y g))
    (keep : ∀ g h, t.Agrees g h → sem a g → sem a h) :
    Checked s q (p >>= k) bounds' pre good' sem' := by
  refine hp.bind ?_ ?_
  · simpa only [run] using next
  · simpa only [run] using keep

theorem frame {s : Build} {q : MultiEq} {p : MultiEq.Program α} {bounds pre good sem}
    {ctx : Lookup → Prop}
    (h : Checked s q p bounds pre good sem)
    (keep : ∀ g h, s.Agrees g h → ctx g → ctx h) :
    Checked s q p bounds (fun g => pre g ∧ ctx g) (fun a g => good a g ∧ ctx g) sem := by
  refine ⟨⟨h.verified.extends, h.verified.fits, h.verified.scoped, ?_, ?_⟩, h.resultBounds⟩
  · intro g h1 hw hq hr ⟨hp, hc⟩ hb
    obtain ⟨hb', hd, hm⟩ := h.verified.sound g h1 hw hq hr hp hb
    exact ⟨hb', ⟨hd, hc⟩, hm⟩
  · intro hw hq hf hr ⟨hp, hc⟩ hb he
    obtain ⟨hf', hr', hb', he', hd, hm⟩ := h.verified.complete hw hq hf hr hp hb he
    exact ⟨hf', hr', hb', he', ⟨hd, keep _ _ (h.verified.extends.agrees hf) hc⟩, hm⟩

theorem adjust {s : Build} {q : MultiEq} {p : MultiEq.Program α}
    {bounds pre good sem bounds' pre' good' sem'} (h : Checked s q p bounds pre good sem)
    (hb : ∀ t a, bounds t a → bounds' t a) (hp : ∀ g, pre' g → pre g)
    (hg : ∀ a g, good a g → good' a g)
    (hm : ∀ a g, good a g → sem a g → sem' a g) : Checked s q p bounds' pre' good' sem' :=
  ⟨h.verified.consequence hp hg hm, hb _ _ h.resultBounds⟩

/-- Induction over the exact ordered monadic fold. Both Boolean validity and
    the delayed semantic relation are kept at each prefix. -/
theorem fold {s : Build} {q : MultiEq} {n : Nat} {init : α}
    {step : (i : Nat) → i < n → α → MultiEq.Program α}
    {bounds : Build → α → Prop} {good sem : Nat → α → Lookup → Prop}
    (initBounds : bounds s init) (initSem : ∀ g, good 0 init g → sem 0 init g)
    (next : ∀ i hi t r a, s.Extends t → bounds t a →
      Checked t r (step i hi a) bounds (good i a) (good (i + 1))
        (fun b g => sem i a g → sem (i + 1) b g))
    (keep : ∀ i, ∀ t a, s.Extends t → bounds t a →
      ∀ g h, t.Agrees g h → sem i a g → sem i a h) :
    Checked s q (Nat.fold n (fun i hi p => p >>= step i hi) (Pure.pure init))
      bounds (good 0 init) (good n) (sem n) := by
  let iterateFrom := fun (k : Nat) (hk : k ≤ n) =>
    Nat.fold k (fun i hi p => p >>= step i (by omega)) (Pure.pure init)
  have ih : ∀ k (hk : k ≤ n),
      Checked s q (iterateFrom k hk) bounds (good 0 init) (good k) (sem k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      unfold iterateFrom
      rw [Nat.fold_zero]
      exact Checked.pure initBounds (fun g hg => ⟨hg, initSem g hg⟩)
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      unfold iterateFrom
      rw [Nat.fold_succ]
      exact prev.bind (next _ _ _ _ _ prev.verified.extends prev.resultBounds)
        (keep _ _ _ prev.verified.extends prev.resultBounds)
  exact ih n (Nat.le_refl n)

end Checked
end Zcash.Pools.Sprout.Circuit.Sha256
