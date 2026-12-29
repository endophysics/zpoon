module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Counting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open scoped BigOperators

private abbrev Cause (h : Nat) {m : Nat} (p : Fin m) := Option (Fin h ⊕ Fin p.val)

/-- The witnesses at a coordinate are zero, a match in the fixed history,
    or a match at a strictly earlier coordinate of this block. -/
private def violation (prior : Draws N h) (p : Fin m) : Cause h p → Draws N m → Prop
  | none, x => (x p).val = 0
  | some (.inl i), x => x p = prior i
  | some (.inr i), x => x ⟨i.val, i.isLt.trans p.isLt⟩ = x p

private theorem not_admitted_iff (prior : Draws N h) (x : Draws N m) :
    ¬ Admitted prior x ↔ ∃ w : Σ p : Fin m, Cause h p, violation prior w.1 w.2 x := by
  constructor
  · intro aborted
    by_contra absent
    apply aborted
    refine ⟨fun p => ⟨fun zero => absent ⟨⟨p, none⟩, zero⟩,
      fun i eq => absent ⟨⟨p, some (.inl i)⟩, eq⟩⟩, ?_⟩
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with earlier | earlier
    · exact absent ⟨⟨j, some (.inr ⟨i.val, earlier⟩)⟩, eq⟩
    · exact absent ⟨⟨i, some (.inr ⟨j.val, earlier⟩)⟩, eq.symm⟩
  · rintro ⟨⟨p, cause⟩, hit⟩ ⟨ok, inj⟩
    cases cause with
    | none => exact (ok p).1 hit
    | some earlier =>
      cases earlier with
      | inl i => exact (ok p).2 i hit
      | inr i => exact i.isLt.ne (congrArg Fin.val (inj hit))

private theorem violation_unique (prior : Draws N h) (p : Fin m) (cause : Cause h p) :
    OneCompletion p (violation prior p cause) := by
  intro x y vx vy agree
  funext j
  by_cases ne : j ≠ p
  · exact agree j ne
  · have eq : j = p := not_ne_iff.mp ne
    subst j
    cases cause with
    | none => exact Fin.ext (vx.trans vy.symm)
    | some earlier =>
      cases earlier with
      | inl i => exact vx.trans vy.symm
      | inr i =>
        let k : Fin m := ⟨i.val, i.isLt.trans p.isLt⟩
        have distinct : k ≠ p := fun eq => i.isLt.ne (congrArg Fin.val eq)
        exact vx.symm.trans ((agree k distinct).trans vy)

private theorem eventCount_union_le {α β : Type*} [Finite α] [Fintype β] (e : β → α → Prop) :
    eventCount (fun x => ∃ i, e i x) ≤ ∑ i, eventCount (e i) := by
  classical
  let (i : β) : Fintype {x // e i x} := Fintype.ofFinite _
  simp only [eventCount, ← Nat.card_sigma]
  let witness (x : {x // ∃ i, e i x}) : Σ i, {x // e i x} :=
    ⟨x.property.choose, ⟨x.val, x.property.choose_spec⟩⟩
  exact Nat.card_le_card_of_injective witness
    (fun _ _ eq => Subtype.ext (congrArg (fun w : Σ i, {x // e i x} => w.2.val) eq))

private theorem cause_count (h m : Nat) :
    Fintype.card (Σ p : Fin m, Cause h p) = m * (h + 1) + m * (m - 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Cause, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  simp_rw [show ∀ p : Fin m, h + p.val + 1 = (h + 1) + p.val from fun _ => add_right_comm ..]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change m * (h + 1) + (∑ p : Fin m, p.val) = _
  exact congrArg (fun z => m * (h + 1) + z)
    ((Fin.sum_univ_eq_sum_range (fun i : Nat => i) m).trans (Finset.sum_range_id m))

/-- The zero/duplicate abort union bound for one raw allocation. This is
    an operational probability, separate from acceptance error. A repeat
    within the current block is counted once per unordered pair, at the
    later coordinate. No independence of the abort events is used. -/
theorem raw_drawAbort_le {N h m : Nat} (prior : Draws N h) (pos : 0 < N) :
    rawProbability (fun x : Draws N m => ¬ Admitted prior x) ≤
      ((m * (h + 1) + m * (m - 1) / 2 : Nat) : ℚ) / (N : ℚ) := by
  cases m with
  | zero =>
    have : IsEmpty {x : Draws N 0 // ¬ Admitted prior x} :=
      ⟨fun x => x.property ⟨fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩⟩
    simp [rawProbability, eventCount]
  | succ n =>
    let bad (w : Σ p : Fin (n + 1), Cause h p) : Draws N (n + 1) → Prop := violation prior w.1 w.2
    have bound : eventCount (fun x : Draws N (n + 1) => ¬ Admitted prior x) ≤
        ((n + 1) * (h + 1) + (n + 1) * (n + 1 - 1) / 2) * N ^ n :=
      calc
        _ ≤ eventCount (fun x => ∃ w, bad w x) := eventCount_mono fun x => (not_admitted_iff prior x).mp
        _ ≤ ∑ w, eventCount (bad w) := eventCount_union_le bad
        _ ≤ ∑ _w : Σ p : Fin (n + 1), Cause h p, N ^ n :=
          Finset.sum_le_sum fun w _ => raw_completion_count_le (violation_unique prior w.1 w.2)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change Fintype.card (Σ p : Fin (n + 1), Cause h p) * N ^ n = _
          rw [cause_count]
    have nz : (N : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    unfold rawProbability
    calc
      _ ≤ ((((n + 1) * (h + 1) + (n + 1) * (n + 1 - 1) / 2) * N ^ n : Nat) : ℚ) /
          (N : ℚ) ^ (n + 1) := div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)
      _ = _ := by
        push_cast only [Nat.cast_mul, Nat.cast_pow] -- keep the integer pair count intact
        rw [pow_succ, mul_comm ((N : ℚ) ^ n) (N : ℚ), mul_div_mul_right _ _ (pow_ne_zero n nz)]

end Zcash.Experimental.NU8.Parallel.SpendBatch
