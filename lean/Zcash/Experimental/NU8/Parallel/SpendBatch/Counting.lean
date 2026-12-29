module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- Ordered raw draws, including zero and repeats. For the worker `N = 2^128`:
    the 16 bytes encode one little-endian integer in this interval. -/
abbrev Draws (N m : Nat) := Fin m → Fin N

def AdmissiblePrior (prior : Draws N h) : Prop :=
  (∀ i, (prior i).val ≠ 0) ∧ Function.Injective prior

def Allowed (prior : Draws N h) (z : Fin N) : Prop :=
  z.val ≠ 0 ∧ ∀ i, z ≠ prior i

/-- The current block passes the worker's checks without resampling. -/
def Admitted (prior : Draws N h) (x : Draws N m) : Prop :=
  (∀ j, Allowed prior (x j)) ∧ Function.Injective x

/-- After a successful allocation, the same invariant holds for the extended
    group history; the next chunk must check against all of it. -/
theorem admitted_append (prior : Draws N h) (x : Draws N m) :
    AdmissiblePrior (Fin.addCases prior x) ↔ AdmissiblePrior prior ∧ Admitted prior x := by
  constructor
  · intro ⟨nz, inj⟩
    refine ⟨⟨fun i => ?_, fun i j eq => ?_⟩, fun j => ⟨?_, fun i eq => ?_⟩,
      fun i j eq => ?_⟩
    · simpa using nz (Fin.castAdd m i)
    · have eq' : (Fin.castAdd m i) = Fin.castAdd m j := inj (by simpa using eq)
      exact Fin.castAdd_inj.mp eq'
    · simpa using nz (Fin.natAdd h j)
    · have eq' : Fin.natAdd h j = Fin.castAdd m i := inj (by simpa using eq)
      have := congrArg Fin.val eq'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · have eq' : Fin.natAdd h i = Fin.natAdd h j := inj (by simpa using eq)
      apply Fin.ext
      have := congrArg Fin.val eq'
      simp only [Fin.val_natAdd] at this
      omega
  · intro ⟨⟨nz, oldInj⟩, ok, newInj⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · refine Fin.addCases ?_ ?_ i
      · intro a; simpa using nz a
      · intro a; simpa using (ok a).1
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> simp only [Fin.addCases_left, Fin.addCases_right]
      · exact fun eq => congrArg (Fin.castAdd m) (oldInj eq)
      · exact fun eq => ((ok b).2 a eq.symm).elim
      · exact fun eq => ((ok a).2 b eq).elim
      · exact fun eq => congrArg (Fin.natAdd h) (newInj eq)

/-- Exact number of outcomes satisfying an event in a finite space. -/
noncomputable def eventCount {α : Type*} [Finite α] (event : α → Prop) : Nat :=
  Nat.card {x // event x}

theorem eventCount_mono {α : Type*} [Finite α] {e f : α → Prop}
    (implies : ∀ x, e x → f x) : eventCount e ≤ eventCount f :=
  Nat.card_le_card_of_injective (fun x : {x // e x} => (⟨x.val, implies x.val x.property⟩ : {x // f x}))
    (fun _ _ eq => Subtype.ext (congrArg (fun y : {x // f x} => y.val) eq))

/-- Raw sample count for independent, uniform coordinates. -/
theorem raw_count (N m : Nat) : Nat.card (Draws N m) = N ^ m := by
  simp

/-- Uniform probability on the raw vectors. Probabilities are interpreted only
    for nonempty sample spaces, as in the actual worker's domain `N = 2^128`. -/
noncomputable def rawProbability {N m : Nat} (event : Draws N m → Prop) : ℚ :=
  (eventCount event : ℚ) / (N : ℚ) ^ m

theorem rawProbability_mono {N m : Nat} {e f : Draws N m → Prop}
    (implies : ∀ x, e x → f x) : rawProbability e ≤ rawProbability f :=
  div_le_div_of_nonneg_right (by exact_mod_cast eventCount_mono implies) (by positivity)

private theorem allowed_count (prior : Draws N h) (old : AdmissiblePrior prior) (pos : 0 < N) :
    Nat.card {z // Allowed prior z} = N - (h + 1) := by
  classical
  let zero : Fin N := ⟨0, pos⟩
  let used : Finset (Fin N) := Finset.univ.map ⟨prior, old.2⟩
  have zeroNotUsed : zero ∉ used := by
    simp only [used, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rintro ⟨i, eq⟩
    exact old.1 i (congrArg Fin.val eq)
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (insert zero used)ᶜ]
  · rw [Finset.card_compl, Finset.card_insert_of_notMem zeroNotUsed]
    simp [used]
  · intro z
    simp only [Finset.mem_compl, Finset.mem_insert, not_or, used, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, not_exists, Allowed]
    exact and_congr (not_congr ⟨congrArg Fin.val, fun eq => Fin.ext (show z.val = zero.val from eq)⟩)
      (forall_congr' fun _ => ne_comm)

private def admittedEquiv (prior : Draws N h) (m : Nat) :
    {x : Draws N m // Admitted prior x} ≃ (Fin m ↪ {z // Allowed prior z}) where
  toFun x := ⟨fun i => ⟨x.val i, x.property.1 i⟩, fun _ _ eq => x.property.2 (congrArg Subtype.val eq)⟩
  invFun f := ⟨fun i => (f i).val, fun i => (f i).property, fun _ _ eq => f.injective (Subtype.ext eq)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sampling one block and requiring its checks to pass gives the falling
    factorial `A * (A-1) * ... * (A-m+1)`, where `A = N - (h+1)`. It does
    not give the `m`th power of any per-coordinate count. -/
theorem admitted_count (prior : Draws N h) (old : AdmissiblePrior prior) (pos : 0 < N) (m : Nat) :
    eventCount (Admitted prior : Draws N m → Prop) = (N - (h + 1)).descFactorial m := by
  classical
  rw [eventCount, Nat.card_congr (admittedEquiv prior m), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, ← Nat.card_eq_fintype_card, allowed_count prior old pos, Fintype.card_fin]

/-- A fixed admissible history leaves some current vectors, including the
    last possible distinct extension when `h + m = N - 1`. -/
theorem admitted_nonempty (prior : Draws N h) (old : AdmissiblePrior prior) (room : h + m < N) :
    ∃ x : Draws N m, Admitted prior x := by
  have pos : 0 < eventCount (Admitted prior : Draws N m → Prop) := by
    rw [admitted_count prior old (by omega)]
    exact Nat.descFactorial_pos.mpr (by omega)
  obtain ⟨⟨x⟩, _⟩ := Nat.card_pos_iff.mp pos
  exact ⟨x.val, x.property⟩

/-- Admitted probability is the uniform relative count on surviving raw
    samples, not a product of independent laws after the checks. -/
noncomputable def admittedProbability {N h m : Nat} (prior : Draws N h)
    (event : Draws N m → Prop) : ℚ :=
  (eventCount (fun x => Admitted prior x ∧ event x) : ℚ) / (eventCount (Admitted prior : Draws N m → Prop) : ℚ)

theorem admittedProbability_eq_conditional (prior : Draws N h) (old : AdmissiblePrior prior)
    (room : h + m < N) (event : Draws N m → Prop) :
    0 < rawProbability (Admitted prior : Draws N m → Prop) ∧
    admittedProbability prior event =
      rawProbability (fun x => Admitted prior x ∧ event x) / rawProbability (Admitted prior : Draws N m → Prop) := by
  have denom : 0 < (N : ℚ) ^ m := pow_pos (by exact_mod_cast (show 0 < N by omega)) _
  simp only [admittedProbability, rawProbability]
  refine ⟨div_pos ?_ denom, (div_div_div_cancel_right₀ denom.ne' _ _).symm⟩
  rw [admitted_count prior old (by omega)]
  exact_mod_cast Nat.descFactorial_pos.mpr (show m ≤ N - (h + 1) by omega)

/-- A successful vector has at most one completion once its non-pivot
    coordinates have been fixed. This is proved by the equation layer. -/
def OneCompletion {N m : Nat} (pivot : Fin m) (good : Draws N m → Prop) : Prop :=
  ∀ x y, good x → good y → (∀ j, j ≠ pivot → x j = y j) → x = y

private theorem dropPivot_injective {N m : Nat} {pivot : Fin (m + 1)} {good : Draws N (m + 1) → Prop}
    (unique : OneCompletion pivot good) :
    Function.Injective (fun x : {x // good x} => fun j => x.val (pivot.succAbove j)) := by
  intro x y eq
  apply Subtype.ext (unique x.val y.val x.property y.property ?_)
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrFun eq k

/-- With one coordinate free, the map to the other coordinates is injective
    on successful outcomes. There are only `N^m` such raw projections. -/
theorem raw_completion_count_le {N m : Nat} {pivot : Fin (m + 1)} {good : Draws N (m + 1) → Prop}
    (unique : OneCompletion pivot good) : eventCount good ≤ N ^ m := by
  rw [← raw_count]
  exact Nat.card_le_card_of_injective _ (dropPivot_injective unique)

/-- The fixed-coordinate injection on admitted successes has a smaller target:
    the projections still avoid zero, the entire history and one another. -/
theorem admitted_completion_count_le {N h m : Nat} (prior : Draws N h) {pivot : Fin (m + 1)}
    {good : Draws N (m + 1) → Prop} (unique : OneCompletion pivot good) :
    eventCount (fun x => Admitted prior x ∧ good x) ≤ eventCount (Admitted prior : Draws N m → Prop) :=
  Nat.card_le_card_of_injective
    (fun x : {x // Admitted prior x ∧ good x} =>
      (⟨fun i => x.val (pivot.succAbove i), fun i => x.property.1.1 (pivot.succAbove i),
        fun _ _ eq => Fin.succAbove_right_injective (x.property.1.2 eq)⟩ : {x : Draws N m // Admitted prior x}))
    (fun _ _ eq => dropPivot_injective (fun x y hx hy => unique x y hx.2 hy.2) (congrArg Subtype.val eq))

/-- Single-attempt probability of a successful equation on raw draws. This
    stays an upper bound when operational exits can only remove successes. -/
theorem raw_completion_le {N m : Nat} {pivot : Fin m} {good : Draws N m → Prop}
    (unique : OneCompletion pivot good) : rawProbability good ≤ 1 / (N : ℚ) := by
  cases m with
  | zero => exact Fin.elim0 pivot
  | succ n =>
    change (eventCount good : ℚ) / (N : ℚ) ^ (n + 1) ≤ _
    calc
      _ ≤ (N : ℚ) ^ n / (N : ℚ) ^ (n + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast raw_completion_count_le unique) (by positivity)
      _ = 1 / (N : ℚ) := by
        by_cases nz : (N : ℚ) = 0
        · simp [nz]
        · rw [pow_succ, mul_comm, div_mul_cancel_right₀ (pow_ne_zero n nz), one_div]

/-- Unconditional acceptance error: vectors rejected by the draw checks
    do not contribute to the numerator (and are not retried). -/
theorem raw_falseAccept_le (prior : Draws N h) {pivot : Fin m} {good : Draws N m → Prop}
    (unique : OneCompletion pivot good) :
    rawProbability (fun x => Admitted prior x ∧ good x) ≤ 1 / (N : ℚ) :=
  (rawProbability_mono fun _ hit => hit.2).trans (raw_completion_le unique)

/-- Conditional acceptance error given the fixed prior and current draw
    checks passing. The factor `N - h - m` is the number of permissible
    completions in each admissible fixed-coordinate fiber. -/
theorem admitted_falseAccept_le {N h m : Nat} (prior : Draws N h) (old : AdmissiblePrior prior)
    (room : h + m < N) {pivot : Fin m} {good : Draws N m → Prop} (unique : OneCompletion pivot good) :
    admittedProbability prior good ≤ 1 / ((N - h - m : Nat) : ℚ) := by
  cases m with
  | zero => exact Fin.elim0 pivot
  | succ n =>
    have pos : 0 < N := by omega
    have factor : N - (h + 1) - n = N - h - (n + 1) := by omega
    have nonzero : (((N - (h + 1)).descFactorial n : Nat) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show n ≤ N - (h + 1) by omega)).ne'
    unfold admittedProbability
    calc
      _ ≤ (eventCount (Admitted prior : Draws N n → Prop) : ℚ) /
          (eventCount (Admitted prior : Draws N (n + 1) → Prop) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast admitted_completion_count_le prior unique) (by positivity)
      _ = _ := by
        rw [admitted_count prior old pos n, admitted_count prior old pos (n + 1), Nat.descFactorial_succ,
          factor, Nat.cast_mul, div_mul_cancel_right₀ nonzero, one_div]

end Zcash.Experimental.NU8.Parallel.SpendBatch
