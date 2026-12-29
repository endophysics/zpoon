module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Experiment
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open scoped BigOperators

structure NativeSample (s : Opportunity) where
  /-- Conceptual raw block in the native experiment, not an exported receipt. -/
  raw : s.Raw
  operations : Operations
  reply : SamplerReply
  /-- Actual issued operation, including the owning plan, generation and
      ordered members. Even a lost response has an issued operation. -/
  issued : ChunkSite

/-- The native equation/decoder/allocation correspondence is a boundary,
    not proved by the ideal finite experiment. Operational faults which
    agree with the model are not native-equation mismatches. -/
def NativeSample.Matches (actual : NativeSample s) : Prop :=
  actual.issued = s.site ∧ actual.reply = s.evaluate actual.raw actual.operations

structure Observation where
  opportunity : Opportunity
  sample : NativeSample opportunity

/-- A false positive is a concrete property of the original chunk and the
    aggregate bit. It is not a universal premise about the verifier. -/
def Observation.Bad (o : Observation) : Prop :=
  o.sample.reply.verdict = .ok true ∧ o.opportunity.members.all Member.individual ≠ true

def TranscriptBad (observations : List Observation) : Prop := ∃ o ∈ observations, o.Bad

/-- At one reachable transcript a frozen opportunity sees a uniform raw
    vector together with a uniform auxiliary ticket. The actual sample may
    be any function of the two, allowing correlation with provider errors
    or native mismatch. This is a declared coupling/realization model, not
    a theorem about the operating system. -/
structure CoupledAttempt where
  opportunity : Opportunity
  auxiliary : Nat
  actual : opportunity.Raw × Fin (auxiliary + 1) → NativeSample opportunity

abbrev CoupledAttempt.World (a : CoupledAttempt) := a.opportunity.Raw × Fin (a.auxiliary + 1)

def CoupledAttempt.observation (a : CoupledAttempt) (w : a.World) : Observation :=
  ⟨a.opportunity, a.actual w⟩

def CoupledAttempt.Deviation (a : CoupledAttempt) (w : a.World) : Prop := (a.actual w).raw ≠ w.1

def CoupledAttempt.Mismatch (a : CoupledAttempt) (w : a.World) : Prop := ¬ (a.actual w).Matches

noncomputable def eventIndicator (e : Prop) : ℚ := by
  classical
  exact if e then 1 else 0

noncomputable def CoupledAttempt.probability (a : CoupledAttempt) (event : a.World → Prop) : ℚ :=
  𝔼 w, eventIndicator (event w)

private theorem eventIndicator_bounds (e : Prop) : 0 ≤ eventIndicator e ∧ eventIndicator e ≤ 1 := by
  unfold eventIndicator
  split <;> norm_num

private theorem eventIndicator_nonneg (e : Prop) : 0 ≤ eventIndicator e := (eventIndicator_bounds e).1

private theorem expect_le {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem raw_average {m : Nat} (e : Draws coefficientSpace m → Prop) :
    (𝔼 x, eventIndicator (e x)) = rawProbability e := by
  classical
  have card : eventCount e = (Finset.univ.filter e).card := by
    rw [eventCount, Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  rw [Fintype.expect_eq_sum_div_card, rawProbability, card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]
  congr 1
  simp [eventIndicator]

/-- Marginalizing out the auxiliary ticket gives exactly the independent
    raw-source law, even though the actual worker behavior may depend on it. -/
theorem CoupledAttempt.raw_marginal (a : CoupledAttempt) (e : a.opportunity.Raw → Prop) :
    a.probability (fun w => e w.1) = rawProbability e := by
  unfold CoupledAttempt.probability
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simpa only [Fintype.expect_const] using raw_average e

/-- Same marginal over the byte streams supplied to the worker before any
    zero/duplicate screening. The first low limb is decoded little-endian. -/
theorem CoupledAttempt.byte_marginal (a : CoupledAttempt) (e : a.opportunity.Raw → Prop) :
    a.probability (fun w => e w.1) =
      (eventCount (fun bytes => e (byteDrawsEquiv a.opportunity.drawCount bytes)) : ℚ) /
        (Nat.card (Fin a.opportunity.drawCount → Fin 16 → Fin 256) : ℚ) :=
  (a.raw_marginal e).trans (rawProbability_eq_byte_count e)

/-- No independence between the two failure terms and the ideal event is
    required. Both are explicitly charged at each conditional opportunity. -/
theorem CoupledAttempt.false_accept_le (a : CoupledAttempt) :
    a.probability (fun w => (a.observation w).Bad) ≤
      1 / (coefficientSpace : ℚ) + a.probability a.Deviation + a.probability a.Mismatch := by
  calc
    _ ≤ a.probability (fun w => a.opportunity.idealFalseAccept w.1) +
          a.probability a.Deviation + a.probability a.Mismatch := by
      simp only [CoupledAttempt.probability, ← Finset.expect_add_distrib]
      apply expect_le
      intro w
      have subset : (a.observation w).Bad →
          a.opportunity.idealFalseAccept w.1 ∨ a.Deviation w ∨ a.Mismatch w := by
        intro bad
        by_cases dev : a.Deviation w
        · exact Or.inr (Or.inl dev)
        by_cases mis : a.Mismatch w
        · exact Or.inr (Or.inr mis)
        have raw : (a.actual w).raw = w.1 := not_not.mp dev
        have matched : (a.actual w).Matches := not_not.mp mis
        have yes : (a.opportunity.evaluate w.1 (a.actual w).operations).verdict = .ok true := by
          rw [← raw, ← matched.2]
          exact bad.1
        exact Or.inl (a.opportunity.positive_falseAccept yes bad.2)
      by_cases good : (a.observation w).Bad
      · rcases subset good with h | h | h <;>
          simp only [eventIndicator, ite_eq_left good, ite_eq_left h] <;> split_ifs <;> norm_num
      · have u := eventIndicator_nonneg (a.opportunity.idealFalseAccept w.1)
        have v := eventIndicator_nonneg (a.Deviation w)
        have m := eventIndicator_nonneg (a.Mismatch w)
        simpa [eventIndicator, good] using add_nonneg (add_nonneg u v) m
    _ ≤ _ := by
      rw [a.raw_marginal]
      exact add_le_add (add_le_add a.opportunity.raw_false_accept_le le_rfl) le_rfl

/-- Adaptive finite attempt tree. Choosing a child can depend on the whole
    preceding transcript. Starting over uses another `step`; neither a
    failed exchange nor a restart replenishes the global budget. -/
inductive Session : Nat → Type where
  | stop : Session budget
  | step (a : CoupledAttempt) (next : a.World → Session budget) : Session (budget + 1)

noncomputable def Session.probability : Session budget → (List Observation → Prop) → ℚ
  | .stop, event => eventIndicator (event [])
  | .step a next, event => 𝔼 w, (next w).probability (fun rest => event (a.observation w :: rest))

/-- These are per-transcript upper bounds on the probabilities of the two
    boundary deviations in the coupled law. They are assumptions about the
    conditional actual law, not consequences of the `os-after-freeze` label. -/
def Session.Realizes (δ μ : ℚ) : Session budget → Prop
  | .stop => True
  | .step a next => a.probability a.Deviation ≤ δ ∧ a.probability a.Mismatch ≤ μ ∧
      ∀ w, (next w).Realizes δ μ

inductive Session.Trace : Session budget → List Observation → Prop where
  | stop : Trace (.stop : Session budget) []
  | step (a : CoupledAttempt) (next : a.World → Session budget) (w : a.World)
      (tail : Trace (next w) rest) : Trace (.step a next) (a.observation w :: rest)

theorem Session.Trace.length_le (trace : Session.Trace (budget := B) s observations) :
    observations.length ≤ B := by
  induction trace with
  | stop => simp
  | step _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem Session.probability_mono (s : Session budget) {e f : List Observation → Prop}
    (subset : ∀ trace, e trace → f trace) : s.probability e ≤ s.probability f := by
  induction s generalizing e f with
  | stop =>
    change eventIndicator (e []) ≤ eventIndicator (f [])
    by_cases h : e []
    · simp [eventIndicator, h, subset [] h]
    · simpa only [eventIndicator, ite_eq_right h] using eventIndicator_nonneg (f [])
  | step a next ih => exact expect_le fun w => ih w (fun t => subset (a.observation w :: t))

private theorem Session.probability_true (s : Session budget) : s.probability (fun _ => True) = 1 := by
  induction s with
  | stop => simp [Session.probability, eventIndicator]
  | step _ _ ih => simp [Session.probability, ih]

private theorem Session.probability_prefix_bad (s : Session budget) (o : Observation) :
    s.probability (fun r => TranscriptBad (o :: r)) ≤ eventIndicator o.Bad + s.probability TranscriptBad := by
  have spec (r : List Observation) : TranscriptBad (o :: r) ↔ o.Bad ∨ TranscriptBad r := by
    simp only [TranscriptBad, List.mem_cons]
    simp [or_and_right, exists_or]
  by_cases h : o.Bad
  · have eq : (fun r => TranscriptBad (o :: r)) = (fun _ => True) := funext fun r =>
      propext ((spec r).trans (by simp [h]))
    have nonneg : 0 ≤ s.probability TranscriptBad := by
      have bot : s.probability (fun _ => False) = 0 := by
        induction s with
        | stop => simp [Session.probability, eventIndicator]
        | step a next ih => simp [Session.probability, ih]
      rw [← bot]
      exact s.probability_mono fun _ impossible => impossible.elim
    rw [eq, s.probability_true]
    simpa [eventIndicator, h] using nonneg
  · have eq : (fun r => TranscriptBad (o :: r)) = TranscriptBad := funext fun r =>
      propext ((spec r).trans (by simp [h]))
    simp [eq, eventIndicator, h]

/-- Every path has at most `B` aggregate opportunities, including failed
    allocations and restarts. Adaptive choice of the next frozen input is
    allowed; only the declared bounds at its own conditional law are used. -/
theorem Session.false_accept_le (s : Session B) {δ μ : ℚ} (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μ)
    (realizes : s.Realizes δ μ) :
    s.probability TranscriptBad ≤ (B : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ) := by
  induction s with
  | @stop b =>
    simp only [Session.probability, TranscriptBad, List.not_mem_nil, false_and, exists_false,
      eventIndicator, ite_false]
    positivity
  | @step b a next ih =>
    obtain ⟨dev, mis, models⟩ := realizes
    let cost : ℚ := 1 / (coefficientSpace : ℚ) + δ + μ
    have localBound : a.probability (fun w => (a.observation w).Bad) ≤ cost :=
      a.false_accept_le.trans (add_le_add (add_le_add le_rfl dev) mis)
    calc
      _ ≤ (𝔼 w : a.World, (eventIndicator (a.observation w).Bad + (b : ℚ) * cost)) := by
        exact expect_le fun w => ((next w).probability_prefix_bad (a.observation w)).trans
          (add_le_add le_rfl (ih w (models w)))
      _ = a.probability (fun w => (a.observation w).Bad) + (b : ℚ) * cost := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
        rfl
      _ ≤ cost + (b : ℚ) * cost := add_le_add localBound le_rfl
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]

end Zcash.Experimental.NU8.Parallel.SpendBatch
