module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Residual
public import Zcash.Experimental.NU8.Parallel.SpendBatch.Scalar

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Pools.Orchard.Statement (Point scalarOfInt)
open Zcash.Primitives
open scoped BigOperators

/-- The order on the domain is the order of the frozen chunk, not a
set of distinct messages or a set of distinct points. -/
noncomputable def weightedSum {n : Nat} (E : Fin n → Point) (z : Fin n → Coefficient) : Point :=
  Pallas.fromSW (∑ i, (z i).val • Pallas.toSW (E i))

@[simp] theorem toSW_weightedSum {n : Nat} (E : Fin n → Point) (z : Fin n → Coefficient) :
    Pallas.toSW (weightedSum E z) = ∑ i, (z i).val • Pallas.toSW (E i) :=
  Pallas.toSW_fromSW _

/-- `reddsa` 0.6.1's signed MSM for a SpendAuth-only queue. The Binding
coefficient is zero. `scalarOfInt` reduces the signed integer lifts modulo the
Pallas order, including for the products of coefficients with S and c. The VK
terms precede the R terms, as in the actual MSM input. -/
noncomputable def signedMSM (xs : List Member) (d : Fin xs.length → RedPallas.DecodedInputs)
    (z : Fin xs.length → Coefficient) : Point :=
  let term (a : Int) (p : Point) := Pallas.toSW (Pallas.group.scale (scalarOfInt a) p)
  Pallas.fromSW (
    term (-(↑(∑ i, (z i).val * (d i).scalar.val) : Int)) Pallas.spendBase +
    term 0 Pallas.randomnessBase +
    (∑ i, term (↑((z i).val * xs[i.val].challenge) : Int) (d i).key) +
    (∑ i, term ((z i).val : Int) (d i).nonce))

theorem weightedSum_eq_signedMSM (xs : List Member)
    (d : Fin xs.length → RedPallas.DecodedInputs) (z : Fin xs.length → Coefficient) :
    weightedSum (fun i => Pallas.fromSW (xs[i.val].decodedResidual (d i))) z = signedMSM xs d z := by
  apply Pallas.toSW_injective
  rw [toSW_weightedSum]
  simp only [signedMSM, Pallas.toSW_fromSW, Pallas.toSW_scaleInt, neg_zsmul,
    natCast_zsmul, zero_zsmul, add_zero]
  have expand (i : Fin xs.length) :
      (z i).val • xs[i.val].decodedResidual (d i) =
        -(((z i).val * (d i).scalar.val) • Pallas.toSW Pallas.spendBase) +
          (z i).val • Pallas.toSW (d i).nonce +
          ((z i).val * xs[i.val].challenge) • Pallas.toSW (d i).key := by
    simp only [Member.decodedResidual, smul_add, smul_neg, smul_smul]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_smul]
  exact add_right_comm _ _ _

/-- Keeping every other draw fixed leaves at most one completion at the
selected nonidentity residual. Draw screening is not needed for this lemma. -/
theorem one_completion {n : Nat} {E : Fin n → Point} {x y : Fin n → Coefficient}
    (j : Fin n) (nonzero : E j ≠ .identity) (hx : weightedSum E x = .identity)
    (hy : weightedSum E y = .identity) (off : ∀ i, i ≠ j → x i = y i) : x = y := by
  have totals : (∑ i, (x i).val • Pallas.toSW (E i)) = ∑ i, (y i).val • Pallas.toSW (E i) := by
    rw [← toSW_weightedSum, ← toSW_weightedSum, hx, hy]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at totals
  have others :
      (∑ i ∈ Finset.univ.erase j, (x i).val • Pallas.toSW (E i)) =
        ∑ i ∈ Finset.univ.erase j, (y i).val • Pallas.toSW (E i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [off i (Finset.ne_of_mem_erase hi)]
  rw [others] at totals
  have atPivot := coefficient_nsmul_injective (mt (Pallas.toSW_eq_zero (E j)).mp nonzero)
    (add_right_cancel totals)
  funext i
  by_cases same : i = j
  · simpa only [same] using atPivot
  · exact off i same

/-- Completed pure algebraic verdict. A malformed member rejects regardless
of the coefficients; a separate operational model accounts for the consumed
prefix, allocation/entropy failures, and unexpected RNG calls. -/
def chunkEquation (xs : List Member) (z : Fin xs.length → Coefficient) : Prop :=
  ∃ E, (∀ i : Fin xs.length, xs[i.val].residual = some (E i)) ∧ weightedSum E z = .identity

theorem chunkEquation_iff_signedMSM {xs : List Member} {z : Fin xs.length → Coefficient} :
    chunkEquation xs z ↔ ∃ d : Fin xs.length → RedPallas.DecodedInputs,
      (∀ i : Fin xs.length, xs[i.val].decode = some (d i)) ∧ signedMSM xs d z = .identity := by
  constructor
  · rintro ⟨E, resolved, zero⟩
    have parsed (i : Fin xs.length) : ∃ d, xs[i.val].decode = some d :=
      (xs[i.val].encodingValid_iff_residual).mpr ⟨E i, resolved i⟩
    choose d decoded using parsed
    have same : E = fun i => Pallas.fromSW (xs[i.val].decodedResidual (d i)) := by
      funext i
      have read := resolved i
      rw [Member.residual, decoded i, Option.map_some] at read
      exact (Option.some.inj read).symm
    rw [same, weightedSum_eq_signedMSM] at zero
    exact ⟨d, decoded, zero⟩
  · rintro ⟨d, parsed, zero⟩
    exact ⟨_, fun i => by simp only [Member.residual, parsed i, Option.map_some],
      (weightedSum_eq_signedMSM xs d z).trans zero⟩

theorem chunkEquation_rejects_malformed {xs : List Member} {z : Fin xs.length → Coefficient}
    {i : Fin xs.length} (malformed : xs[i.val].residual = none) : ¬ chunkEquation xs z := by
  rintro ⟨E, parsed, _⟩
  have read := parsed i
  rw [malformed] at read
  cases read

theorem chunkEquation_all_valid {xs : List Member} {z : Fin xs.length → Coefficient}
    (valid : ∀ i : Fin xs.length, xs[i.val].individual = true) : chunkEquation xs z := by
  refine ⟨fun _ => .identity, fun i => xs[i.val].individual_eq_true_iff.mp (valid i), ?_⟩
  simp [weightedSum]

theorem chunkEquation_singleton_iff {m : Member} {z : Fin ([m] : List Member).length → Coefficient}
    (nonzero : (z 0).val ≠ 0) : chunkEquation [m] z ↔ m.individual = true := by
  constructor
  · rintro ⟨E, parsed, accepted⟩
    have product : (z 0).val • Pallas.toSW (E 0) = 0 := by
      have zero := (Pallas.toSW_eq_zero _).mpr accepted
      rw [toSW_weightedSum] at zero
      change (∑ i : Fin 1, (z i).val • Pallas.toSW (E i)) = 0 at zero
      rwa [Fin.sum_univ_one] at zero
    have eq : E 0 = .identity := by
      by_contra e
      exact coefficient_nsmul_ne_zero (mt (Pallas.toSW_eq_zero _).mp e) nonzero product
    have read := parsed 0
    change m.residual = some (E 0) at read
    exact m.individual_eq_true_iff.mpr (eq ▸ read)
  · intro valid
    exact chunkEquation_all_valid fun i => by fin_cases i; exact valid

/-- Residual native correctness of one *completed* aggregate exchange on its
exact group/chunk arguments and the coefficients from that call. This is not
a claim about Rust's decode/HStar/NAF implementation, the delivered exchange,
entropy, or whether the monitored provider operations complete. For an early
parse rejection no coefficient past the parsed prefix affects this relation. -/
def Aggregate.RedPallasMSM {p : Parallel.Plan} {g : Group p} {width : Width} {ordinal : Nat}
    {xs : List Member} (report : Aggregate g width ordinal xs) (z : Fin xs.length → Coefficient) : Prop :=
  report.accepted = true ↔ chunkEquation xs z

end Zcash.Experimental.NU8.Parallel.SpendBatch
