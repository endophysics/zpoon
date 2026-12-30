module

public import Zcash.Pools.Sapling.Circuit.R1CS
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanQAP

open R1CS Polynomial
open scoped BigOperators

/-- `groth16-0.2.2/src/generator.rs`: the system here contains only the
    synthesized circuit rows. Setup then appends one `xᵢ * 0 = 0` per input,
    including the constant wire at input index zero. -/
def densityRow (i : Nat) : Constraint := ⟨[⟨.primary i, 1⟩], [], []⟩

@[simp] theorem densityRow_holds (lookup : Var → Fr) (i : Nat) :
    (densityRow i).Holds lookup := by
  simp [Constraint.Holds, densityRow, LC.eval]

/-- The selected recorder captures the input-density suffix as well as the
    synthesized rows, but not the evaluation-domain padding. -/
def densitySuffix (system : System) : List Constraint :=
  (List.range system.primaryCount).map densityRow

def stripDensity (recorded : System) : System :=
  { recorded with rows := recorded.rows.take (recorded.rows.length - recorded.primaryCount) }

def HasDensitySuffix (recorded : System) : Prop :=
  recorded.rows = (stripDensity recorded).rows ++ densitySuffix recorded

def checkDensitySuffix (recorded : System) : Bool :=
  decide (recorded.rows.drop (recorded.rows.length - recorded.primaryCount) = densitySuffix recorded)

@[simp] theorem checkDensitySuffix_eq_true (recorded : System) :
    checkDensitySuffix recorded = true ↔ HasDensitySuffix recorded := by
  unfold checkDensitySuffix HasDensitySuffix stripDensity
  rw [decide_eq_true_eq]
  generalize recorded.rows.length - recorded.primaryCount = n
  have h := List.take_append_drop n recorded.rows
  constructor
  · intro hd
    exact h.symm.trans (congrArg (recorded.rows.take n ++ ·) hd)
  · intro hr
    exact List.append_cancel_left (h.trans hr)

/-- `bellman-0.15.0/src/domain.rs:EvaluationDomain::from_coeffs` starts at
    one and repeatedly doubles until every circuit and density row fits. -/
def domainExponent (system : System) : Nat :=
  Nat.clog 2 (system.rows.length + system.primaryCount)

def domainSize (system : System) : Nat := 2 ^ domainExponent system

theorem domainSize_spec (system : System) (e : Nat) :
    domainExponent system ≤ e ↔ system.rows.length + system.primaryCount ≤ 2 ^ e :=
  Nat.clog_le_iff_le_pow (by decide)

theorem rowCount_le_domainSize (system : System) :
    system.rows.length + system.primaryCount ≤ domainSize system :=
  (domainSize_spec system _).mp le_rfl

theorem domainSize_pos (system : System) : 0 < domainSize system :=
  Nat.pow_pos (by decide)

/-- Bellman *rejects* once the exponent reaches `S`, even though the field
    itself has a primitive `2^S`-th root. This is only domain capacity. -/
def Supported (system : System) : Prop := domainExponent system < 32

/-- Canonical representative of the `bls12_381-0.9.2` scalar `ROOT_OF_UNITY`.
    `root32_montgomery` binds it to the four pinned Montgomery limbs. -/
def root32 : Fr := 0x16a2a19edfe81f20d09b681922c813b4b63683508c2280b93829971f439f0d2b

theorem root32_montgomery :
    root32 * (2 : Fr)^256 =
      0x5bf3adda19e9b27b0af53ae352a31e645b1b4c801819d7ecb9b58d8c5f0e466a := by decide

private theorem root32_primitive : IsPrimitiveRoot root32 (2 ^ 32) := by
  have top : root32 ^ (2 ^ 32 : Nat) = 1 := by decide
  have half : root32 ^ (2 ^ 31 : Nat) ≠ 1 := by decide
  have hdiv : orderOf root32 ∣ 2 ^ 32 := orderOf_dvd_iff_pow_eq_one.mpr top
  obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hk' : k = 32 := by
    by_contra h
    have hle : k ≤ 31 := by omega
    apply half
    exact orderOf_dvd_iff_pow_eq_one.mp (ho ▸ pow_dvd_pow 2 hle)
  exact IsPrimitiveRoot.iff_orderOf.mpr (by rw [ho, hk'])

/-- The result of squaring `ROOT_OF_UNITY` once for each exponent in `exp..S`. -/
def omega (system : System) : Fr := root32 ^ (2 ^ (32 - domainExponent system) : Nat)

theorem omega_primitive (system : System) (hs : Supported system) :
    IsPrimitiveRoot (omega system) (domainSize system) := by
  unfold Supported at hs
  apply root32_primitive.pow (by decide)
  rw [domainSize, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)]

def indices (system : System) : Finset Nat := Finset.range (domainSize system)

def node (system : System) (i : Nat) : Fr := omega system ^ i

theorem node_injective (system : System) (hs : Supported system) :
    Set.InjOn (node system) (indices system) :=
  (omega_primitive system hs).injOn_pow

/-- `EvaluationDomain::z` evaluates this polynomial, not a polynomial
    indexed by the unpadded constraint count. -/
noncomputable def vanishing (system : System) : Polynomial Fr := X ^ domainSize system - 1

theorem vanishing_monic (system : System) : (vanishing system).Monic :=
  monic_X_pow_sub_one (domainSize_pos system).ne'

theorem vanishing_degree (system : System) : (vanishing system).degree = domainSize system := by
  simpa [vanishing] using degree_X_pow_sub_C (domainSize_pos system) (1 : Fr)

private theorem node_pow_size (system : System) (hs : Supported system) (i : Nat) :
    node system i ^ domainSize system = 1 := by
  rw [node, ← pow_mul, Nat.mul_comm, pow_mul, (omega_primitive system hs).pow_eq_one, one_pow]

@[simp] theorem vanishing_eval_node (system : System) (hs : Supported system) (i : Nat) :
    (vanishing system).eval (node system i) = 0 := by
  simp [vanishing, node_pow_size system hs i]

/-- Layout before transposition: synthesis order, then input allocation order,
    then the `EvaluationDomain` zero extension. -/
def rowAt (system : System) (i : Nat) : Constraint :=
  if h : i < system.rows.length then system.rows[i]
  else if i - system.rows.length < system.primaryCount then densityRow (i - system.rows.length)
  else ⟨[], [], []⟩

theorem rowAt_synthesized {system : System} {i : Nat} (hi : i < system.rows.length) :
    rowAt system i = system.rows[i] := dite_eq_left hi

theorem rowAt_density {system : System} {i : Nat} (hi : i < system.primaryCount) :
    rowAt system (system.rows.length + i) = densityRow i := by
  simp [rowAt, hi]

theorem rowAt_padding {system : System} {i : Nat}
    (hi : system.rows.length + system.primaryCount ≤ i) :
    rowAt system i = ⟨[], [], []⟩ := by
  have h₁ : ¬ i < system.rows.length := by omega
  have h₂ : ¬ i - system.rows.length < system.primaryCount := by omega
  simp [rowAt, h₁, h₂]

theorem recorded_rowCount {recorded : System} (hd : HasDensitySuffix recorded) :
    recorded.rows.length = (stripDensity recorded).rows.length + recorded.primaryCount := by
  simpa [densitySuffix] using congrArg List.length hd

/-- At every recorded index, including the already-captured density suffix,
    the selected QAP uses the original row literally and in place. -/
theorem rowAt_recorded {recorded : System} (hd : HasDensitySuffix recorded)
    {i : Nat} (hi : i < recorded.rows.length) :
    rowAt (stripDensity recorded) i = recorded.rows[i] := by
  have he := congrArg (fun rows : List Constraint => rows[i]?) hd
  rw [List.getElem?_eq_getElem hi] at he
  by_cases hp : i < (stripDensity recorded).rows.length
  · rw [rowAt_synthesized hp]
    rw [List.getElem?_append_left hp, List.getElem?_eq_getElem hp] at he
    exact (Option.some.inj he).symm
  · have hh : i - (stripDensity recorded).rows.length < (stripDensity recorded).primaryCount := by
      change i - (stripDensity recorded).rows.length < recorded.primaryCount
      rw [recorded_rowCount hd] at hi
      omega
    rw [rowAt, dite_eq_right hp, ite_eq_left hh]
    have hj : i - (stripDensity recorded).rows.length < (List.range recorded.primaryCount).length :=
      List.length_range.symm ▸ hh
    rw [List.getElem?_append_right (Nat.le_of_not_gt hp), densitySuffix,
      List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem_range] at he
    exact (Option.some.inj he).symm

private theorem densityRow_inBounds {p n i : Nat} (hi : i < p) :
    (densityRow i).InBounds p n := by
  simp [Constraint.InBounds, LC.InBounds, densityRow, Var.InBounds, hi]

private theorem rowAt_inBounds {system : System} (hw : system.WellFormed) (i : Nat) :
    (rowAt system i).InBounds system.primaryCount system.auxCount := by
  by_cases hi : i < system.rows.length
  · exact (rowAt_synthesized hi).symm ▸ hw.2 _ (List.getElem_mem hi)
  · unfold rowAt
    rw [dite_eq_right hi]
    split
    · exact densityRow_inBounds ‹_›
    · simp [Constraint.InBounds, LC.InBounds]

/-- Inverse-FFT basis polynomial in Bellman's index order. Each coefficient of
    the basis is `n⁻¹ (ω⁻ⁱ)^j`, including `j = 0`; evaluating at `τ` is precisely
    the inverse DFT component of `[1, τ, …, τ^(n-1)]` used by the generator. -/
noncomputable def lagrange (system : System) (i : Nat) : Polynomial Fr :=
  ∑ j ∈ indices system, monomial j ((domainSize system : Fr)⁻¹ * (node system i)⁻¹ ^ j)

theorem lagrange_eval (system : System) (i : Nat) (x : Fr) :
    (lagrange system i).eval x =
      ∑ j ∈ indices system, (domainSize system : Fr)⁻¹ * ((node system i)⁻¹ * x) ^ j := by
  simp only [lagrange, eval_finsetSum, eval_monomial, mul_assoc, mul_pow]

private theorem domainSize_cast_ne_zero (system : System) (hs : Supported system) :
    (domainSize system : Fr) ≠ 0 := by
  have hsize : domainSize system < Statement.jubjubQ := by
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hs).trans (by decide)
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hsize, ZMod.val_zero] at hv
  exact (domainSize_pos system).ne' hv

private theorem node_ne_zero (system : System) (hs : Supported system) (i : Nat) :
    node system i ≠ 0 := by
  intro h
  have := node_pow_size system hs i
  rw [h, zero_pow (domainSize_pos system).ne'] at this
  exact zero_ne_one this

@[simp] theorem lagrange_eval_node (system : System) (hs : Supported system)
    {i k : Nat} (hi : i ∈ indices system) (hk : k ∈ indices system) :
    (lagrange system i).eval (node system k) = if i = k then 1 else 0 := by
  classical
  rw [lagrange_eval, ← Finset.mul_sum]
  by_cases h : i = k
  · subst k
    simp [inv_mul_cancel₀ (node_ne_zero system hs i), indices,
      inv_mul_cancel₀ (domainSize_cast_ne_zero system hs)]
  · have hnode : (node system i)⁻¹ * node system k ≠ 1 := by
      intro heq
      apply h
      apply node_injective system hs hi hk
      have := congrArg (node system i * ·) heq
      simpa only [← mul_assoc, mul_inv_cancel₀ (node_ne_zero system hs i), one_mul, mul_one]
        using this.symm
    have hpow : ((node system i)⁻¹ * node system k) ^ domainSize system = 1 := by
      simp [mul_pow, inv_pow, node_pow_size system hs]
    have hsum : (∑ j ∈ indices system, ((node system i)⁻¹ * node system k) ^ j) = 0 := by
      have he := geom_sum_mul ((node system i)⁻¹ * node system k) (domainSize system)
      rw [hpow, sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hnode)
    simp [h, hsum]

private theorem lagrange_degree_lt (system : System) (i : Nat) :
    (lagrange system i).degree < domainSize system := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
  intro j hj
  exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))

/-- The barycentric numerator in the group-valued phase-1 recurrence. -/
theorem lagrange_factor (system : System) (hs : Supported system) (i : Nat) (x : Fr) :
    (lagrange system i).eval x * (x - node system i) =
      node system i * ((domainSize system : Fr)⁻¹ * (vanishing system).eval x) := by
  let u := node system i
  have hn : u ≠ 0 := node_ne_zero system hs i
  have hu : u ^ domainSize system = 1 := node_pow_size system hs i
  have he : x - u = u * (u⁻¹ * x - 1) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, mul_one]
  rw [lagrange_eval, ← Finset.mul_sum]
  change ((domainSize system : Fr)⁻¹ * ∑ j ∈ indices system, (u⁻¹ * x) ^ j) *
    (x - u) = _
  rw [he]
  calc
    _ = u * ((domainSize system : Fr)⁻¹ *
        ((∑ j ∈ indices system, (u⁻¹ * x) ^ j) * (u⁻¹ * x - 1))) := by ring
    _ = _ := by
      rw [indices, geom_sum_mul, mul_pow, inv_pow, hu]
      simp [vanishing, u]

/-- The normalized radix basis sums to one at every field element, not
    merely at the domain nodes. -/
theorem sum_lagrange_eval (system : System) (hs : Supported system) (x : Fr) :
    ∑ i ∈ indices system, (lagrange system i).eval x = 1 := by
  classical
  let p : Polynomial Fr := (∑ i ∈ indices system, lagrange system i) - 1
  have hdeg : p.degree < domainSize system := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
      exact fun i _ => lagrange_degree_lt system i
    · simpa using (WithBot.coe_lt_coe.mpr (domainSize_pos system) :
        (0 : WithBot Nat) < (domainSize system : WithBot Nat))
  have hz : p = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero _ (node_injective system hs) ?_ ?_
    · simpa only [indices, Finset.card_range] using hdeg
    · intro i hi
      have he : (∑ j ∈ indices system, (lagrange system j).eval (node system i)) = 1 := by
        rw [Finset.sum_eq_single_of_mem i hi]
        · simp [lagrange_eval_node system hs hi hi]
        · intro j hj hji
          simp [lagrange_eval_node system hs hj hi, hji]
      simp only [p, eval_sub, eval_finsetSum, eval_one, he, sub_self]
  have hx := congrArg (eval x) hz
  simpa only [p, eval_sub, eval_finsetSum, eval_one, eval_zero, sub_eq_zero] using hx

/-- Bellman accumulates every term stored at the same row/column coordinates,
    so duplicate and zero coefficients are not normalized by the recorder. -/
def coefficient (lc : LC) (v : Var) : Fr :=
  lc.eval fun w => if w = v then 1 else 0

noncomputable def column (system : System) (side : Constraint → LC) (v : Var) :
    Polynomial Fr :=
  ∑ i ∈ indices system, C (coefficient (side (rowAt system i)) v) * lagrange system i

/-- The generator's accumulation of row coefficients against the inverse DFT
    of the powers at `x` (`eval_at_tau` in `groth16-0.2.2/src/generator.rs`). -/
theorem column_eval (system : System) (side : Constraint → LC) (v : Var) (x : Fr) :
    (column system side v).eval x =
      ∑ i ∈ indices system, coefficient (side (rowAt system i)) v * (lagrange system i).eval x := by
  simp only [column, eval_finsetSum, eval_mul, eval_C]

/-- Ordered A/B/C columns, in each of Bellman's separate variable namespaces. -/
noncomputable def columns (system : System) (v : Var) :
    Polynomial Fr × Polynomial Fr × Polynomial Fr :=
  (column system Constraint.a v, column system Constraint.b v, column system Constraint.c v)

private theorem column_degree_lt (system : System) (side : Constraint → LC) (v : Var) :
    (column system side v).degree < domainSize system := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
  intro i hi
  by_cases h : coefficient (side (rowAt system i)) v = 0
  · simp [h]
  · rw [degree_C_mul h]
    exact lagrange_degree_lt system i

theorem columns_degree_lt (system : System) (v : Var) :
    (columns system v).1.degree < domainSize system ∧
    (columns system v).2.1.degree < domainSize system ∧
    (columns system v).2.2.degree < domainSize system :=
  ⟨column_degree_lt system Constraint.a v, column_degree_lt system Constraint.b v,
    column_degree_lt system Constraint.c v⟩

private theorem column_eval_node (system : System) (hs : Supported system)
    (side : Constraint → LC) (v : Var) {i : Nat} (hi : i ∈ indices system) :
    (column system side v).eval (node system i) = coefficient (side (rowAt system i)) v := by
  classical
  simp only [column, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [lagrange_eval_node system hs hi hi]
  · intro k hk hki
    simp [lagrange_eval_node system hs hk hi, hki]

/-- The indexed column values retain every synthesized coefficient, the public
    density diagonal (including `primary 0`), and the all-zero padded tail. -/
theorem columns_eval_node (system : System) (hs : Supported system) (v : Var)
    {i : Nat} (hi : i ∈ indices system) :
    ((columns system v).1.eval (node system i), (columns system v).2.1.eval (node system i),
      (columns system v).2.2.eval (node system i)) =
    (coefficient (rowAt system i).a v, coefficient (rowAt system i).b v,
      coefficient (rowAt system i).c v) := by
  simp only [columns, column_eval_node system hs _ _ hi]

theorem recorded_columns_eval_node {recorded : System} (hd : HasDensitySuffix recorded)
    (hs : Supported (stripDensity recorded)) (v : Var) {i : Nat} (hi : i < recorded.rows.length) :
    let system := stripDensity recorded
    ((columns system v).1.eval (node system i), (columns system v).2.1.eval (node system i),
      (columns system v).2.2.eval (node system i)) =
    (coefficient recorded.rows[i].a v, coefficient recorded.rows[i].b v,
      coefficient recorded.rows[i].c v) := by
  dsimp only
  have hb : i < domainSize (stripDensity recorded) := by
    rw [recorded_rowCount hd] at hi
    exact hi.trans_le (rowCount_le_domainSize _)
  rw [columns_eval_node _ hs _ (Finset.mem_range.mpr hb), rowAt_recorded hd hi]

private def weightSum {α : Type*} [AddCommMonoid α] (system : System) (f : Var → α) : α :=
  (∑ i ∈ Finset.range system.primaryCount, f (.primary i)) +
  (∑ i ∈ Finset.range system.auxCount, f (.aux i))

private theorem weightSum_add {α : Type*} [AddCommMonoid α] (system : System) (f g : Var → α) :
    weightSum system (fun v => f v + g v) = weightSum system f + weightSum system g := by
  simp only [weightSum, Finset.sum_add_distrib, add_add_add_comm]

private theorem weightSum_single (system : System) (v : Var)
    (h : v.InBounds system.primaryCount system.auxCount) (a : Fr) :
    weightSum system (fun w => if v = w then a else 0) = a := by
  cases v with
  | primary j =>
    have hj : j ∈ Finset.range system.primaryCount := Finset.mem_range.mpr h
    simp [weightSum, hj]
  | aux j =>
    have hj : j ∈ Finset.range system.auxCount := Finset.mem_range.mpr h
    simp [weightSum, hj]

private theorem weightSum_coefficient (system : System) (lc : LC) (lookup : Var → Fr)
    (hb : lc.InBounds system.primaryCount system.auxCount) :
    weightSum system (fun v => lookup v * coefficient lc v) = lc.eval lookup := by
  induction lc with
  | nil => simp [weightSum, coefficient, LC.eval]
  | cons t ts ih =>
    have ht := hb t (List.mem_cons_self ..)
    have hs : LC.InBounds system.primaryCount system.auxCount ts :=
      fun x hx => hb x (List.mem_cons_of_mem _ hx)
    simp only [coefficient, LC.eval_cons, mul_add, weightSum_add]
    change weightSum system (fun v => lookup v * (t.coeff * (if t.var = v then 1 else 0))) +
      weightSum system (fun v => lookup v * coefficient ts v) =
        t.coeff * lookup t.var + LC.eval lookup ts
    rw [ih hs]
    congr 1
    have he (v : Var) :
        lookup v * (t.coeff * (if t.var = v then 1 else 0)) =
          if t.var = v then t.coeff * lookup t.var else 0 := by
      split <;> simp_all [mul_comm]
    simp only [he, weightSum_single system _ ht]

private noncomputable def weightedColumn (system : System) (assignment : Assignment)
    (side : Constraint → LC) : Polynomial Fr :=
  weightSum system fun v => C (assignment.get v) * column system side v

/-- Assignment-weighted sums of exactly the public and auxiliary columns. -/
@[no_expose] noncomputable def weightedColumns (system : System) (assignment : Assignment) :
    Polynomial Fr × Polynomial Fr × Polynomial Fr :=
  (weightedColumn system assignment Constraint.a, weightedColumn system assignment Constraint.b,
    weightedColumn system assignment Constraint.c)

theorem weightedColumns_eq (system : System) (assignment : Assignment) :
    weightedColumns system assignment =
      ((∑ i ∈ Finset.range system.primaryCount, C (assignment.get (.primary i)) *
          (columns system (.primary i)).1) +
        (∑ i ∈ Finset.range system.auxCount, C (assignment.get (.aux i)) *
          (columns system (.aux i)).1),
       (∑ i ∈ Finset.range system.primaryCount, C (assignment.get (.primary i)) *
          (columns system (.primary i)).2.1) +
        (∑ i ∈ Finset.range system.auxCount, C (assignment.get (.aux i)) *
          (columns system (.aux i)).2.1),
       (∑ i ∈ Finset.range system.primaryCount, C (assignment.get (.primary i)) *
          (columns system (.primary i)).2.2) +
        (∑ i ∈ Finset.range system.auxCount, C (assignment.get (.aux i)) *
          (columns system (.aux i)).2.2)) := by
  simp only [weightedColumns, weightedColumn, weightSum, columns]

private theorem weightedColumn_eval_node (system : System) (assignment : Assignment)
    (hs : Supported system) (side : Constraint → LC) {i : Nat} (hi : i ∈ indices system)
    (hb : (side (rowAt system i)).InBounds system.primaryCount system.auxCount) :
    (weightedColumn system assignment side).eval (node system i) =
      (side (rowAt system i)).eval assignment.get := by
  simp only [weightedColumn, weightSum, eval_add, eval_finsetSum, eval_mul, eval_C,
    column_eval_node system hs _ _ hi]
  exact weightSum_coefficient system _ assignment.get hb

theorem weightedColumns_eval_node (system : System) (assignment : Assignment)
    (hs : Supported system) (hw : system.WellFormed) {i : Nat} (hi : i ∈ indices system) :
    ((weightedColumns system assignment).1.eval (node system i),
      (weightedColumns system assignment).2.1.eval (node system i),
      (weightedColumns system assignment).2.2.eval (node system i)) =
    ((rowAt system i).a.eval assignment.get, (rowAt system i).b.eval assignment.get,
      (rowAt system i).c.eval assignment.get) := by
  have hb := rowAt_inBounds hw i
  simp only [weightedColumns, weightedColumn_eval_node system assignment hs _ hi hb.1,
    weightedColumn_eval_node system assignment hs _ hi hb.2.1,
    weightedColumn_eval_node system assignment hs _ hi hb.2.2]

noncomputable def residual (system : System) (assignment : Assignment) : Polynomial Fr :=
  let (a, b, c) := weightedColumns system assignment
  a * b - c

private theorem residual_eval_zero (system : System) (assignment : Assignment)
    (hs : Supported system) (hw : system.WellFormed) {i : Nat} (hi : i ∈ indices system) :
    (residual system assignment).eval (node system i) = 0 ↔
      (rowAt system i).Holds assignment.get := by
  have hb := rowAt_inBounds hw i
  simp [residual, weightedColumns, weightedColumn_eval_node system assignment hs _ hi hb.1,
    weightedColumn_eval_node system assignment hs _ hi hb.2.1,
    weightedColumn_eval_node system assignment hs _ hi hb.2.2, Constraint.Holds, sub_eq_zero]

theorem vanishing_dvd_iff (system : System) (hs : Supported system) (p : Polynomial Fr) :
    vanishing system ∣ p ↔ ∀ i ∈ indices system, p.eval (node system i) = 0 := by
  constructor
  · intro h i _
    exact eval_eq_zero_of_dvd_of_eval_eq_zero h (vanishing_eval_node system hs i)
  · intro h
    apply (modByMonic_eq_zero_iff_dvd (vanishing_monic system)).mp
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero _ (node_injective system hs) ?_ ?_
    · simpa only [indices, Finset.card_range, vanishing_degree] using
        degree_modByMonic_lt p (vanishing_monic system)
    · intro i hi
      have he := congrArg (Polynomial.eval (node system i)) (modByMonic_add_div p (vanishing system))
      simpa [vanishing_eval_node system hs i, h i hi] using he

/-- Divisibility characterizes the rows; wire bounds and the leading-one
    assignment condition remain explicit. Density rows are tautologies even
    for a wrongly assigned input zero, so they cannot replace `Fits`. -/
theorem satisfied_iff_dvd (system : System) (assignment : Assignment) (hs : Supported system) :
    Satisfied system assignment ↔
      system.WellFormed ∧ assignment.Fits system ∧ vanishing system ∣ residual system assignment := by
  rw [vanishing_dvd_iff system hs]
  constructor
  · rintro ⟨hw, hf, hr⟩
    refine ⟨hw, hf, fun i hi => (residual_eval_zero system assignment hs hw hi).mpr ?_⟩
    by_cases h : i < system.rows.length
    · rw [rowAt_synthesized h]
      exact hr _ (List.getElem_mem h)
    · unfold rowAt
      rw [dite_eq_right h]
      split
      · exact densityRow_holds _ _
      · simp [Constraint.Holds, LC.eval]
  · rintro ⟨hw, hf, hq⟩
    refine ⟨hw, hf, fun row hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hj : i ∈ indices system := Finset.mem_range.mpr
      (hi.trans_le (le_trans (Nat.le_add_right ..) (rowCount_le_domainSize system)))
    rw [← rowAt_synthesized hi]
    exact (residual_eval_zero system assignment hs hw hj).mp (hq i hj)

private theorem stripDensity_rows_iff {recorded : System} (h : HasDensitySuffix recorded)
    (P : Constraint → Prop) (hd : ∀ i < recorded.primaryCount, P (densityRow i)) :
    (∀ row ∈ (stripDensity recorded).rows, P row) ↔ (∀ row ∈ recorded.rows, P row) := by
  change recorded.rows = _ at h
  conv_rhs => rw [h]
  simp only [List.mem_append]
  refine ⟨fun hm row hr => hr.elim (hm row) ?_, fun hm row hr => hm row (.inl hr)⟩
  intro hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact hd i (List.mem_range.mp hi)

theorem stripDensity_wellFormed_iff {recorded : System} (hd : HasDensitySuffix recorded) :
    (stripDensity recorded).WellFormed ↔ recorded.WellFormed := by
  unfold System.WellFormed
  exact and_congr_right fun _ =>
    stripDensity_rows_iff hd _ (fun _ hi => densityRow_inBounds hi)

theorem stripDensity_satisfied_iff {recorded : System} (assignment : Assignment)
    (hd : HasDensitySuffix recorded) :
    Satisfied (stripDensity recorded) assignment ↔ Satisfied recorded assignment := by
  unfold Satisfied
  exact and_congr (stripDensity_wellFormed_iff hd)
    (and_congr_right fun _ => stripDensity_rows_iff hd _ (fun i _ => densityRow_holds _ i))

/-- Use this specialization for a capture that already includes the exact
    Bellman density rows; only the synthesized prefix is passed to the QAP. -/
theorem recorded_satisfied_iff_dvd (recorded : System) (assignment : Assignment)
    (hd : HasDensitySuffix recorded) (hs : Supported (stripDensity recorded)) :
    Satisfied recorded assignment ↔
      recorded.WellFormed ∧ assignment.Fits recorded ∧
        vanishing (stripDensity recorded) ∣ residual (stripDensity recorded) assignment := by
  rw [← stripDensity_satisfied_iff assignment hd, satisfied_iff_dvd _ _ hs,
    stripDensity_wellFormed_iff hd]
  rfl

end Zcash.Pools.Sapling.Circuit.BellmanQAP
