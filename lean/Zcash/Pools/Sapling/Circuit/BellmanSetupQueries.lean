module

public import Zcash.Pools.Sapling.Circuit.BellmanParameters
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Group
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1Order
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Order

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupQueries

open R1CS BellmanParameters
open EthLib.Cryptography.Bls (G1 G2)
open scoped BigOperators

@[expose] public section

/-- The basis arrays must have exactly the Bellman domain size. A basis slot
    must be a nonsingular representative of the specified group element. -/
structure G1Basis (xs : Array G1) (n : Nat) (f : Nat → Fr) : Prop where
  size : xs.size = n
  slot : ∀ i, ∀ hi : i < xs.size,
    G1.Valid xs[i] ∧ G1.toPoint xs[i] = G1.toPoint (commitG1 (f i))

structure G2Basis (xs : Array G2) (n : Nat) (f : Nat → Fr) : Prop where
  size : xs.size = n
  slot : ∀ i, ∀ hi : i < xs.size,
    G2.Valid xs[i] ∧ G2.toPoint xs[i] = G2.toPoint (commitG2 (f i))

/-- The four radix arrays, in constraint-row order, with the same `tau`
    in both groups and for both weighted bases. -/
structure BasisMatches (system : System) (s : Scalars) (l1 : Array G1) (l2 : Array G2)
    (alpha1 beta1 : Array G1) : Prop where
  l1 : G1Basis l1 (BellmanQAP.domainSize system) (fun i => (BellmanQAP.lagrange system i).eval s.tau)
  l2 : G2Basis l2 (BellmanQAP.domainSize system) (fun i => (BellmanQAP.lagrange system i).eval s.tau)
  alpha1 : G1Basis alpha1 (BellmanQAP.domainSize system)
    (fun i => s.alpha * (BellmanQAP.lagrange system i).eval s.tau)
  beta1 : G1Basis beta1 (BellmanQAP.domainSize system)
    (fun i => s.beta * (BellmanQAP.lagrange system i).eval s.tau)

structure Queries where
  ic : Array G1
  l : Array G1
  a : Array G1
  b1 : Array G1
  b2 : Array G2

/-- Validity for serialization is separate from the ceremony's nonidentity
    checks on dense queries. -/
structure Queries.Valid (q : Queries) : Prop where
  ic : ∀ p ∈ q.ic.toList, G1.Valid p
  l : ∀ p ∈ q.l.toList, G1.Valid p
  a : ∀ p ∈ q.a.toList, G1.Valid p
  b1 : ∀ p ∈ q.b1.toList, G1.Valid p
  b2 : ∀ p ∈ q.b2.toList, G2.Valid p

/-- Equality is ordered, retaining repeated points, and is in the curve groups
    rather than an equality of Jacobian coordinates. -/
structure Queries.Matches (q : Queries) (system : System) (s : Scalars) : Prop where
  valid : q.Valid
  ic : q.ic.toList.map G1.toPoint = (icScalars system s).map (G1.toPoint ∘ commitG1)
  l : q.l.toList.map G1.toPoint = (lScalars system s).map (G1.toPoint ∘ commitG1)
  a : q.a.toList.map G1.toPoint = (aScalars system s).map (G1.toPoint ∘ commitG1)
  b1 : q.b1.toList.map G1.toPoint = (bScalars system s).map (G1.toPoint ∘ commitG1)
  b2 : q.b2.toList.map G2.toPoint = (bScalars system s).map (G2.toPoint ∘ commitG2)

namespace Queries.Matches

variable {q : Queries} {system : System} {s : Scalars}

theorem lengths (h : q.Matches system s) :
    q.ic.size = system.primaryCount ∧ q.l.size = system.auxCount ∧
      q.a.size = (aScalars system s).length ∧ q.b1.size = (bScalars system s).length ∧
      q.b2.size = (bScalars system s).length := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [icScalars] using congrArg List.length h.ic
  · simpa [lScalars] using congrArg List.length h.l
  · simpa using congrArg List.length h.a
  · simpa using congrArg List.length h.b1
  · simpa using congrArg List.length h.b2

private theorem atSlot_of_map {P H : Type} (point : P → H) (commit : Fr → P)
    {xs : Array P} {ss : List Fr} (h : xs.toList.map point = ss.map (point ∘ commit)) (i : Nat) :
    xs[i]?.map point = ss[i]?.map (point ∘ commit) := by
  simpa using congrArg (fun ys : List H => ys[i]?) h

/-- The same slot (including IC slot zero) is compared on both sides; a slot
    missing from one side must also be missing from the other. -/
theorem atSlot (h : q.Matches system s) (i : Nat) :
    q.ic[i]?.map G1.toPoint = (icScalars system s)[i]?.map (G1.toPoint ∘ commitG1) ∧
    q.l[i]?.map G1.toPoint = (lScalars system s)[i]?.map (G1.toPoint ∘ commitG1) ∧
    q.a[i]?.map G1.toPoint = (aScalars system s)[i]?.map (G1.toPoint ∘ commitG1) ∧
    q.b1[i]?.map G1.toPoint = (bScalars system s)[i]?.map (G1.toPoint ∘ commitG1) ∧
    q.b2[i]?.map G2.toPoint = (bScalars system s)[i]?.map (G2.toPoint ∘ commitG2) :=
  ⟨atSlot_of_map _ _ h.ic i, atSlot_of_map _ _ h.l i, atSlot_of_map _ _ h.a i,
    atSlot_of_map _ _ h.b1 i, atSlot_of_map _ _ h.b2 i⟩

end Queries.Matches

end

private structure Ops (P : Type) where
  zero : P
  add : P → P → P
  neg : P → P
  mul : P → Nat → P
  infinity : P → Bool

private def ops1 : Ops G1 := ⟨G1.zero, G1.add, G1.neg, G1.mulNat, G1.isInfinity⟩
private def ops2 : Ops G2 := ⟨G1.zero, G1.add, G1.neg, G1.mulNat, G1.isInfinity⟩

private structure Law {P : Type} (o : Ops P) (H : Type) [AddCommGroup H] where
  valid : P → Prop
  point : P → H
  gen : H
  order : addOrderOf gen = Statement.jubjubQ
  zero_valid : valid o.zero
  zero_point : point o.zero = 0
  add_valid : ∀ {p q}, valid p → valid q → valid (o.add p q)
  add_point : ∀ {p q}, valid p → valid q → point (o.add p q) = point p + point q
  neg_valid : ∀ {p}, valid p → valid (o.neg p)
  neg_point : ∀ {p}, valid p → point (o.neg p) = -point p
  mul_valid : ∀ {p}, valid p → ∀ k, valid (o.mul p k)
  mul_point : ∀ {p}, valid p → ∀ k, point (o.mul p k) = k • point p
  infinity_iff : ∀ {p}, valid p → (o.infinity p = true ↔ point p = 0)

private noncomputable def law1 : Law ops1 G1.curve.toAffine.Point where
  valid := G1.Valid
  point := G1.toPoint
  gen := G1.toPoint G1.generator
  order := G1.addOrderOf_toPoint_generator
  zero_valid := G1.valid_zero
  zero_point := G1.toPoint_zero
  add_valid := G1.valid_add
  add_point := G1.toPoint_add
  neg_valid := G1.valid_neg
  neg_point := G1.toPoint_neg
  mul_valid := G1.valid_mulNat
  mul_point := G1.toPoint_mulNat
  infinity_iff := G1.isInfinity_eq_true_iff_toPoint_eq_zero

private noncomputable def law2 : Law ops2 G2.curve.toAffine.Point where
  valid := G2.Valid
  point := G2.toPoint
  gen := G2.toPoint G2.generator
  order := G2.addOrderOf_toPoint_generator
  zero_valid := G2.valid_zero
  zero_point := G2.toPoint_zero
  add_valid := G2.valid_add
  add_point := G2.toPoint_add
  neg_valid := G2.valid_neg
  neg_point := G2.toPoint_neg
  mul_valid := G2.valid_mulNat
  mul_point := G2.toPoint_mulNat
  infinity_iff := G2.isInfinity_eq_true_iff_toPoint_eq_zero

variable {P H : Type} [AddCommGroup H] {o : Ops P}

private theorem Law.nsmul_mod (g : Law o H) (k : Nat) :
    k • g.gen = (k % Statement.jubjubQ) • g.gen := by
  have hz := addOrderOf_nsmul_eq_zero g.gen
  rw [g.order] at hz
  conv_lhs => rw [← Nat.div_add_mod k Statement.jubjubQ]
  rw [add_nsmul, Nat.mul_comm Statement.jubjubQ (k / Statement.jubjubQ), mul_nsmul', hz]
  simp

private def Law.commit (g : Law o H) : Fr →+ H where
  toFun x := x.val • g.gen
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add, ← g.nsmul_mod, add_nsmul]

private theorem Law.commit_mul (g : Law o H) (a b : Fr) :
    g.commit (a * b) = a.val • g.commit b := by
  change (a * b).val • g.gen = a.val • (b.val • g.gen)
  rw [ZMod.val_mul, ← g.nsmul_mod, mul_nsmul']

private theorem Law.commit_eq_zero (g : Law o H) (a : Fr) : g.commit a = 0 ↔ a = 0 := by
  change a.val • g.gen = 0 ↔ a = 0
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, g.order]
  exact ⟨fun h => ZMod.val_injective _ (by simpa using Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a)),
    by rintro rfl; simp⟩

private theorem commit1 : ⇑law1.commit = G1.toPoint ∘ commitG1 :=
  funext fun s => (G1.toPoint_mulNat G1.valid_generator s.val).symm

private theorem commit2 : ⇑law2.commit = G2.toPoint ∘ commitG2 :=
  funext fun s => (G2.toPoint_mulNat G2.valid_generator s.val).symm

private theorem point1 : law1.point = G1.toPoint := rfl
private theorem point2 : law2.point = G2.toPoint := rfl
private theorem valid1 : law1.valid = G1.Valid := rfl
private theorem valid2 : law2.valid = G2.Valid := rfl

/-- Keep the namespaces separate even in the accumulator. `modify` ignores
    an out-of-range index, never aliasing a wire in the other namespace. -/
private structure Dense (P : Type) where
  primary : Array P
  aux : Array P

private def Dense.get (xs : Dense P) (z : P) : Var → P
  | .primary i => xs.primary[i]?.getD z
  | .aux i => xs.aux[i]?.getD z

private def Dense.modify (xs : Dense P) (f : P → P) : Var → Dense P
  | .primary i => { xs with primary := xs.primary.modify i f }
  | .aux i => { xs with aux := xs.aux.modify i f }

private def Dense.zero (o : Ops P) (system : System) : Dense P :=
  ⟨Array.replicate system.primaryCount o.zero, Array.replicate system.auxCount o.zero⟩

private def Dense.Rep (xs : Dense P) (g : Law o H) (system : System) (f : Var → Fr) : Prop :=
  xs.primary.size = system.primaryCount ∧ xs.aux.size = system.auxCount ∧
    ∀ v, v.InBounds system.primaryCount system.auxCount →
      g.valid (xs.get o.zero v) ∧ g.point (xs.get o.zero v) = g.commit (f v)

private theorem Dense.zero_rep (g : Law o H) (system : System) :
    (Dense.zero o system).Rep g system (fun _ => 0) := by
  refine ⟨by simp [Dense.zero], by simp [Dense.zero], ?_⟩
  intro v hv
  cases v <;> simp only [Var.InBounds] at hv <;>
    simp [Dense.get, Dense.zero, hv, g.zero_valid, g.zero_point]

private theorem Dense.modify_get {system : System} {xs : Dense P} {g : Law o H} {a : Var → Fr}
    (h : xs.Rep g system a) (f : P → P) (w v : Var)
    (hv : v.InBounds system.primaryCount system.auxCount) :
    (xs.modify f w).get o.zero v = if w = v then f (xs.get o.zero v) else xs.get o.zero v := by
  have hp := h.1
  have ha := h.2.1
  cases w <;> cases v <;>
    simp [Dense.modify, Dense.get, Array.getElem?_modify] <;>
    split <;> simp_all [Var.InBounds]

/-- Bellman's field coefficients may encode small negative integers near the
modulus. Use the shorter representative with a group negation. -/
private def scale (o : Ops P) (p : P) (c : Fr) : P :=
  if c = 1 then p else
  if c = -1 then o.neg p else
  if c.val ≤ Statement.jubjubQ / 2 then o.mul p c.val
  else o.neg (o.mul p (-c).val)

private theorem scale_rep {g : Law o H} {b : Fr} {p : P}
    (hp : g.valid p ∧ g.point p = g.commit b) (c : Fr) :
    g.valid (scale o p c) ∧ g.point (scale o p c) = g.commit (c * b) := by
  have pos (d : Fr) : g.valid (o.mul p d.val) ∧
      g.point (o.mul p d.val) = g.commit (d * b) :=
    ⟨g.mul_valid hp.1 _, (g.mul_point hp.1 _).trans (by rw [hp.2, g.commit_mul])⟩
  have neg {q : P} {d : Fr} (h : g.valid q ∧ g.point q = g.commit (d * b)) :
      g.valid (o.neg q) ∧ g.point (o.neg q) = g.commit (-d * b) :=
    ⟨g.neg_valid h.1, by rw [g.neg_point h.1, h.2, neg_mul, map_neg]⟩
  unfold scale
  split
  · simpa only [*, one_mul] using hp
  · split
    · simpa only [*, one_mul] using neg (d := 1) (by rwa [one_mul])
    · split
      · exact pos c
      · simpa only [neg_neg] using neg (pos (-c))

private def Dense.addTerm (xs : Dense P) (o : Ops P) (p : P) (t : Term) : Dense P :=
  if t.coeff = 0 then xs else
    xs.modify (fun a => o.add a (scale o p t.coeff)) t.var

private theorem Dense.addTerm_rep {xs : Dense P} {g : Law o H} {system : System}
    {a : Var → Fr} {b : Fr} {p : P} (h : xs.Rep g system a)
    (hp : g.valid p ∧ g.point p = g.commit b) (t : Term) :
    (xs.addTerm o p t).Rep g system (fun v => a v + if t.var = v then t.coeff * b else 0) := by
  unfold Dense.addTerm
  split
  · simp only [*, zero_mul, ite_self, add_zero]
  · have hm := scale_rep hp t.coeff
    refine ⟨?_, ?_, ?_⟩
    · cases t.var <;> simp [Dense.modify, h.1]
    · cases t.var <;> simp [Dense.modify, h.2.1]
    · intro v hv
      rw [Dense.modify_get h _ _ _ hv]
      have ha := h.2.2 v hv
      by_cases hw : t.var = v
      · simp only [ite_eq_left hw]
        exact ⟨g.add_valid ha.1 hm.1, by rw [g.add_point ha.1 hm.1, ha.2, hm.2, map_add]⟩
      · simpa only [ite_eq_right hw, add_zero] using ha

private def addRow (o : Ops P) (p : P) (lc : LC) (xs : Dense P) : Dense P :=
  lc.foldl (fun acc t => acc.addTerm o p t) xs

private theorem addRow_rep {xs : Dense P} {g : Law o H} {system : System}
    {a : Var → Fr} {b : Fr} {p : P} (h : xs.Rep g system a)
    (hp : g.valid p ∧ g.point p = g.commit b) (lc : LC) :
    (addRow o p lc xs).Rep g system (fun v => a v + BellmanQAP.coefficient lc v * b) := by
  induction lc generalizing xs a with
  | nil => simpa [addRow, BellmanQAP.coefficient, LC.eval] using h
  | cons t ts ih =>
    change (addRow o p ts (xs.addTerm o p t)).Rep g system _
    convert ih (Dense.addTerm_rep h hp t) using 1
    funext v
    simp only [BellmanQAP.coefficient, LC.eval_cons, add_mul]
    by_cases he : t.var = v <;> simp [he, add_assoc]

/-- Index the synthesized rows once. The proof uses the public `rowAt`, but
    execution must not index into the R1CS list once per row. -/
private def indexedRow (rows : Array Constraint) (primaryCount : Nat) : Nat → Constraint :=
  fun i =>
    if hi : i < rows.size then rows[i]
    else if i - rows.size < primaryCount then BellmanQAP.densityRow (i - rows.size)
    else ⟨[], [], []⟩

private theorem indexedRow_eq (system : System) : indexedRow system.rows.toArray system.primaryCount = BellmanQAP.rowAt system := by
  funext i
  simp [indexedRow, BellmanQAP.rowAt]

/-- Visit only synthesized and density rows: the remaining domain slots
    are zero on all three sides. Scatter each occurrence to its own wire. -/
private def accumulate (o : Ops P) (count : Nat) (row : Nat → Constraint)
    (side : Constraint → LC) (basis : Array P) (base : Dense P) : Dense P :=
  Nat.fold count
    (fun i _ acc => addRow o (basis[i]?.getD o.zero) (side (row i)) acc) base

private theorem foldRows_rep {g : Law o H} {system : System} {basis : Array P} {base : Dense P}
    {f : Var → Fr} {b : Nat → Fr} (h : base.Rep g system f) (side : Constraint → LC)
    (n : Nat) (hb : ∀ i < n, g.valid (basis[i]?.getD o.zero) ∧
      g.point (basis[i]?.getD o.zero) = g.commit (b i)) :
    (Nat.fold n (fun i _ acc => addRow o (basis[i]?.getD o.zero)
      (side (BellmanQAP.rowAt system i)) acc) base).Rep g system
        (fun v => f v + ∑ i ∈ Finset.range n, BellmanQAP.coefficient
          (side (BellmanQAP.rowAt system i)) v * b i) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Nat.fold_succ, Finset.sum_range_succ, ← add_assoc]
    exact addRow_rep (ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))) (hb n (Nat.lt_succ_self n)) _

private theorem accumulate_rep {g : Law o H} {system : System} {s : Scalars}
    {basis : Array P} {base : Dense P} {f : Var → Fr} {k : Fr}
    (h : base.Rep g system f) (side : Constraint → LC) (hnil : side ⟨[], [], []⟩ = [])
    (hb : ∀ i < BellmanQAP.domainSize system, g.valid (basis[i]?.getD o.zero) ∧
      g.point (basis[i]?.getD o.zero) = g.commit (k * (BellmanQAP.lagrange system i).eval s.tau)) :
    (accumulate o (system.rows.toArray.size + system.primaryCount)
      (indexedRow system.rows.toArray system.primaryCount) side basis base).Rep g system
      (fun v => f v + k * (BellmanQAP.column system side v).eval s.tau) := by
  rw [accumulate, indexedRow_eq, List.size_toArray]
  have he := foldRows_rep (b := fun i => k * (BellmanQAP.lagrange system i).eval s.tau) h side _
    (fun i hi => hb i (hi.trans_le (BellmanQAP.rowCount_le_domainSize system)))
  refine ⟨he.1, he.2.1, fun v hv => ⟨(he.2.2 v hv).1, ?_⟩⟩
  rw [(he.2.2 v hv).2]
  dsimp only
  rw [BellmanQAP.column_eval, Finset.mul_sum]
  apply congrArg (fun x : Fr => g.commit (f v + x))
  calc
    _ = ∑ i ∈ BellmanQAP.indices system, BellmanQAP.coefficient
          (side (BellmanQAP.rowAt system i)) v * (k * (BellmanQAP.lagrange system i).eval s.tau) := by
        apply Finset.sum_subset (Finset.range_mono (BellmanQAP.rowCount_le_domainSize system))
        intro i _ hi
        rw [BellmanQAP.rowAt_padding (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))), hnil]
        simp [BellmanQAP.coefficient, LC.eval]
    _ = _ := by apply Finset.sum_congr rfl; intro i _; ring

private def Dense.sparse (o : Ops P) (xs : Dense P) : Array P :=
  xs.aux.foldl (fun acc p => if o.infinity p then acc else acc.push p)
    (xs.primary.filter (fun p => !o.infinity p))

/-- Reconstruct the initial phase-2 IC/L/A/B queries as in `phase2-0.2.2`.
    Supply only the synthesized R1CS rows, without the input-density suffix.
    No scalar setup witnesses are needed for execution. -/
public def compute (system : System) (l1 : Array G1) (l2 : Array G2) (alpha1 beta1 : Array G1) : Queries :=
  let rows := system.rows.toArray
  let count := rows.size + system.primaryCount
  let row := indexedRow rows system.primaryCount
  let a := Task.spawn fun _ =>
    (accumulate ops1 count row Constraint.a l1 (Dense.zero ops1 system)).sparse ops1
  let b1 := Task.spawn fun _ =>
    (accumulate ops1 count row Constraint.b l1 (Dense.zero ops1 system)).sparse ops1
  let b2 := Task.spawn fun _ =>
    (accumulate ops2 count row Constraint.b l2 (Dense.zero ops2 system)).sparse ops2
  let ext := Task.spawn fun _ =>
    let betaA := accumulate ops1 count row Constraint.a beta1 (Dense.zero ops1 system)
    let betaAAlphaB := accumulate ops1 count row Constraint.b alpha1 betaA
    accumulate ops1 count row Constraint.c l1 betaAAlphaB
  let dense := ext.get
  ⟨dense.primary, dense.aux, a.get, b1.get, b2.get⟩

private theorem array_rep (g : Law o H) (xs : Array P) (n : Nat) (f : Nat → Fr)
    (hs : xs.size = n) (h : ∀ i < n, g.valid (xs[i]?.getD o.zero) ∧
      g.point (xs[i]?.getD o.zero) = g.commit (f i)) :
    (∀ p ∈ xs.toList, g.valid p) ∧
      xs.toList.map g.point = ((List.range n).map f).map g.commit := by
  have atIdx (i : Nat) (hi : i < xs.size) : g.valid xs[i] ∧ g.point xs[i] = g.commit (f i) := by
    simpa only [Array.getElem?_eq_getElem hi, Option.getD_some] using h i (hs ▸ hi)
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact (atIdx i hi).1
  · apply List.ext_getElem
    · simpa using hs
    · intro i hi hj
      simpa using (atIdx i (by simpa using hi)).2

private theorem Dense.primary_rep {g : Law o H} {xs : Dense P} {system : System} {f : Var → Fr}
    (h : xs.Rep g system f) :
    (∀ p ∈ xs.primary.toList, g.valid p) ∧
      xs.primary.toList.map g.point = ((List.range system.primaryCount).map (f ∘ Var.primary)).map g.commit :=
  array_rep g _ _ _ h.1 (fun i hi => h.2.2 (.primary i) hi)

private theorem Dense.aux_rep {g : Law o H} {xs : Dense P} {system : System} {f : Var → Fr}
    (h : xs.Rep g system f) :
    (∀ p ∈ xs.aux.toList, g.valid p) ∧
      xs.aux.toList.map g.point = ((List.range system.auxCount).map (f ∘ Var.aux)).map g.commit :=
  array_rep g _ _ _ h.2.1 (fun i hi => h.2.2 (.aux i) hi)

private theorem sparse_toList (o : Ops P) (xs : Dense P) :
    (xs.sparse o).toList = (xs.primary.toList ++ xs.aux.toList).filter (fun p => !o.infinity p) := by
  have fold (ps : List P) (init : Array P) :
      (ps.foldl (fun acc p => if o.infinity p then acc else acc.push p) init).toList =
        init.toList ++ ps.filter (fun p => !o.infinity p) := by
    induction ps generalizing init with
    | nil => simp
    | cons p ps ih => cases h : o.infinity p <;> simp [h, ih, List.append_assoc]
  rw [Dense.sparse, ← Array.foldl_toList, fold, Array.toList_filter, List.filter_append]

private theorem sparse_map (g : Law o H) (ps : List P) (ss : List Fr)
    (hv : ∀ p ∈ ps, g.valid p) (h : ps.map g.point = ss.map g.commit) :
    (ps.filter (fun p => !o.infinity p)).map g.point = (ss.filter (· != 0)).map g.commit := by
  induction ps generalizing ss with
  | nil => cases ss <;> simp_all
  | cons p ps ih =>
    cases ss with
    | nil => simp at h
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hp := hv p (List.mem_cons_self ..)
      have ht := ih ss (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h.2
      have hz : o.infinity p = true ↔ s = 0 := by
        rw [g.infinity_iff hp, h.1, g.commit_eq_zero]
      by_cases hs : s = 0
      · simp [hs, hz.mpr hs, ht]
      · have hi : o.infinity p = false := Bool.eq_false_iff.mpr (mt hz.mp hs)
        simp [hs, hi, h.1, ht]

private theorem Dense.sparse_rep {g : Law o H} {xs : Dense P} {system : System} {f : Var → Fr}
    (h : xs.Rep g system f) :
    (∀ p ∈ (xs.sparse o).toList, g.valid p) ∧
      (xs.sparse o).toList.map g.point =
        (((wires system).map f).filter (· != 0)).map g.commit := by
  have hp := Dense.primary_rep h
  have ha := Dense.aux_rep h
  rw [sparse_toList]
  have hv : ∀ p ∈ xs.primary.toList ++ xs.aux.toList, g.valid p := by
    intro p hm
    exact (List.mem_append.mp hm).elim (hp.1 p) (ha.1 p)
  refine ⟨fun p hm => hv p (List.mem_filter.mp hm).1, sparse_map g _ _ hv ?_⟩
  simp only [wires, List.map_append, List.map_map, hp.2, ha.2]

private theorem G1Basis.rep {xs : Array G1} {n : Nat} {f : Nat → Fr} (h : G1Basis xs n f)
    (i : Nat) (hi : i < n) : law1.valid (xs[i]?.getD ops1.zero) ∧
      law1.point (xs[i]?.getD ops1.zero) = law1.commit (f i) := by
  have hs : i < xs.size := h.size ▸ hi
  simpa only [Array.getElem?_eq_getElem hs, Option.getD_some, valid1, point1, commit1,
    Function.comp_apply] using h.slot i hs

private theorem G2Basis.rep {xs : Array G2} {n : Nat} {f : Nat → Fr} (h : G2Basis xs n f)
    (i : Nat) (hi : i < n) : law2.valid (xs[i]?.getD ops2.zero) ∧
      law2.point (xs[i]?.getD ops2.zero) = law2.commit (f i) := by
  have hs : i < xs.size := h.size ▸ hi
  simpa only [Array.getElem?_eq_getElem hs, Option.getD_some, valid2, point2, commit2,
    Function.comp_apply] using h.slot i hs

/-- Initial gamma and delta are both one. The radix basis hypothesis is an
    explicit dependency: this theorem does not establish basis provenance,
    finite dense queries, or any of the later contribution transitions. -/
public theorem compute_eq_commitments {system : System} {s : Scalars} {l1 : Array G1} {l2 : Array G2}
    {alpha1 beta1 : Array G1} (h : BasisMatches system s l1 l2 alpha1 beta1)
    (hγ : s.gamma = 1) (hδ : s.delta = 1) : (compute system l1 l2 alpha1 beta1).Matches system s := by
  have hl1 : ∀ i < BellmanQAP.domainSize system,
      law1.valid (l1[i]?.getD ops1.zero) ∧ law1.point (l1[i]?.getD ops1.zero) =
        law1.commit (1 * (BellmanQAP.lagrange system i).eval s.tau) := by
    simpa only [one_mul] using h.l1.rep
  have hl2 : ∀ i < BellmanQAP.domainSize system,
      law2.valid (l2[i]?.getD ops2.zero) ∧ law2.point (l2[i]?.getD ops2.zero) =
        law2.commit (1 * (BellmanQAP.lagrange system i).eval s.tau) := by
    simpa only [one_mul] using h.l2.rep
  have hz1 := Dense.zero_rep law1 system
  have hz2 := Dense.zero_rep law2 system
  have ha := Dense.sparse_rep (accumulate_rep (s := s) (k := 1) hz1 Constraint.a rfl hl1)
  have hb1 := Dense.sparse_rep (accumulate_rep (s := s) (k := 1) hz1 Constraint.b rfl hl1)
  have hb2 := Dense.sparse_rep (accumulate_rep (s := s) (k := 1) hz2 Constraint.b rfl hl2)
  have hab := accumulate_rep (s := s) (k := s.alpha)
    (accumulate_rep (s := s) (k := s.beta) hz1 Constraint.a rfl h.beta1.rep)
    Constraint.b rfl h.alpha1.rep
  have he := accumulate_rep (s := s) (k := 1) hab Constraint.c rfl hl1
  have hic := Dense.primary_rep he
  have hl := Dense.aux_rep he
  have ic_eq : icScalar system s = (fun i => combined system s (.primary i) / s.gamma) := rfl
  have a_eq : aValue system s = (fun v => (BellmanQAP.column system Constraint.a v).eval s.tau) := rfl
  have b_eq : bValue system s = (fun v => (BellmanQAP.column system Constraint.b v).eval s.tau) := rfl
  dsimp only [compute, Task.spawn]
  refine ⟨⟨hic.1, hl.1, ha.1, hb1.1, hb2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [point1, commit1, icScalars, ic_eq, hγ, div_one, combined, BellmanQAP.columns,
      Function.comp_def, zero_add, one_mul] using hic.2
  · simpa only [point1, commit1, lScalars, hδ, div_one, combined, BellmanQAP.columns,
      Function.comp_def, zero_add, one_mul] using hl.2
  · simpa only [point1, commit1, aScalars, a_eq, zero_add, one_mul] using ha.2
  · simpa only [point1, commit1, bScalars, b_eq, zero_add, one_mul] using hb1.2
  · simpa only [point2, commit2, bScalars, b_eq, zero_add, one_mul] using hb2.2

end Zcash.Pools.Sapling.Circuit.BellmanSetupQueries
