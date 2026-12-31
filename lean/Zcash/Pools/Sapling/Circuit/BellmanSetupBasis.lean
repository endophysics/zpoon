module

public import Zcash.Pools.Sapling.Circuit.BellmanSetupPairing

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupBasis

open R1CS BellmanSetupPairing
open EthLib.Cryptography.Bls (G1 G2)
open scoped BigOperators

structure Points where
  alpha : G1
  betaG1 : G1
  betaG2 : G2
  tau : G2
  l1 : Array G1
  l2 : Array G2
  alpha1 : Array G1
  beta1 : Array G1
  h : Array G1

abbrev at1 (ps : Array G1) (i : Nat) : G1 := ps[i]?.getD G1.zero
abbrev at2 (ps : Array G2) (i : Nat) : G2 := ps[i]?.getD G1.zero

structure Admitted (p : Points) : Prop where
  alpha : G1.Valid p.alpha ∧ p.alpha.inSubgroup = true
  betaG1 : G1.Valid p.betaG1 ∧ p.betaG1.inSubgroup = true
  betaG2 : G2.Valid p.betaG2 ∧ G2.inSubgroup p.betaG2 = true
  tau : G2.Valid p.tau ∧ G2.inSubgroup p.tau = true
  l1 : ∀ i < p.l1.size, G1.Valid (at1 p.l1 i) ∧ (at1 p.l1 i).inSubgroup = true
  l2 : ∀ i < p.l2.size, G2.Valid (at2 p.l2 i) ∧ G2.inSubgroup (at2 p.l2 i) = true
  alpha1 : ∀ i < p.alpha1.size, G1.Valid (at1 p.alpha1 i) ∧ (at1 p.alpha1 i).inSubgroup = true
  beta1 : ∀ i < p.beta1.size, G1.Valid (at1 p.beta1 i) ∧ (at1 p.beta1 i).inSubgroup = true
  h : ∀ i < p.h.size, G1.Valid (at1 p.h i) ∧ (at1 p.h i).inSubgroup = true

structure Covers (p : Points) (n : Nat) : Prop where
  l1 : p.l1.size = n
  l2 : p.l2.size = n
  alpha1 : p.alpha1.size = n
  beta1 : p.beta1.size = n
  h : p.h.size = n - 1

structure Consistent (p : Points) (sys : System) (tau alpha beta : Fr) : Prop where
  covers : Covers p (BellmanQAP.domainSize sys)
  tauNZ : tau ≠ 0
  alphaNZ : alpha ≠ 0
  betaNZ : beta ≠ 0
  zNZ : (BellmanQAP.vanishing sys).eval tau ≠ 0
  tauRep : Rep2 p.tau tau
  alphaRep : Rep1 p.alpha alpha
  betaG1 : Rep1 p.betaG1 beta
  betaG2 : Rep2 p.betaG2 beta
  l1 : ∀ i < BellmanQAP.domainSize sys,
    Rep1 (at1 p.l1 i) ((BellmanQAP.lagrange sys i).eval tau)
  l2 : ∀ i < BellmanQAP.domainSize sys,
    Rep2 (at2 p.l2 i) ((BellmanQAP.lagrange sys i).eval tau)
  alpha1 : ∀ i < BellmanQAP.domainSize sys,
    Rep1 (at1 p.alpha1 i) (alpha * (BellmanQAP.lagrange sys i).eval tau)
  beta1 : ∀ i < BellmanQAP.domainSize sys,
    Rep1 (at1 p.beta1 i) (beta * (BellmanQAP.lagrange sys i).eval tau)
  h : ∀ i < BellmanQAP.domainSize sys - 1,
    Rep1 (at1 p.h i) (tau ^ i * (BellmanQAP.vanishing sys).eval tau)

/-- Pass the domain root by value: computing it from `sys` inside `all`
    would traverse every R1CS row once per basis slot. -/
@[noinline] def checkSlots (p : Points) (eval : Evaluator) (n : Nat)
    (rootScaled : G1) (root : Fr) : Bool :=
  (List.range n).all (fun i =>
    let u := at1 p.l1 i
    let v := at2 p.l2 i
    let w := root ^ i
    eval.run u p.tau ((u.add rootScaled).mulNat w.val) G2.generator &&
    eval.run u G2.generator G1.generator v &&
    eval.run (at1 p.alpha1 i) G2.generator p.alpha v &&
    eval.run (at1 p.beta1 i) G2.generator p.betaG1 v)

/-- The selected historical radices have nonempty H. The first H point is
    the commitment to Z(τ); the rest is checked by the consecutive recurrence. -/
def check (p : Points) (sys : System) (eval : Evaluator := .lean) : Bool :=
  let n := BellmanQAP.domainSize sys
  let h0 := at1 p.h 0
  let rootScaled := h0.mulNat ((n : Fr)⁻¹).val
  decide (1 < n) && p.l1.size == n && p.l2.size == n && p.alpha1.size == n &&
    p.beta1.size == n && p.h.size == n - 1 &&
    !p.alpha.isInfinity && !p.betaG1.isInfinity && !p.tau.isInfinity && !h0.isInfinity &&
    eval.run p.betaG1 G2.generator G1.generator p.betaG2 &&
    (p.l1.foldl G1.add G1.zero).projectiveEq G1.generator &&
    checkSlots p eval n rootScaled (BellmanQAP.omega sys) &&
    (List.range (n - 2)).all (fun i =>
      eval.run (at1 p.h i) p.tau (at1 p.h (i + 1)) G2.generator)

private theorem foldl_rep (xs : List G1) (vs : List Fr) (len : xs.length = vs.length)
    (slots : ∀ i (hi : i < xs.length), Rep1 xs[i] (vs[i]'(len ▸ hi)))
    {p : G1} {a : Fr} (hp : Rep1 p a) : Rep1 (xs.foldl G1.add p) (a + vs.sum) := by
  induction xs generalizing vs p a with
  | nil =>
    have : vs = [] := List.length_eq_zero_iff.mp len.symm
    simpa [this] using hp
  | cons x xs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have hn : xs.length = vs.length := Nat.succ.inj len
      have hx : Rep1 x v := slots 0 (by simp)
      have htail : ∀ i (hi : i < xs.length), Rep1 xs[i] (vs[i]'(hn ▸ hi)) :=
        fun i hi => slots (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.foldl_cons, List.sum_cons, add_assoc] using ih vs hn htail (rep1_add hp hx)

private theorem range_sum (f : Nat → Fr) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem normalized {ps : Array G1} {n : Nat} {f : Nat → Fr} (len : ps.size = n)
    (slots : ∀ i < n, Rep1 (at1 ps i) (f i))
    (same : (ps.foldl G1.add G1.zero).projectiveEq G1.generator = true) :
    (∑ i ∈ Finset.range n, f i) = 1 := by
  have hz : Rep1 G1.zero 0 := by
    refine ⟨G1.valid_zero, ?_⟩
    rw [G1.toPoint_zero, map_zero, G1.toPoint_mul_generator, G1.ofFr_zero]
  let vs := (List.range n).map f
  have hlen : ps.toList.length = vs.length := by simp [vs, len]
  have hslots (i : Nat) (hi : i < ps.toList.length) :
      Rep1 ps.toList[i] (vs[i]'(hlen ▸ hi)) := by
    have hi' : i < ps.size := by simpa using hi
    have hi'' : i < n := len ▸ hi'
    have h := slots i hi''
    simpa only [vs, List.getElem_map, List.getElem_range, Array.getElem_toList,
      at1, Array.getElem?_eq_getElem hi', Option.getD_some] using h
  have hp : Rep1 (ps.foldl G1.add G1.zero) (∑ i ∈ Finset.range n, f i) := by
    have hf := foldl_rep ps.toList vs hlen hslots hz
    simpa only [Array.foldl_toList, vs, range_sum, zero_add] using hf
  have eq := (G1.projectiveEq_eq_true_iff_toPoint_eq hp.1 gen1.1).mp same
  exact BellmanParameters.commitG1_injective ((rep1_point hp).symm.trans (eq.trans (rep1_point gen1)))

private theorem recover_lagrange (sys : System) (hs : BellmanQAP.Supported sys)
    (tau z : Fr) (zn : z ≠ 0) (f : Nat → Fr)
    (norm : ∑ i ∈ BellmanQAP.indices sys, f i = 1)
    (eq : ∀ i < BellmanQAP.domainSize sys,
      f i * tau = BellmanQAP.node sys i * (f i + (BellmanQAP.domainSize sys : Fr)⁻¹ * z)) :
    z = (BellmanQAP.vanishing sys).eval tau ∧
      ∀ i < BellmanQAP.domainSize sys, f i = (BellmanQAP.lagrange sys i).eval tau := by
  let n := BellmanQAP.domainSize sys
  let Z := (BellmanQAP.vanishing sys).eval tau
  let u := BellmanQAP.node sys
  have hn : (n : Fr) ≠ 0 := by
    have hb : n < Statement.jubjubQ :=
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hs).trans (by decide)
    intro hz
    have h := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hb, ZMod.val_zero] at h
    exact (BellmanQAP.domainSize_pos sys).ne' h
  have hu (i : Nat) : u i ≠ 0 := by
    have htop : u i ^ n = 1 := by
      change (BellmanQAP.omega sys ^ i) ^ n = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, (BellmanQAP.omega_primitive sys hs).pow_eq_one, one_pow]
    rintro h
    rw [h, zero_pow (BellmanQAP.domainSize_pos sys).ne'] at htop
    exact zero_ne_one htop
  have step (i : Nat) (hi : i < n) : f i * (tau - u i) = u i * ((n : Fr)⁻¹ * z) := by
    linear_combination eq i hi
  have hdiff (i : Nat) (hi : i < n) : tau - u i ≠ 0 := by
    intro hz
    have h := step i hi
    rw [hz, mul_zero] at h
    exact (mul_ne_zero (hu i) (mul_ne_zero (inv_ne_zero hn) zn)) h.symm
  have compare (i : Nat) (hi : i < n) :
      f i * Z = (BellmanQAP.lagrange sys i).eval tau * z := by
    apply mul_right_cancel₀ (hdiff i hi)
    rw [show (f i * Z) * (tau - u i) = (f i * (tau - u i)) * Z by ring,
      show ((BellmanQAP.lagrange sys i).eval tau * z) * (tau - u i) =
        ((BellmanQAP.lagrange sys i).eval tau * (tau - u i)) * z by ring,
      step i hi, BellmanQAP.lagrange_factor sys hs i tau]
    change u i * ((n : Fr)⁻¹ * z) * Z = u i * ((n : Fr)⁻¹ * Z) * z
    ring
  have same : (∑ i ∈ BellmanQAP.indices sys, f i * Z) =
      ∑ i ∈ BellmanQAP.indices sys, (BellmanQAP.lagrange sys i).eval tau * z :=
    Finset.sum_congr rfl fun i hi => compare i (Finset.mem_range.mp hi)
  rw [← Finset.sum_mul, ← Finset.sum_mul, norm, BellmanQAP.sum_lagrange_eval sys hs tau,
    one_mul, one_mul] at same
  refine ⟨same.symm, fun i hi => mul_right_cancel₀ zn ?_⟩
  exact same ▸ compare i hi

private theorem h_progress (p : Points) {tau z : Fr} (ht : Rep2 p.tau tau)
    (hz : Rep1 (at1 p.h 0) z) (hp : Admitted p) (n : Nat) (len : p.h.size = n - 1)
    (eq : ∀ i < n - 2, compare (at1 p.h i) p.tau (at1 p.h (i + 1)) G2.generator = true) :
    ∀ i < n - 1, Rep1 (at1 p.h i) (tau ^ i * z) := by
  intro i
  induction i with
  | zero => intro _; simpa using hz
  | succ i ih =>
    intro hi
    obtain ⟨w, hw⟩ := rep1_exists (hp.h (i + 1) (by omega))
    have eqw := (compare_iff (ih (by omega)) ht hw gen2).mp (eq i (by omega))
    have same : w = tau ^ (i + 1) * z := by simp only [mul_one] at eqw; rw [← eqw, pow_succ]; ring
    exact same ▸ hw

/-- This establishes one joint τ, α, β for every basis point. The proof
    uses only subgroup spanning, exact pairing and field laws. -/
theorem check_sound {p : Points} {sys : System} {eval : Evaluator} (hs : BellmanQAP.Supported sys)
    (hp : Admitted p) (hc : check p sys eval = true) :
    ∃ tau alpha beta, Consistent p sys tau alpha beta := by
  simp only [check, checkSlots, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, eval.exactCompare] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, l1⟩, l2⟩, a1⟩, b1⟩, hh⟩, af⟩, bf⟩, tf⟩, zf⟩, bc⟩, norm⟩, slots⟩, powers⟩ := hc
  obtain ⟨tau, ht⟩ := rep2_exists hp.tau
  obtain ⟨alpha, ha⟩ := rep1_exists hp.alpha
  obtain ⟨beta, hb⟩ := rep1_exists hp.betaG1
  obtain ⟨beta', hb'⟩ := rep2_exists hp.betaG2
  obtain ⟨z, hz⟩ := rep1_exists (hp.h 0 (by omega))
  have sameBeta : beta = beta' := by simpa only [mul_one, one_mul] using (compare_iff hb gen2 gen1 hb').mp bc
  subst beta'
  classical
  let f (i : Nat) : Fr := if hi : i < BellmanQAP.domainSize sys then
    Classical.choose (rep1_exists (hp.l1 i (l1 ▸ hi))) else 0
  have rf (i : Nat) (hi : i < BellmanQAP.domainSize sys) : Rep1 (at1 p.l1 i) (f i) := by
    dsimp only [f]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (rep1_exists (hp.l1 i (l1 ▸ hi)))
  have bary (i : Nat) (hi : i < BellmanQAP.domainSize sys) :=
    (compare_iff (rf i hi) ht (rep1_mul (rep1_add (rf i hi)
      (rep1_mul hz ((BellmanQAP.domainSize sys : Fr)⁻¹))) (BellmanQAP.node sys i)) gen2).mp
      (slots i hi).1.1.1
  have zNZ := rep1_finite hz zf
  obtain ⟨hz', hLag⟩ := recover_lagrange sys hs tau z zNZ f (normalized l1 rf norm)
    (fun i hi => by simpa only [mul_one] using bary i hi)
  have l1Rep (i : Nat) (hi : i < BellmanQAP.domainSize sys) :
      Rep1 (at1 p.l1 i) ((BellmanQAP.lagrange sys i).eval tau) := hLag i hi ▸ rf i hi
  have l2Rep (i : Nat) (hi : i < BellmanQAP.domainSize sys) :
      Rep2 (at2 p.l2 i) ((BellmanQAP.lagrange sys i).eval tau) := by
    obtain ⟨v, hv⟩ := rep2_exists (hp.l2 i (l2 ▸ hi))
    have eq := (compare_iff (l1Rep i hi) gen2 gen1 hv).mp (slots i hi).1.1.2
    rw [mul_one, one_mul] at eq
    exact eq.symm ▸ hv
  refine ⟨tau, alpha, beta, ⟨⟨l1, l2, a1, b1, hh⟩, rep2_finite ht tf, rep1_finite ha af,
    rep1_finite hb bf, hz' ▸ zNZ, ht, ha, hb, hb', l1Rep, l2Rep, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨v, hv⟩ := rep1_exists (hp.alpha1 i (a1 ▸ hi))
    have eq := (compare_iff hv gen2 ha (l2Rep i hi)).mp (slots i hi).1.2
    rw [mul_one] at eq
    exact eq ▸ hv
  · intro i hi
    obtain ⟨v, hv⟩ := rep1_exists (hp.beta1 i (b1 ▸ hi))
    have eq := (compare_iff hv gen2 hb (l2Rep i hi)).mp (slots i hi).2
    rw [mul_one] at eq
    exact eq ▸ hv
  · exact h_progress p ht (hz' ▸ hz) hp _ hh powers

end Zcash.Pools.Sapling.Circuit.BellmanSetupBasis
