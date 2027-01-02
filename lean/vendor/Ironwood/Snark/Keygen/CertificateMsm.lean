import Ironwood.Arithmetic.NatKernelEquiv

/-! Projective checkpoints for checking Pasta commitments in bounded windows. -/

namespace Zcash.Snark.Keygen.CertificateMsm

open CompElliptic.Curves.Pasta.Fast
open NatKernel Projective

/-- Factor the complete RCB addition into pairwise cross-products and postpone
modular reduction to the three output coordinates. Neither input needs to be
normalized or nonzero. -/
def add (p q : P3) : P3 :=
  let u := p.x * q.y + p.y * q.x
  let v := p.y * q.z + p.z * q.y
  let w := p.x * q.z + p.z * q.x
  let a := 3 * p.x * q.x
  let b := p.y * q.y
  let c := 15 * p.z * q.z
  ⟨fsub (u * b) (u * c + 15 * v * w),
    fsub (b * b + 15 * a * w) (c * c),
    (v * (b + c) + a * u) % qv⟩

private theorem toPVes_add (p q : P3) : toPVes (add p q) = PVes.padd (toPVes p) (toPVes q) := by
  simp only [add, PVes.padd, toPVes, PVes.mk.injEq, cast_fsub, qv_eq, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by ring, by ring, by ring⟩

private theorem repr_inj {a b : ℕ} (ha : a < qv) (hb : b < qv)
    (h : (a : Fq) = (b : Fq)) : a = b := by
  have h := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, ← qv_eq, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h

private theorem add_eq (p q : P3) : add p q = padd p q := by
  have h := (toPVes_add p q).trans (toPVes_padd p q).symm
  simp only [toPVes, PVes.mk.injEq] at h
  rcases h with ⟨hx, hy, hz⟩
  have ltMod (n : ℕ) : n % qv < qv := Nat.mod_lt n qv_pos
  have ex : (add p q).x = (padd p q).x := repr_inj (ltMod _) (ltMod _) hx
  have ey : (add p q).y = (padd p q).y := repr_inj (ltMod _) (ltMod _) hy
  have ez : (add p q).z = (padd p q).z := repr_inj (ltMod _) (ltMod _) hz
  generalize add p q = r at ex ey ez ⊢
  generalize padd p q = s at ex ey ez ⊢
  cases r; cases s
  cases ex; cases ey; cases ez
  rfl

/-- A sparse complete binary index tree. Kernel reduction of `Array.modify`
traverses a list; updating this tree instead needs only one root-to-leaf path. -/
private inductive Buckets
  | empty
  | leaf (value : P3)
  | branch (left right : Buckets)

private def Buckets.left : Buckets → Buckets
  | .branch l _ => l
  | _ => .empty

private def Buckets.right : Buckets → Buckets
  | .branch _ r => r
  | _ => .empty

private def Buckets.value : Buckets → P3
  | .leaf p => p
  | _ => pid

private def Buckets.get (b : Buckets) : Nat → Nat → P3
  | 0, _ => b.value
  | h + 1, i => if i < 2 ^ h then b.left.get h i else b.right.get h (i - 2 ^ h)

private def Buckets.insert (b : Buckets) : Nat → Nat → P3 → Buckets
  | 0, _, p => .leaf (add b.value p)
  | h + 1, i, p =>
    if i < 2 ^ h then .branch (b.left.insert h i p) b.right
    else .branch b.left (b.right.insert h (i - 2 ^ h) p)

private theorem Buckets.get_empty (h i : ℕ) : Buckets.empty.get h i = pid := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp only [get, left, right]
    split <;> apply ih

private theorem Buckets.get_insert (h i j : ℕ) (b : Buckets) (p : P3)
    (hi : i < 2 ^ h) (hj : j < 2 ^ h) :
    (b.insert h i p).get h j = if j = i then padd (b.get h j) p else b.get h j := by
  induction h generalizing i j b with
  | zero =>
    have : j = i := by simp at hi hj; omega
    simp [insert, get, value, this, add_eq]
  | succ h ih =>
    have hsplit : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
    rw [hsplit] at hi hj
    by_cases hli : i < 2 ^ h <;> by_cases hlj : j < 2 ^ h
    · simp only [insert, get, ite_eq_left hli, ite_eq_left hlj]
      exact ih i j b.left hli hlj
    · have hne : j ≠ i := by omega
      simp [insert, get, right, hli, hlj, hne]
    · have hne : j ≠ i := by omega
      simp [insert, get, left, hli, hlj, hne]
    · have heq : j - 2 ^ h = i - 2 ^ h ↔ j = i := by omega
      simp only [insert, get, ite_eq_right hli, ite_eq_right hlj]
      change (b.right.insert h (i - 2 ^ h) p).get h (j - 2 ^ h) = _
      rw [ih (i - 2 ^ h) (j - 2 ^ h) b.right (by omega) (by omega), if_congr heq]
      all_goals rfl

private def treeStep (c : Nat) (b : Buckets) (t : Nat × P3) : Buckets :=
  if t.1 = 0 then b else b.insert c (t.1 - 1) t.2

private theorem scatter_eq (c : Nat) (terms : List (Nat × P3))
    (lim : ∀ t ∈ terms, t.1 < 2 ^ c) (a : Array P3) (b : Buckets)
    (hlen : a.size = 2 ^ c - 1)
    (hview : ∀ i (hi : i < a.size), a[i] = b.get c i) :
    ∀ i (hi : i < (terms.foldl scatterStep a).size),
      (terms.foldl scatterStep a)[i] = (terms.foldl (treeStep c) b).get c i := by
  induction terms generalizing a b with
  | nil => exact hview
  | cons t ts ih =>
    simp only [List.foldl_cons]
    refine ih (fun t ht => lim t (List.mem_cons_of_mem _ ht)) _ _ ?_ ?_
    · unfold scatterStep
      split <;> simp [hlen]
    · intro i hi
      unfold scatterStep at hi ⊢
      unfold treeStep
      by_cases ht : t.1 = 0
      · simpa only [ht, ite_true] using hview i (by simpa only [ht, ite_true] using hi)
      · simp only [ht, ite_false] at hi ⊢
        have hi' : i < a.size := by simpa only [Array.size_modify] using hi
        have hlt : t.1 < 2 ^ c := lim t List.mem_cons_self
        rw [Array.getElem_modify hi, Buckets.get_insert _ _ _ _ _ (by omega) (by omega)]
        rw [hview i hi']
        simp only [eq_comm (a := t.1 - 1)]

private def descend (a : P3) (acc : P3 × P3) : P3 × P3 :=
  let running := add acc.1 a
  (running, add acc.2 running)

/-- Check one radix window independently; the checkpoint covers all digits at
this position, including leading zeroes, not a sampled subset of the terms. -/
def window (c i : Nat) (terms : List (Nat × P3)) : P3 :=
  let base := 2 ^ c
  let scale := base ^ i
  let digits := terms.map fun t => (t.1 / scale % base, t.2)
  let buckets := digits.foldl (treeStep c) .empty
  (((List.range (base - 1)).map (buckets.get c)).foldr descend (pid, pid)).2

theorem window_eq (c i : Nat) (terms : List (Nat × P3)) :
    window c i terms = windowValue (2 ^ c) i terms := by
  let base := 2 ^ c
  let digits := terms.map fun t => (t.1 / base ^ i % base, t.2)
  let initial := Array.replicate (base - 1) pid
  have hlim : ∀ t ∈ digits, t.1 < 2 ^ c := by
    intro t ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact Nat.mod_lt _ (by positivity)
  have hsize : ∀ (ts : List (Nat × P3)) (a : Array P3),
      (ts.foldl scatterStep a).size = a.size := by
    intro ts
    induction ts with
    | nil => intro a; rfl
    | cons t ts ih =>
      intro a
      rw [List.foldl_cons, ih]
      unfold scatterStep
      split <;> simp
  have hview := scatter_eq c digits hlim initial .empty (by simp [initial, base])
    (by intro j hj; simp [initial, Buckets.get_empty])
  have hs : (digits.foldl scatterStep initial).toList =
      (List.range (base - 1)).map ((digits.foldl (treeStep c) .empty).get c) := by
    refine List.ext_getElem (by simp [hsize, initial]) ?_
    intro j hj _
    simp only [Array.getElem_toList, List.getElem_map, List.getElem_range]
    exact hview j _
  have h : descend = accStep := by
    funext a acc
    simp only [descend, accStep, add_eq]
  simp only [window, windowValue, bucketScatter, h]
  rw [← hs]

/-- Horner recombination, checked separately from the independently evaluated windows. -/
def recombine (c : Nat) (windows : List P3) : P3 :=
  windows.foldr (fun v acc => add ((List.range c).foldl (fun a _ => add a a) acc) v) pid

theorem msm_eq_recombine (c : ℕ) (terms : List (ℕ × P3)) :
    msm c terms = recombine c ((List.range ((256 + c - 1) / c)).map
      fun i => window c i terms) := by
  simp only [msm, window_eq, recombine, pdoublings, add_eq]

/-- Product spelling permits the ordinary kernel-checkable natural equality. -/
def coords (p : P3) : ℕ × ℕ × ℕ := (p.x, p.y, p.z)

theorem coords_injective : Function.Injective coords := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [coords, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

end Zcash.Snark.Keygen.CertificateMsm
