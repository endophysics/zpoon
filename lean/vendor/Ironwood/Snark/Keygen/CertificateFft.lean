import Ironwood.Arithmetic.ScalarInvDft

/-! A list radix-2 transform for kernel checking. The deployed implementation's
mutable FFT is not reduced by the checker. Both transforms are identified with
the same finite Fourier sum. -/

namespace Zcash.Snark.Keygen.CertificateFft

open CompElliptic.Curves.Pasta Zcash.Arithmetic

private def split {α : Type} : List α → List α × List α
  | a :: b :: xs => let (l, r) := split xs; (a :: l, b :: r)
  | xs => (xs, [])

private theorem split_length {α : Type} {xs : List α} {n : ℕ} (h : xs.length = 2 * n) :
    (split xs).1.length = n ∧ (split xs).2.length = n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    subst xs
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    match xs with
    | [] => simp at h
    | [_] => simp at h; omega
    | a :: b :: xs =>
      have hn : xs.length = 2 * n := by simp at h; omega
      simp [split, (ih hn).1, (ih hn).2]

private theorem split_getD {α : Type} (xs : List α) (fallback : α) (j : ℕ)
    (h : 2 * j + 1 < xs.length) :
    (split xs).1.getD j fallback = xs.getD (2 * j) fallback ∧
      (split xs).2.getD j fallback = xs.getD (2 * j + 1) fallback := by
  induction j generalizing xs with
  | zero =>
    match xs with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => exact ⟨rfl, rfl⟩
  | succ j ih =>
    match xs with
    | [] => simp at h
    | [_] => simp at h
    | a :: b :: xs =>
      have hj : 2 * j + 1 < xs.length := by simp at h; omega
      have he : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [he]
      exact ih xs hj

/-- The twiddle table is generated linearly, without exponentiation for each butterfly. -/
private def powers (w : Fp) : ℕ → Fp → List Fp
  | 0, _ => []
  | n + 1, x => x :: powers w n (x * w)

private theorem powers_length (w : Fp) (n : ℕ) (x : Fp) : (powers w n x).length = n := by
  induction n generalizing x <;> simp [powers, *]

private theorem powers_getD (w x : Fp) (n j : ℕ) (hj : j < n) :
    (powers w n x).getD j 0 = x * w ^ j := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [powers]
    | succ j =>
      simp only [powers, List.getD_cons_succ, ih _ _ (by omega : j < n), pow_succ']
      rw [mul_assoc]

/-- Decimation in time. Each butterfly reads one pair and emits two outputs;
there are no indexed updates in the kernel-reduced schedule. -/
def radix (w : Fp) : ℕ → List Fp → List Fp
  | 0, xs => xs
  | k + 1, xs =>
    let (a, b) := split xs
    let even := radix (w * w) k a
    let odd := radix (w * w) k b
    let twiddled := List.zipWith (· * ·) (powers w even.length 1) odd
    List.zipWith (· + ·) even twiddled ++ List.zipWith (· - ·) even twiddled

private theorem radix_length (w : Fp) (k : ℕ) (xs : List Fp) (hlen : xs.length = 2 ^ k) :
    (radix w k xs).length = 2 ^ k := by
  induction k generalizing w xs with
  | zero => exact hlen
  | succ k ih =>
    have hs := split_length (show xs.length = 2 * 2 ^ k by rwa [← pow_succ'])
    rw [radix]
    simp only [List.length_append, List.length_zipWith, powers_length,
      ih (w * w) (split xs).1 hs.1, ih (w * w) (split xs).2 hs.2, min_self]
    rw [pow_succ, Nat.mul_two]

private theorem sum_even_odd (f : ℕ → Fp) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      (∑ i ∈ Finset.range n, f (2 * i)) + ∑ i ∈ Finset.range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n), Finset.sum_range_succ (n := n)]
    abel

private theorem half_power (w : Fp) (k : ℕ) (hw : IsPrimitiveRoot w (2 ^ (k + 1))) :
    w ^ 2 ^ k = -1 := by
  have hsq : w ^ 2 ^ k * w ^ 2 ^ k = 1 := by
    rw [← pow_add, ← Nat.mul_two, ← pow_succ, hw.pow_eq_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact False.elim (hw.pow_ne_one_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)) h)
  · exact h

private theorem zip_getD {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β)
    (a : α) (b : β) (c : γ) (j : ℕ) (hx : j < xs.length) (hy : j < ys.length) :
    (List.zipWith f xs ys).getD j c = f (xs.getD j a) (ys.getD j b) := by
  rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith, hx, hy]),
    List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy, List.getElem_zipWith]

private theorem radix_getD (w : Fp) (k : ℕ) (xs : List Fp)
    (hlen : xs.length = 2 ^ k) (hw : IsPrimitiveRoot w (2 ^ k)) (j : ℕ) (hj : j < 2 ^ k) :
    (radix w k xs).getD j 0 = ∑ t ∈ Finset.range (2 ^ k), w ^ (j * t) * xs.getD t 0 := by
  induction k generalizing w xs j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp [radix]
  | succ k ih =>
    let n := 2 ^ k
    have hn : 2 ^ (k + 1) = 2 * n := pow_succ' 2 k
    have hs := split_length (hlen.trans hn)
    have hw' : IsPrimitiveRoot (w * w) n := by
      rw [← pow_two]
      exact hw.pow (by positivity) hn
    let l := radix (w * w) k (split xs).1
    let r := radix (w * w) k (split xs).2
    let tw := powers w n 1
    let v := List.zipWith (· * ·) tw r
    have hl : l.length = n := radix_length _ _ _ hs.1
    have hr : r.length = n := radix_length _ _ _ hs.2
    have ht : tw.length = n := powers_length _ _ _
    have hv : v.length = n := by simp [v, ht, hr]
    have hpos : (List.zipWith (· + ·) l v).length = n := by simp [hl, hv]
    have hsum (q : ℕ) (hq : q < n) :
        (∑ t ∈ Finset.range (2 * n), w ^ (q * t) * xs.getD t 0) =
          l.getD q 0 + w ^ q * r.getD q 0 := by
      rw [sum_even_odd, ih _ _ hs.1 hw' q hq, ih _ _ hs.2 hw' q hq, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        have hcell := split_getD xs 0 t (by
          rw [hlen, hn]
          have := Finset.mem_range.mp ht
          omega)
        rw [hcell.1, ← pow_two, ← pow_mul]
        congr 2
        ring
      · apply Finset.sum_congr rfl
        intro t ht
        have hcell := split_getD xs 0 t (by
          rw [hlen, hn]
          have := Finset.mem_range.mp ht
          omega)
        rw [hcell.2, ← pow_two, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
    have hnegative (q : ℕ) (hq : q < n) :
        (∑ t ∈ Finset.range (2 * n), w ^ ((q + n) * t) * xs.getD t 0) =
          l.getD q 0 - w ^ q * r.getD q 0 := by
      rw [sum_even_odd, sub_eq_add_neg, ih _ _ hs.1 hw' q hq, ih _ _ hs.2 hw' q hq,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        have hcell := split_getD xs 0 t (by
          rw [hlen, hn]
          have := Finset.mem_range.mp ht
          omega)
        rw [hcell.1, ← pow_two, ← pow_mul, show (q + n) * (2 * t) = q * (2 * t) + (2 * n) * t by ring,
          pow_add, pow_mul w (2 * n), ← hn, hw.pow_eq_one, one_pow, mul_one]
        congr 2
        ring
      · apply Finset.sum_congr rfl
        intro t ht
        have hcell := split_getD xs 0 t (by
          rw [hlen, hn]
          have := Finset.mem_range.mp ht
          omega)
        rw [hcell.2, ← pow_two, ← pow_mul,
          show (q + n) * (2 * t + 1) = q * (2 * t + 1) + (2 * n) * t + n by ring,
          pow_add _ _ n, pow_add, pow_mul w (2 * n), ← hn, hw.pow_eq_one, one_pow, mul_one,
          half_power w k hw, mul_neg_one, neg_mul, ← mul_assoc, ← pow_add]
        congr 3
        ring
    rw [radix, hn]
    change ((List.zipWith (· + ·) l (List.zipWith (· * ·) (powers w l.length 1) r)) ++
      (List.zipWith (· - ·) l (List.zipWith (· * ·) (powers w l.length 1) r))).getD j 0 = _
    rw [hl]
    change ((List.zipWith (· + ·) l v) ++ (List.zipWith (· - ·) l v)).getD j 0 = _
    by_cases hjn : j < n
    · rw [List.getD_append _ _ _ _ (by rwa [hpos]),
        zip_getD _ _ _ 0 0 0 _ (by rwa [hl]) (by rwa [hv]),
        zip_getD _ _ _ 0 0 0 _ (by rwa [ht]) (by rwa [hr]), powers_getD _ _ _ _ hjn,
        one_mul, hsum j hjn]
    · have hq : j - n < n := by rw [hn] at hj; omega
      have he : j - n + n = j := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hpos]; omega), hpos,
        zip_getD _ _ _ 0 0 0 _ (by rwa [hl]) (by rwa [hv]),
        zip_getD _ _ _ 0 0 0 _ (by rwa [ht]) (by rwa [hr]), powers_getD _ _ _ _ hq,
        one_mul, ← hnegative (j - n) hq, he]

/-- Exact canonical values of the scaled inverse transform, evaluated by the
list radix implementation rather than the deployed array loop. -/
def scalars (k : ℕ) (xs : List Fp) : List ℕ :=
  (radix (omegaInvOf k) k xs).map fun t => ((((2 : Fp) ^ k)⁻¹) * t).val

theorem scalars_eq (k : ℕ) (hk : k ≤ 32) (xs : List Fp) (hlen : xs.length = 2 ^ k) :
    invDftScalars k xs = scalars k xs := by
  rw [invDftScalars_eq, scalars]
  change List.map ZMod.val _ = List.map (ZMod.val ∘ _) _
  rw [← List.map_map]
  apply congrArg (List.map ZMod.val)
  refine List.ext_getElem ?_ ?_
  · simp [scalarInvDft_length, radix_length _ _ _ hlen, hlen]
  · intro j hj hj'
    have hin : j < 2 ^ k := by simpa [scalarInvDft_length, hlen] using hj
    rw [← List.getD_eq_getElem _ 0 hj, List.getElem_map, ← List.getD_eq_getElem _ 0
      (by simpa [radix_length _ _ _ hlen] using hin),
      scalarInvDft_getD k hk xs hlen ⟨j, hin⟩,
      radix_getD _ _ _ hlen (omegaInvOf_isPrimitiveRoot k hk) _ hin,
      Finset.mul_sum]
    change (∑ t : Fin (2 ^ k),
      ((2 : Fp) ^ k)⁻¹ * omegaInvOf k ^ (j * (t : ℕ)) * xs.getD t 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      ((2 : Fp) ^ k)⁻¹ * omegaInvOf k ^ (j * t) * xs.getD t 0)]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The monomial coefficient row for one Lagrange basis generator. Reuse
successive twiddle powers instead of a separate exponentiation per coefficient. -/
def lagrangeScalars (k j : ℕ) : List ℕ :=
  (powers (powFast (omegaInvOf k) j) (2 ^ k) (((2 : Fp) ^ k)⁻¹)).map ZMod.val

theorem lagrangeScalars_eq (k j : ℕ) :
    (lagrangeRow k j).map ZMod.val = lagrangeScalars k j := by
  unfold lagrangeScalars
  apply congrArg (List.map ZMod.val)
  refine List.ext_getElem (by simp [lagrangeRow_length, powers_length]) ?_
  intro t ht hp
  have ht' : t < 2 ^ k := by simpa only [lagrangeRow_length] using ht
  rw [← List.getD_eq_getElem _ 0 hp, powers_getD _ _ _ _ ht',
    powFast_eq_pow, ← pow_mul]
  simp only [lagrangeRow, List.getElem_map, List.getElem_range]

end Zcash.Snark.Keygen.CertificateFft
