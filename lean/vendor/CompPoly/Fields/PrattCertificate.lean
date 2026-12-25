/-
Copyright (c) 2020 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
ZPOON: retain just the list-certificate checker; leaves use Mathlib's norm_num.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

section New

lemma Nat.Prime.dvd_mul_list {p : ℕ} {l : List ℕ} (h : p.Prime) :
    p ∣ l.prod ↔ ∃ r ∈ l, p ∣ r := by
  constructor
  · intro hdiv
    induction l with
    | nil =>
      simp at *
      rw [hdiv] at h
      aesop
    | cons hd tl ih =>
      rw [List.prod_cons] at hdiv
      rcases h.dvd_mul.mp hdiv with (hdiv|hdiv)
      · use hd
        simp only [List.mem_cons, true_or, true_and]
        exact hdiv
      · rcases ih hdiv with ⟨r, hr, hdiv⟩
        use r
        simp at *
        exact ⟨Or.inr hr, hdiv⟩
  · intro h
    rcases h with ⟨r, hr, hdiv⟩
    rw [←List.prod_erase hr]
    exact h.dvd_mul.mpr (Or.inl hdiv)

/-- Recursive form of a Pratt certificate for `p`, which may take in Pratt certificates
  for a list of prime powers `r` less than `p` whose product is equal to `p - 1`. -/
inductive PrattPartList : (p : ℕ) → (a : ZMod p) → ℕ → Prop
  | prime : {p : ℕ} → {a : ZMod p} → (n k nk : ℕ) → n.Prime →
      a ^ ((p - 1) / n) ≠ 1 → n ^ k = nk → PrattPartList p a nk
  | split : {p : ℕ} → {a : ZMod p} → {n : ℕ} → (list : List ℕ) →
      (∀ r ∈ list, PrattPartList p a r) → list.prod = n → PrattPartList p a n

/-- Alternative form of a Pratt certificate for `p`, which may take in Pratt certificates
  for a list of prime powers `r` less than `p` whose product is equal to `p - 1`. -/
structure PrattCertificate' (p : ℕ) : Type where
  a : ZMod p
  pow_eq_one : a ^ (p - 1) = 1
  part : PrattPartList p a (p - 1)

theorem PrattPartList.out {p : ℕ} {a : ZMod p} {n : ℕ} (h : PrattPartList p a n) :
    ∀ q : ℕ, q.Prime → q ∣ n → a ^ ((p - 1) / q) ≠ 1 := by
  induction h with
  | prime n' k nk hprime hpow hnk =>
      subst hnk
      intro q hq hdiv
      cases (Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hdiv)
      exact hpow
  | split list hprev hprod ih =>
    rw [←hprod]
    intro q hq hdiv
    rcases hq.dvd_mul_list.mp hdiv with ⟨r, hr, hdiv⟩
    · exact ih r hr q hq hdiv

theorem PrattCertificate'.out {p : ℕ} (c : PrattCertificate' p) : p.Prime :=
  lucas_primality p c.a c.pow_eq_one c.part.out

end New
