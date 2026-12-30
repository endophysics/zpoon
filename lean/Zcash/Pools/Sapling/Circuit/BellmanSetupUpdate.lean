module

public import Zcash.Pools.Sapling.Circuit.BellmanSetupBasis

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupUpdate

open R1CS BellmanSetupPairing
open EthLib.Cryptography.Bls (G1 G2)

/-- The challenge R is the legacy transcript-derived point. Check the two
    separate equations of phase2 0.2.2 `verify`, not a random combination. -/
def checkTransition (prev after s sDelta : G1) (r rDelta : G2) (eval : Evaluator := .lean) : Bool :=
  !s.isInfinity && !sDelta.isInfinity && !r.isInfinity && !rDelta.isInfinity &&
    eval.run s rDelta sDelta r && eval.run prev rDelta after r

structure Transition (prev after s sDelta : G1) (r rDelta : G2) : Prop where
  factor : ∃ δ ρ σ η : Fr, ρ ≠ 0 ∧ σ ≠ 0 ∧ η ≠ 0 ∧
    Rep1 prev δ ∧ Rep1 after (δ * ρ) ∧ Rep1 s σ ∧ Rep1 sDelta (σ * ρ) ∧
    Rep2 r η ∧ Rep2 rDelta (η * ρ)

theorem checkTransition_sound {prev after s sDelta : G1} {r rDelta : G2} {δ : Fr} {eval : Evaluator}
    (pv : Rep1 prev δ)
    (av : G1.Valid after ∧ G1.inSubgroup after = true)
    (sv : G1.Valid s ∧ G1.inSubgroup s = true)
    (sdv : G1.Valid sDelta ∧ G1.inSubgroup sDelta = true)
    (rv : G2.Valid r ∧ G2.inSubgroup r = true)
    (rdv : G2.Valid rDelta ∧ G2.inSubgroup rDelta = true)
    (checks : checkTransition prev after s sDelta r rDelta eval = true) :
    ∃ ρ : Fr, ρ ≠ 0 ∧ Rep1 after (δ * ρ) ∧ Transition prev after s sDelta r rDelta := by
  obtain ⟨afterVal, afterRep⟩ := rep1_exists av
  obtain ⟨σ, sRep⟩ := rep1_exists sv
  obtain ⟨sDeltaVal, sDeltaRep⟩ := rep1_exists sdv
  obtain ⟨η, rRep⟩ := rep2_exists rv
  obtain ⟨rDeltaVal, rDeltaRep⟩ := rep2_exists rdv
  simp only [checkTransition, Bool.and_eq_true, Bool.not_eq_true', eval.exactCompare] at checks
  obtain ⟨⟨⟨⟨⟨sf, _⟩, rf⟩, rdf⟩, eqs⟩, eqd⟩ := checks
  have hn := rep2_finite rRep rf
  let ρ := rDeltaVal / η
  have hm : rDeltaVal = η * ρ := by
    change rDeltaVal = η * (rDeltaVal / η)
    rw [← mul_div_assoc, mul_comm η, mul_div_cancel_right₀ _ hn]
  have he (x y : Fr) (h : x * rDeltaVal = y * η) : y = x * ρ := by
    apply mul_right_cancel₀ hn
    rw [← h, hm]
    ring
  have sameS := he _ _ ((compare_iff sRep rDeltaRep sDeltaRep rRep).mp eqs)
  have sameD := he _ _ ((compare_iff pv rDeltaRep afterRep rRep).mp eqd)
  have ρnz : ρ ≠ 0 := div_ne_zero (rep2_finite rDeltaRep rdf) hn
  exact ⟨ρ, ρnz, sameD ▸ afterRep,
    ⟨δ, ρ, σ, η, ρnz, rep1_finite sRep sf, hn, pv, sameD ▸ afterRep,
      sRep, sameS ▸ sDeltaRep, rRep, hm ▸ rDeltaRep⟩⟩

/-- For every ordered H or L slot, `e(final, δG2) = e(initial, g2)`.
    No weighted aggregate takes the place of any individual equation. -/
def checkScaling (n : Nat) (initial final : Nat → G1) (delta : G2) (eval : Evaluator := .lean) : Bool :=
  (List.range n).all fun i => eval.run (final i) delta (initial i) G2.generator

theorem checkScaling_sound {n : Nat} {initial final : Nat → G1} {delta : G2}
    {δ : Fr} {f : Nat → Fr} {eval : Evaluator} (d : Rep2 delta δ) (dn : δ ≠ 0)
    (start : ∀ i < n, Rep1 (initial i) (f i))
    (stop : ∀ i < n, G1.Valid (final i) ∧ (final i).inSubgroup = true)
    (checks : checkScaling n initial final delta eval = true) :
    ∀ i < n, Rep1 (final i) (f i / δ) := by
  simp only [checkScaling, List.all_eq_true, List.mem_range, eval.exactCompare] at checks
  intro i hi
  obtain ⟨v, hv⟩ := rep1_exists (stop i hi)
  have h := (compare_iff hv d (start i hi) gen2).mp (checks i hi)
  rw [mul_one] at h
  exact (eq_div_iff dn).mpr h ▸ hv

end Zcash.Pools.Sapling.Circuit.BellmanSetupUpdate
