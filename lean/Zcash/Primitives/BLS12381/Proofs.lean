module

public import Zcash.Primitives.BLS12381
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.PairingAte

@[expose] public section

namespace Zcash.Primitives.BLS12381

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Bls.TwistFrobenius (g2Hom)

/-- The arithmetic port supplies the concrete subgroup pairing law; the
    point representation and matching list lengths are premises of the law. -/
theorem pairingLaws : PairingLaws := EthLib.Cryptography.Bls.pairingLaws

/-- The shared Miller loop and cube test implement the product of fully
    reduced pairings, not a comparison of unreduced Miller values. -/
theorem pairingCheck_iff (pairs : List (G1 × G2)) :
    pairingCheck pairs.toArray = true ↔ (pairs.map fun (p, q) => pairing p q).prod = 1 :=
  pairingCheck_toArray_iff pairs

/-- Prepared lines are equivalent to an ordinary call when they come from the
    very same ordered array of pairs. Arbitrary lines have no such guarantee. -/
theorem pairingCheckLines_eq (pairs : Array (G1 × G2)) :
    pairingCheckLines (pairs.map fun (p, q) => (p, pairingLines q)) = pairingCheck pairs := rfl

theorem pairing_of_left_infinity {p : G1} (q : G2) (hp : p.isInfinity = true) :
    pairing p q = 1 :=
  pairing_eq_one_of_pairFactor (pairFactor_eq_none (by rw [hp, Bool.true_or]))

theorem pairing_of_right_infinity (p : G1) {q : G2} (hq : q.isInfinity = true) :
    pairing p q = 1 :=
  pairing_eq_one_of_pairFactor (pairFactor_eq_none (by rw [hq, Bool.or_true]))

private theorem g2Hom_mem {q : G2} (hq : G2.Valid q) (hs : G2.inSubgroup q = true) :
    g2Hom (G2.toPoint q) ∈ Ate.g2Subgroup := by
  obtain ⟨n, _, hn⟩ := G2.exists_mulNat_generator_of_inSubgroup hq hs
  rw [hn, G2.toPoint_mulNat G2.valid_generator, map_nsmul]
  exact Ate.g2Subgroup.nsmul_mem (AddSubgroup.mem_zmultiples Ate.g2Point) n

/-- The right addition law applies to prime-subgroup arguments and only
    requires curve validity on the left. It includes a sum equal to infinity. -/
theorem pairing_add_right {p : G1} {q r : G2} (hp : G1.Valid p)
    (hq : G2.Valid q) (hr : G2.Valid r)
    (hs : G2.inSubgroup q = true) (ht : G2.inSubgroup r = true) :
    pairing p (G2.add q r) = pairing p q * pairing p r := by
  cases hi : p.isInfinity with
  | true => rw [pairing_of_left_infinity _ hi, pairing_of_left_infinity _ hi,
      pairing_of_left_infinity _ hi, mul_one]
  | false =>
    change EthLib.Cryptography.Bls.pairing p (G2.add q r) =
      EthLib.Cryptography.Bls.pairing p q * EthLib.Cryptography.Bls.pairing p r
    rw [Ate.pairing_eq_ateValue hp hi (G2.valid_add hq hr) (G2.inSubgroup_add hq hr hs ht),
      Ate.pairing_eq_ateValue hp hi hq hs, Ate.pairing_eq_ateValue hp hi hr ht,
      G2.toPoint_add hq hr, map_add,
      Ate.ateValue_add_right (Ate.frobenius_g1Hom _) (g2Hom_mem hq hs) (g2Hom_mem hr ht),
      mul_pow]

/-- A signed term uses the inverse of the matching unsigned pairing, including
    when one of the inputs is infinity. -/
theorem pairing_mul_neg_right {p : G1} {q : G2} (hp : G1.Valid p)
    (hq : G2.Valid q) (hs : G2.inSubgroup q = true) :
    pairing p q * pairing p (G2.neg q) = 1 := by
  have hneg := G2.valid_neg hq
  rw [← pairing_add_right hp hq hneg hs (G2.inSubgroup_neg hq hs)]
  apply pairing_of_right_infinity
  rw [G2.isInfinity_eq_true_iff_toPoint_eq_zero (G2.valid_add hq hneg),
    G2.toPoint_add hq hneg, G2.toPoint_neg hq, add_neg_cancel]

theorem pairing_neg_right {p : G1} {q : G2} (hp : G1.Valid p)
    (hq : G2.Valid q) (hs : G2.inSubgroup q = true) :
    pairing p (G2.neg q) = (pairing p q).inverse :=
  eq_inv_of_mul_eq_one_right (pairing_mul_neg_right hp hq hs)

end Zcash.Primitives.BLS12381
