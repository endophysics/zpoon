module

public import Zcash.Primitives.Groth16.CodecProofs
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.PairingAte
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Equiv

@[expose] public section

namespace Zcash.Primitives.Groth16.SetupKeyChecks

open EthLib.Cryptography.Bls
open scoped EthLib.Cryptography.Bls.Fr

/-- Two exact cross-group equations are checked separately, not batched
    with random weights. This test computes no scalar witness. -/
def checkCommonMultiple (p : G1) (q : G2) : Bool :=
  pairingCheck #[(p, G2.generator), (G1.neg G1.generator, q)]

/-- A common scalar as a mathematical relation between two public points. -/
def CommonMultiple (p : G1) (q : G2) : Prop :=
  ∃ x : Fr, G1.Represents p x ∧ G2.Represents q x

private theorem checkCommonMultiple_of_representatives {p : G1} {q : G2} {a b : Fr}
    (hp : G1.Represents p a) (hq : G2.Represents q b) :
    checkCommonMultiple p q = true ↔ a = b := by
  unfold checkCommonMultiple
  rw [pairingLaws.two_pairs hp G2.represents_generator G1.represents_generator.neg hq]
  simp [sub_eq_add_neg, ← sub_eq_zero]

theorem checkCommonMultiple_iff {p : G1} {q : G2}
    (hp : G1.Valid p ∧ G1.inSubgroup p = true) (hq : G2.Valid q ∧ G2.inSubgroup q = true) :
    checkCommonMultiple p q = true ↔ CommonMultiple p q := by
  constructor
  · intro h
    obtain ⟨a, aRep⟩ := G1.exists_mul_generator_of_inSubgroup hp.1 hp.2
    obtain ⟨b, bRep⟩ := G2.exists_mul_generator_of_inSubgroup hq.1 hq.2
    have same := (checkCommonMultiple_of_representatives ⟨hp.1, aRep⟩ ⟨hq.1, bRep⟩).mp h
    exact ⟨a, ⟨hp.1, aRep⟩, ⟨hq.1, same.symm ▸ bRep⟩⟩
  · rintro ⟨x, pRep, qRep⟩
    exact (checkCommonMultiple_of_representatives pRep qRep).mpr rfl

/-- The selected historical setup uses the standard generators and unit
    gamma. Checking these public consequences does not certify the circuit
    queries or an honest setup. -/
structure Holds (key : VerifyingKey) : Prop where
  alphaFinite : key.alpha.isInfinity = false
  betaFinite : key.beta.isInfinity = false
  deltaFinite : key.delta.isInfinity = false
  gammaStandard : G2.toPoint key.gamma = G2.toPoint G2.generator
  betaCommon : CommonMultiple key.betaG1 key.beta
  deltaCommon : CommonMultiple key.deltaG1 key.delta

def check (key : VerifyingKey) : Bool :=
  !key.alpha.isInfinity && !key.beta.isInfinity && !key.delta.isInfinity &&
    key.gamma.projectiveEq G2.generator &&
    checkCommonMultiple key.betaG1 key.beta && checkCommonMultiple key.deltaG1 key.delta

@[simp] theorem check_iff {key : VerifyingKey} (valid : key.Valid) :
    check key = true ↔ Holds key := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true',
    G2.projectiveEq_eq_true_iff_toPoint_eq valid.gamma.1 G2.valid_generator,
    checkCommonMultiple_iff valid.betaG1 valid.beta, checkCommonMultiple_iff valid.deltaG1 valid.delta]
  exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, d⟩, g⟩, bc⟩, dc⟩ => ⟨a, b, d, g, bc, dc⟩,
    fun h => ⟨⟨⟨⟨⟨h.alphaFinite, h.betaFinite⟩, h.deltaFinite⟩, h.gammaStandard⟩, h.betaCommon⟩, h.deltaCommon⟩⟩

end Zcash.Primitives.Groth16.SetupKeyChecks
