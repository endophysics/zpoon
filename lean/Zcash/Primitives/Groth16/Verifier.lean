module

public import Zcash.Primitives.BLS12381.Proofs
public import Zcash.Primitives.Groth16.CodecProofs
public import Zcash.Primitives.Groth16.Verifier.Equation
public import Zcash.Primitives.Groth16.Verifier.Exec

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls
open Zcash.Pools
open Sapling (SaplingCircuitKind)

/-- The signed-product form, in the final target, independently of the
    product Miller loop and of its one-test final exponentiation. -/
def signedPairingProduct (vk : VerifyingKey) (proof : Proof) (acc : G1) : Fp12 :=
  pairing proof.a proof.b * (pairing vk.alpha (G1.neg vk.beta) *
    (pairing acc (G1.neg vk.gamma) * pairing proof.c (G1.neg vk.delta)))

theorem pairingCheck_verificationPairs_iff (vk : VerifyingKey) (proof : Proof) (acc : G1) :
    pairingCheck (verificationPairs vk proof acc) = true ↔ signedPairingProduct vk proof acc = 1 := by
  simpa [verificationPairs, signedPairingProduct] using
    pairingCheck_toArray_iff [(proof.a, proof.b), (vk.alpha, G1.neg vk.beta),
      (acc, G1.neg vk.gamma), (proof.c, G1.neg vk.delta)]

private theorem cancel_signed {a b positive negative : Fp12} (h : positive * negative = 1) :
    a * negative = b ↔ a = b * positive := by
  constructor
  · intro eq
    calc
      a = a * 1 := (mul_one _).symm
      _ = a * (positive * negative) := congrArg (a * ·) h.symm
      _ = (a * negative) * positive := by ac_rfl
      _ = b * positive := congrArg (· * positive) eq
  · intro eq
    rw [eq, mul_assoc, h, mul_one]

private theorem pair_inverse {a b ai bi : Fp12} (ha : a * ai = 1) (hb : b * bi = 1) :
    (a * b) * (ai * bi) = 1 := by rw [mul_mul_mul_comm, ha, hb, mul_one]

/-- The three negative G2 operands express inversion of the right-hand side
    of the ordinary Groth16 equality. -/
theorem signedPairingProduct_iff {vk : VerifyingKey} {proof : Proof} {acc : G1}
    (hk : vk.Valid) (hp : proof.Valid) (ha : G1.Valid acc) :
    signedPairingProduct vk proof acc = 1 ↔ pairing proof.a proof.b =
      pairing vk.alpha vk.beta * pairing acc vk.gamma * pairing proof.c vk.delta := by
  have hb := BLS12381.pairing_mul_neg_right hk.alpha.1 hk.beta.1 hk.beta.2
  have hg := BLS12381.pairing_mul_neg_right ha hk.gamma.1 hk.gamma.2
  have hd := BLS12381.pairing_mul_neg_right hp.c.1 hk.delta.1 hk.delta.2
  simpa only [signedPairingProduct, one_mul, ← mul_assoc] using
    (cancel_signed (a := pairing proof.a proof.b) (b := 1) (pair_inverse hb (pair_inverse hg hd)))

theorem verify_implies_arity {vk : VerifyingKey} {inputs : List Sapling.Fr} {proof : Proof}
    (h : verify vk inputs proof = true) : vk.ic.length = inputs.length + 1 := by
  cases computed : accumulate vk.ic inputs with
  | none => simp [verify, computed] at h
  | some acc => exact (accumulate_exists vk.ic inputs).mp ⟨acc, computed⟩

/-- Exact arity, ordered semantically interpreted IC accumulation, and the
    independent pairing equality characterize the concrete signed verifier. -/
theorem verify_iff {vk : VerifyingKey} {inputs : List Sapling.Fr} {proof : Proof}
    (hk : vk.Valid) (hp : proof.Valid) : verify vk inputs proof = true ↔ Groth16Equation vk inputs proof := by
  cases computed : accumulate vk.ic inputs with
  | none =>
    have wrongArity : vk.ic.length ≠ inputs.length + 1 := by
      intro len
      obtain ⟨acc, success⟩ := (accumulate_exists vk.ic inputs).mpr len
      simp [computed] at success
    simp [verify, computed, Groth16Equation, wrongArity]
  | some acc =>
    have len := (accumulate_exists vk.ic inputs).mp ⟨acc, computed⟩
    obtain ⟨valid, represents⟩ := accumulate_point (fun p h => (hk.ic p h).1) computed
    simp only [verify, computed, Groth16Equation, len, true_and]
    rw [pairingCheck_verificationPairs_iff, signedPairingProduct_iff hk hp valid,
      pairing_eq_reference hp.a.1 hp.b.1 hp.b.2,
      pairing_eq_reference hk.alpha.1 hk.beta.1 hk.beta.2,
      pairing_eq_reference valid hk.gamma.1 hk.gamma.2, represents,
      pairing_eq_reference hp.c.1 hk.delta.1 hk.delta.2]

/-- The two ways of moving negative terms across the equality agree, with the
    same accumulator and the same mathematical pairing on both sides. -/
theorem sdkIndividualEquation_iff {vk : VerifyingKey} {inputs : List Sapling.Fr} {proof : Proof}
    (hk : vk.Valid) (hp : proof.Valid) :
    SdkIndividualEquation vk inputs proof ↔ Groth16Equation vk inputs proof := by
  by_cases len : vk.ic.length = inputs.length + 1
  · obtain ⟨acc, computed⟩ := (accumulate_exists vk.ic inputs).mpr len
    obtain ⟨valid, represents⟩ := accumulate_point (fun p h => (hk.ic p h).1) computed
    simp only [SdkIndividualEquation, Groth16Equation, len, true_and, ← represents]
    rw [← pairing_eq_reference hp.a.1 hp.b.1 hp.b.2,
      ← pairing_eq_reference hk.alpha.1 hk.beta.1 hk.beta.2,
      ← pairing_eq_reference valid hk.gamma.1 hk.gamma.2,
      ← pairing_eq_reference hp.c.1 hk.delta.1 hk.delta.2,
      ← pairing_neg_eq_reference valid hk.gamma.1 hk.gamma.2,
      ← pairing_neg_eq_reference hp.c.1 hk.delta.1 hk.delta.2]
    have hg := BLS12381.pairing_mul_neg_right valid hk.gamma.1 hk.gamma.2
    have hd := BLS12381.pairing_mul_neg_right hp.c.1 hk.delta.1 hk.delta.2
    rw [cancel_signed (pair_inverse hg hd), ← mul_assoc]
  · simp [SdkIndividualEquation, Groth16Equation, len]

/-- Comparison is conditional on the meaning of this individual invocation
    for these exact decoded operands. It conveys no batch-soundness claim. -/
theorem verify_agrees_individual {vk : VerifyingKey} {inputs : List Sapling.Fr}
    {proof : Proof} {nativeAccepted : Bool} (hk : vk.Valid) (hp : proof.Valid)
    (meaning : nativeAccepted = true ↔ SdkIndividualEquation vk inputs proof) :
    verify vk inputs proof = nativeAccepted := by
  have result := (verify_iff hk hp).trans ((sdkIndividualEquation_iff hk hp).symm.trans meaning.symm)
  cases localAccepted : verify vk inputs proof <;> cases nativeAccepted <;> simp_all

theorem PreparedKey.verify_iff (pvk : PreparedKey) {inputs : List Sapling.Fr} {proof : Proof}
    (hk : pvk.key.Valid) (hp : proof.Valid) : pvk.verify inputs proof = true ↔
      Groth16Equation pvk.key inputs proof := by
  rw [pvk.verify_eq, Groth16.verify_iff hk hp]

/-- The selected role fixes the number of explicit inputs independently of
    the plan contents and of the value of its proof equation. -/
theorem selected_accumulator_complete {k : SaplingCircuitKind} (key : SelectedKey k)
    (inputs : k.Inputs) : ∃ acc, accumulate key.key.ic (saplingExplicitInputs k inputs) = some acc :=
  (accumulate_exists _ _).mpr (by simpa using key.arity)

/-- The public exact-byte claim mentions neither verifier booleans nor a
    native success flag. Encoding, point admission, source instances and the
    independent equation all refer to the same proof and selected key. -/
def SaplingProofEquation {k : SaplingCircuitKind} (key : SelectedKey k) (inputs : k.Inputs)
    (bytes : ByteArray) : Prop :=
  ∃ proof : Proof, proof.Valid ∧ proof.encode = bytes ∧
    Groth16Equation key.key (saplingExplicitInputs k inputs) proof

theorem checkSaplingProof_iff {k : SaplingCircuitKind} {key : SelectedKey k} {inputs : k.Inputs}
    {bytes : ByteArray} : checkSaplingProof key inputs bytes = .ok () ↔
      SaplingProofEquation key inputs bytes := by
  cases decoded : decodeProof bytes with
  | error err =>
    constructor
    · intro success
      simp [checkSaplingProof, decoded] at success
    · rintro ⟨proof, valid, encoded, _⟩
      have success := (decodeProof_iff (raw := bytes) (p := proof)).mpr ⟨valid, encoded⟩
      simp [decoded] at success
  | ok proof =>
    obtain ⟨valid, encoded⟩ := decodeProof_iff.mp decoded
    have check : checkSaplingProof key inputs bytes = .ok () ↔
        verify key.key (saplingExplicitInputs k inputs) proof = true := by
      simp [checkSaplingProof, decoded]
    rw [check, verify_iff key.valid valid]
    constructor
    · exact fun eq => ⟨proof, valid, encoded, eq⟩
    · rintro ⟨other, otherValid, otherEncoded, eq⟩
      have same : decodeProof bytes = .ok other := decodeProof_iff.mpr ⟨otherValid, otherEncoded⟩
      rw [decoded] at same
      cases same
      exact eq

/-- Valid, canonically encoded proofs of the selected equation complete the
    exact-byte check. No extraction or setup statement is inferred. -/
theorem checkSaplingProof_complete {k : SaplingCircuitKind} (key : SelectedKey k) (inputs : k.Inputs)
    {proof : Proof} (valid : proof.Valid) (equation : Groth16Equation key.key
      (saplingExplicitInputs k inputs) proof) : checkSaplingProof key inputs proof.encode = .ok () :=
  checkSaplingProof_iff.mpr ⟨proof, valid, rfl, equation⟩

theorem checkSelectedSaplingProof_eq {k : SaplingCircuitKind} (key : SelectedKey k)
    (inputs : k.Inputs) (bytes : ByteArray) :
    checkSelectedSaplingProof k inputs bytes = checkSaplingProof key inputs bytes := by
  simp [checkSelectedSaplingProof, selectedKey_complete key]

theorem checkSelectedSaplingProof_iff {k : SaplingCircuitKind} {inputs : k.Inputs} {bytes : ByteArray} :
    checkSelectedSaplingProof k inputs bytes = .ok () ↔
    ∃ key : SelectedKey k, selectedKey k = .ok key ∧ SaplingProofEquation key inputs bytes := by
  cases selected : selectedKey k with
  | error err => simp [checkSelectedSaplingProof, selected]
  | ok key => simpa [checkSelectedSaplingProof, selected] using
      (checkSaplingProof_iff (key := key) (inputs := inputs) (bytes := bytes))

end Zcash.Primitives.Groth16
