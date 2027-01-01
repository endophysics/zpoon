module

public import Zcash.Primitives.PHGR.Key
public import Zcash.Primitives.PHGR.Pairing
public import Zcash.Primitives.EthLib.Base.Except
import Zcash.Primitives.EthLib.Base.Proofs.Except

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Base

def accumulate : G1 → List G1 → List Nat → G1
  | acc, point :: points, n :: ns => accumulate (acc.add (G1.mul (Fr.ofNat n).toNat point)) points ns
  | acc, _, _ => acc

/-- The selected key's encoded IC accumulation has one implicit constant and
one public scalar per ordered query point. Only exact arity is admitted. -/
def inputCommitment (key : VerifyingKey) (inputs : List Nat) : G1 :=
  accumulate key.icBase key.ic inputs

theorem inputCommitment_eq_fold (key : VerifyingKey) (inputs : List Nat)
    (canonical : ∀ n ∈ inputs, n < r) :
    inputCommitment key inputs =
      (key.ic.zip inputs).foldl (fun acc (p, n) => acc.add (G1.mul n p)) key.icBase := by
  have loop (ps : List G1) (ns : List Nat) (acc : G1) (hn : ∀ n ∈ ns, n < r) :
      accumulate acc ps ns = (ps.zip ns).foldl (fun a (p, n) => a.add (G1.mul n p)) acc := by
    induction ps generalizing ns acc with
    | nil => cases ns <;> rfl
    | cons p ps ih =>
      cases ns with
      | nil => rfl
      | cons n ns =>
        simp only [accumulate, List.zip_cons_cons, List.foldl_cons, Fr.toNat_ofNat_lt n (hn n (by simp))]
        exact ih ns _ (fun m hm => hn m (List.mem_cons_of_mem _ hm))
  exact loop key.ic inputs key.icBase canonical

def commitmentAPairs (key : VerifyingKey) (p : Proof) : List (G1 × G2) :=
  [(p.a, key.alphaA), (p.aPrime.neg, G2.generator)]

def commitmentBPairs (key : VerifyingKey) (p : Proof) : List (G1 × G2) :=
  [(key.alphaB, p.b), (p.bPrime.neg, G2.generator)]

def commitmentCPairs (key : VerifyingKey) (p : Proof) : List (G1 × G2) :=
  [(p.c, key.alphaC), (p.cPrime.neg, G2.generator)]

def divisibilityPairs (key : VerifyingKey) (p : Proof) (aWithInputs : G1) : List (G1 × G2) :=
  [(aWithInputs, p.b), (p.h.neg, key.rCZ), (p.c.neg, G2.generator)]

def consistencyPairs (key : VerifyingKey) (p : Proof) (aWithInputs : G1) : List (G1 × G2) :=
  [(p.k, key.gamma), ((aWithInputs.add p.c).neg, key.gammaBeta2), (key.gammaBeta1.neg, p.b)]

/-- The five separately required historical equations, in signed pairing-product
form. The negative G1 operands put the corresponding pairings on the
right-hand side. No products from different equations are combined. This is
an algorithmic verifier relation, not an assertion of knowledge soundness. -/
def VerifierEquation (key : VerifyingKey) (inputs : List Nat) (proof : Proof) : Prop :=
  let aWithInputs := proof.a.add (inputCommitment key inputs)
  PairingProductOne (commitmentAPairs key proof) ∧
  PairingProductOne (commitmentBPairs key proof) ∧
  PairingProductOne (commitmentCPairs key proof) ∧
  PairingProductOne (divisibilityPairs key proof aWithInputs) ∧
  PairingProductOne (consistencyPairs key proof aWithInputs)

/-- Exact proof and production key admission, strong IC with unreduced scalars,
and all five deterministic pairing equations. -/
structure ProofEquation (selected : SelectedKey) (inputs : List Nat) (original : ByteArray) : Prop where
  arity : inputs.length = phgrArity
  canonical : ∀ n ∈ inputs, n < r
  equation : ∃ proof : AdmittedProof original,
    decodeProof original = .ok proof ∧ VerifierEquation selected.key inputs proof.point

/-- Read the verifier conclusion as the five deterministic equations on
the actual original wire representation, without invoking the checker. -/
theorem ProofEquation.represented {selected : SelectedKey} {inputs original}
    (eq : ProofEquation selected inputs original) :
    ∃ proof : Proof, (RawProof.ofWire original).encode = original ∧
      (RawProof.ofWire original).Represents proof ∧ VerifierEquation selected.key inputs proof := by
  obtain ⟨admitted, _, equation⟩ := eq.equation
  exact ⟨admitted.point, admitted.exactBytes, admitted.represents, equation⟩

theorem ProofEquation.scalarValues {selected : SelectedKey} {inputs original}
    (eq : ProofEquation selected inputs original) : (inputs.map Fr.ofNat).map Fr.toNat = inputs := by
  obtain canonical := eq.canonical
  clear eq
  induction inputs with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, Fr.toNat_ofNat_lt n (canonical n (by simp))]
    rw [ih (fun m mem => canonical m (List.mem_cons_of_mem _ mem))]

@[inline] private def checkPairWith (test : List (G1 × G2) → Bool)
    (pairs : List (G1 × G2)) (error : CheckError) : Except CheckError Unit :=
  ensure (test pairs = true) error

@[no_expose] def checkPair := checkPairWith pairingProductCheck

@[inline] private def checkEquationsWith (test : List (G1 × G2) → Bool)
    (key : VerifyingKey) (inputs : List Nat) (proof : Proof) : Except CheckError Unit := do
  checkPairWith test (commitmentAPairs key proof) .commitmentA
  checkPairWith test (commitmentBPairs key proof) .commitmentB
  checkPairWith test (commitmentCPairs key proof) .commitmentC
  let aWithInputs := proof.a.add (inputCommitment key inputs)
  checkPairWith test (divisibilityPairs key proof aWithInputs) .divisibility
  checkPairWith test (consistencyPairs key proof aWithInputs) .consistency

@[no_expose] def checkEquations := checkEquationsWith pairingProductCheck

private theorem checkEquations_iff {key inputs proof} :
    checkEquations key inputs proof = .ok () ↔ VerifierEquation key inputs proof := by
  simp [checkEquations, checkEquationsWith, VerifierEquation, checkPairWith, bind_unit_ok_iff,
    ensure_ok_iff, pairingProductCheck_eq_true]

@[inline] private def checkProofWith (test : VerifyingKey → List Nat → Proof → Except CheckError Unit)
    (selected : SelectedKey) (inputs : List Nat) (proof : ByteArray) : Except CheckError Unit :=
  if inputs.length = selected.key.ic.length then
    if inputs.all (fun n => decide (n < r)) then
      match decodeProof proof with
      | .error e => .error (.proof e)
      | .ok admitted => test selected.key inputs admitted.point
    else .error .scalar
  else .error .arity

/-- `ProofVerifier::Strict` at zcashd `0512e9eb00f97172346e0fac854625d59771e4f7`
calls `r1cs_ppzksnark_online_verifier_strong_IC`: no missing or excess primary
scalars, and no explicitly supplied constant. Reject unreduced integers before
any cast. -/
@[no_expose] def checkProof := checkProofWith checkEquations

/-- Executable reference for the same wire admission and ordered checks,
using the original binary final exponentiation. -/
@[no_expose] def checkProofReference := checkProofWith (checkEquationsWith pairingProductReference)

theorem checkProof_eq_reference : checkProof = checkProofReference :=
  congrArg (fun test => checkProofWith (checkEquationsWith test)) pairingProductCheck_eq_reference

theorem checkProof_iff {selected : SelectedKey} {inputs original} :
    checkProof selected inputs original = .ok () ↔ ProofEquation selected inputs original := by
  have shape : ProofEquation selected inputs original ↔
      inputs.length = phgrArity ∧ (∀ n ∈ inputs, n < r) ∧
        ∃ proof : AdmittedProof original,
          decodeProof original = .ok proof ∧ VerifierEquation selected.key inputs proof.point :=
    ⟨fun h => ⟨h.arity, h.canonical, h.equation⟩, fun ⟨a, c, e⟩ => ⟨a, c, e⟩⟩
  have admitted : inputs.all (fun n => decide (n < r)) = true ↔ ∀ n ∈ inputs, n < r := by
    simp [List.all_eq_true]
  rw [shape, ← admitted]
  by_cases arity : inputs.length = phgrArity
  · by_cases canonical : inputs.all (fun n => decide (n < r)) = true
    · cases h : decodeProof original with
      | error error => simp [checkProof, checkProofWith, selected.arity, arity, canonical, h]
      | ok proof => simp [checkProof, checkProofWith, selected.arity, arity, canonical, h, checkEquations_iff]
    · simp [checkProof, checkProofWith, selected.arity, arity, canonical]
  · simp [checkProof, checkProofWith, selected.arity, arity]

end Zcash.Primitives.PHGR
