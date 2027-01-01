import Ironwood.Snark.Soundness.Main
import Ironwood.Arithmetic.FastMsm
import Zcash.Primitives.Ironwood.KeyDigestFast

/-! Executable decision procedure for the upstream single-bundle predicate.
There is no second proof parser, transcript, query assembler or group equation. -/
namespace Zcash.Primitives.Ironwood

open Zcash Zcash.Snark Zcash.Arithmetic

local instance : Inhabited VestaG := ⟨0⟩

/-- The selected policy supplies a single circuit key, never a worker-selected
key. The count varies per invocation; the circuit, URS and description do not. -/
structure Parameters where
  circuit : Snark.CircuitShape
  numPointSets : Nat
  urs : URS VestaG
  domain : circuit.k = urs.k
  vk : VerifyingKey circuit Fp VestaG
  description : String
  commit : List Fp → VestaG

/-- Policy for the unread part of an already framed proof payload.
The outer transaction parser and its length rule are separate. -/
inductive ProofSpanReader where
  | exact
  | prefix
  deriving DecidableEq

def ProofSpanReader.Allows (reader : ProofSpanReader) (rest : List UInt8) : Prop :=
  match reader with
  | .exact => rest = []
  | .prefix => True

instance (reader : ProofSpanReader) (rest : List UInt8) : Decidable (reader.Allows rest) := by
  cases reader <;> unfold ProofSpanReader.Allows <;> infer_instance

namespace Parameters

abbrev shape (k : Parameters) (n : Nat) : Shape :=
  { toCircuitShape := k.circuit, numProofs := n, numPointSets := k.numPointSets }

theorem shape_circuit (k : Parameters) (n : Nat) : (k.shape n).toCircuitShape = k.circuit := rfl

def Accepts (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : Prop :=
  DeployedAcceptsRawBytes (k.shape n) k.urs k.domain k.vk k.vk k.description rows k.commit proof

private def typed (k : Parameters) (n : Nat)
    (commitments : Fin n → Nat → VestaG) (ps : ProofString (k.shape n) Fp VestaG) : Bool :=
  let challenges := deriveChallengesForStatement halo2Transcript (keyDigestLinear k.description)
    commitments ps
  match assemble? k.vk commitments ps challenges with
  | none => false
  | some m =>
    have hk : (k.shape n).k = k.urs.k := k.domain
    decide ((hk ▸ m : Msm k.urs.k Fp VestaG).evalNat k.urs = 0)

private theorem typed_iff (k : Parameters) (n : Nat) (commitments : Fin n → Nat → VestaG)
    (ps : ProofString (k.shape n) Fp VestaG) :
    k.typed n commitments ps = true ↔
      DeployedAccepts (k.shape n) k.urs k.domain k.vk commitments ps
        (deriveChallengesForStatement halo2Transcript (keyDigest k.description) commitments ps) := by
  unfold typed DeployedAccepts
  rw [keyDigestLinear_eq]
  dsimp only
  cases assemble? k.vk commitments ps
      (deriveChallengesForStatement halo2Transcript (keyDigest k.description) commitments ps) with
  | none => simp
  | some m =>
    simp only [decide_eq_true_eq]
    exact iff_of_eq (congrArg (· = 0) (Msm.evalNat_eq_eval k.urs _))

/-- Acceptance with an explicit remainder policy. The transcript is derived
from the parsed elements and commitments, never from the unread suffix. -/
def AcceptsWith (k : Parameters) (reader : ProofSpanReader) (n : Nat)
    (rows : RawInstances (k.shape n) Fp) (proof : List UInt8) : Prop :=
  ∃ valid : ValidatedInstances (shape := k.shape n) k.vk,
    validateInstances? k.vk rows = some valid ∧
    Describes k.description k.vk k.vk ∧
    (∀ p (c : Fin k.circuit.numInstanceColumns), valid.commitments k.commit p c ≠ 0) ∧
    ∃ ps rest, (readProof? (k.shape n)).run proof = some (ps, rest) ∧ reader.Allows rest ∧
      DeployedAccepts (k.shape n) k.urs k.domain k.vk (valid.commitments k.commit) ps
        (deriveChallengesForStatement halo2Transcript (keyDigest k.description)
          (valid.commitments k.commit) ps)

theorem acceptsWith_exact (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : k.AcceptsWith .exact n rows proof ↔ k.Accepts n rows proof := by
  simp [AcceptsWith, Accepts, DeployedAcceptsRawBytes, DeployedAcceptsBytes,
    ProofSpanReader.Allows]

/-- Match the same reader and algebraic verifier in both eras; only the outer
remainder test changes. Structural agreement is not a digest comparison. -/
def checkWith (k : Parameters) (reader : ProofSpanReader) (n : Nat)
    (rows : RawInstances (k.shape n) Fp) (proof : List UInt8) : Bool :=
  match validateInstances? k.vk rows with
  | none => false
  | some valid =>
    let commitments := valid.commitments k.commit
    decide (Describes k.description k.vk k.vk) &&
      decide (∀ p (c : Fin k.circuit.numInstanceColumns), commitments p c ≠ 0) &&
      match (readProof? (k.shape n)).run proof with
      | some (ps, rest) => decide (reader.Allows rest) && k.typed n commitments ps
      | none => false

theorem checkWith_iff (k : Parameters) (reader : ProofSpanReader) (n : Nat)
    (rows : RawInstances (k.shape n) Fp) (proof : List UInt8) :
    k.checkWith reader n rows proof = true ↔ k.AcceptsWith reader n rows proof := by
  unfold checkWith AcceptsWith
  cases valid : validateInstances? k.vk rows with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    cases h : (readProof? (k.shape n)).run proof with
    | none => simp
    | some pair =>
      rcases pair with ⟨ps, rest⟩
      simp [typed_iff]

/-- The selected reader binds both the canonical parsed prefix and the exact
unread suffix to the original, unmodified payload. -/
theorem AcceptsWith.span {k : Parameters} {reader : ProofSpanReader} {n : Nat}
    {rows : RawInstances (k.shape n) Fp} {proof : List UInt8}
    (ok : k.AcceptsWith reader n rows proof) :
    ∃ ps rest, (readProof? (k.shape n)).run proof = some (ps, rest) ∧
      reader.Allows rest ∧ proof = serializeProof ps ++ rest ∧
      proof.length = proofLength (k.shape n) + rest.length := by
  obtain ⟨_, _, _, _, ps, rest, run, allowed, _⟩ := ok
  exact ⟨ps, rest, run, allowed, readProof?_eq_some_serialize run, readProof?_length run⟩

/-- The original canonical-only interface is the exact reader. -/
def check (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : Bool :=
  k.checkWith .exact n rows proof

theorem check_iff (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : k.check n rows proof = true ↔ k.Accepts n rows proof :=
  (k.checkWith_iff .exact n rows proof).trans (k.acceptsWith_exact n rows proof)

end Parameters
end Zcash.Primitives.Ironwood
