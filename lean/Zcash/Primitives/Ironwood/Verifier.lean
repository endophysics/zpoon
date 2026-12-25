import Ironwood.Snark.Soundness.Main
import Ironwood.Arithmetic.FastMsm

/-! Executable decision procedure for the upstream single-bundle predicate.
There is no second proof parser, transcript, query assembler or group equation. -/
namespace Zcash.Primitives.Ironwood

open Zcash Zcash.Snark Zcash.Arithmetic

local instance : Inhabited VestaG := ⟨0⟩

/-- The selected policy supplies a single circuit key, never a worker-selected
key. The count varies per invocation; the circuit, URS and description do not. -/
structure Parameters where
  circuit : Snark.CircuitShape
  urs : URS VestaG
  domain : circuit.k = urs.k
  vk : VerifyingKey circuit Fp VestaG
  description : String
  commit : List Fp → VestaG

namespace Parameters

abbrev shape (k : Parameters) (n : Nat) : Shape :=
  { toCircuitShape := k.circuit, numProofs := n, numPointSets := 5 }

def Accepts (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : Prop :=
  DeployedAcceptsRawBytes (k.shape n) k.urs k.domain k.vk k.vk k.description rows k.commit proof

private def typed (k : Parameters) (n : Nat)
    (commitments : Fin n → Nat → VestaG) (ps : ProofString (k.shape n) Fp VestaG) : Bool :=
  let challenges := deriveChallengesForStatement halo2Transcript (keyDigest k.description)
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
  dsimp only
  cases assemble? k.vk commitments ps
      (deriveChallengesForStatement halo2Transcript (keyDigest k.description) commitments ps) with
  | none => simp
  | some m =>
    simp only [decide_eq_true_eq]
    exact iff_of_eq (congrArg (· = 0) (Msm.evalNat_eq_eval k.urs _))

/-- Validate precisely the columns we will commit and consume the entire payload.
The description check is structural; hashing the supplied text is not enough. -/
def check (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : Bool :=
  match validateInstances? k.vk rows with
  | none => false
  | some valid =>
    let commitments := valid.commitments k.commit
    decide (Describes k.description k.vk k.vk) &&
      decide (∀ p (c : Fin k.circuit.numInstanceColumns), commitments p c ≠ 0) &&
      match (readProof? (k.shape n)).run proof with
      | some (ps, []) => k.typed n commitments ps
      | _ => false

/-- Both directions matter: a rejected or truncated proof cannot be upgraded,
and a complete upstream success cannot be lost in the wrapper. -/
theorem check_iff (k : Parameters) (n : Nat) (rows : RawInstances (k.shape n) Fp)
    (proof : List UInt8) : k.check n rows proof = true ↔ k.Accepts n rows proof := by
  unfold check Accepts DeployedAcceptsRawBytes
  cases valid : validateInstances? k.vk rows with
  | none => simp
  | some v =>
    simp only [Option.some.injEq, DeployedAcceptsBytes,
      Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    cases h : (readProof? (k.shape n)).run proof with
    | none => simp
    | some pair =>
      rcases pair with ⟨ps, _ | ⟨b, tail⟩⟩ <;> simp
      exact fun _ _ => typed_iff k n _ ps

end Parameters
end Zcash.Primitives.Ironwood
