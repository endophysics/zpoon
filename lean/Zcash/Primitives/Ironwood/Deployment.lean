import Ironwood.Snark.Keygen.InstanceCapture
import Ironwood.Snark.Soundness.Action.ByteAcceptance
import Zcash.Primitives.Ironwood.PostNu63
import Zcash.Pools.Orchard.Statement.Ironwood
import Zcash.Primitives.Ironwood.Transport

/-! This is the expensive, certificate-bearing layer. The ordinary adapter and
checker clients need neither circuit keygen nor the extraction development. -/
namespace Zcash.Primitives.Ironwood.Deployment

open Zcash Zcash.Snark Zcash.Arithmetic Zcash.Snark.Keygen
open Zcash.Circuits.Action (actionCircuit actionCircuit_publicInputRows_zero)
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas Zcash.Pools.Orchard.Statement.Ironwood

local instance : Inhabited VestaG := ⟨0⟩

abbrev params (b : Input) := actionProofParamsFor b.actions.length
abbrev shape (b : Input) := AdaptiveActionStatementShape (params b)

/-- Use all the original `g` generators, `u`, and `w` in their labelled slots. -/
private def splitBasis (k : Nat) (eq : k = Fixture.capturedURS.k) :
    {basis : AugmentedIndex (2 ^ k) → VestaG // ursOfAugmentedBasis k basis = Fixture.capturedURS} := by
  subst k
  exact ⟨_, ursOfAugmentedBasis_augmentedBasis Fixture.capturedURS⟩

def basis (b : Input) : AugmentedIndex (2 ^ (shape b).k) → VestaG :=
  (splitBasis _ (congrArg (fun s : Shape => s.k) (actionShapeFor_eq_fixtureShape b.actions.length))).val

theorem basis_eq (b : Input) : ursOfAugmentedBasis (shape b).k (basis b) = Fixture.capturedURS :=
  (splitBasis _ (congrArg (fun s : Shape => s.k) (actionShapeFor_eq_fixtureShape b.actions.length))).property

def deployed (b : Input) : Parameters where
  circuit := actionCircuit.shape
  numPointSets := (shape b).numPointSets
  urs := ursOfAugmentedBasis (shape b).k (basis b)
  domain := rfl
  vk := adaptiveActionStatementVk (params b) (basis b)
  description := Fixture.capturedPinnedKeyDescription
  commit := adaptiveActionStatementCommitColumn (params b) (basis b)

/-- Key identity is structural, not an inference from the key digest or
from a single fixture accepting. The count is not part of the circuit key. -/
theorem key (b : Input) : deployed b = { postNu63 with commit := (deployed b).commit } := by
  refine Parameters.eq_of_fields actionCircuitShape_eq_fixtureCircuitShape rfl (basis_eq b) ?_ rfl rfl
  change (actionCircuitShape_eq_fixtureCircuitShape ▸ actionCircuit.toVerifierKey
    (ursOfAugmentedBasis (shape b).k (basis b))) = Fixture.vk
  rw [basis_eq, vk_eq_toVerifierKey]

theorem commit (b : Input) (xs : List Fp) (length : xs.length ≤ 10) :
    postNu63.commit xs = (deployed b).commit xs := by
  change Fixture.commitLagrange xs = (actionCircuit.instanceCommitmentKey
    (ursOfAugmentedBasis (shape b).k (basis b))).commitInstance xs 1
  rw [basis_eq]
  exact commitLagrange_eq_commitInstance ((actionCircuit.toVerifierKey_omega Fixture.capturedURS).trans
    actionCircuit_omega_captured) _ xs (length.trans lagrangePrefix)

def statements {b : Input} (h : Supported b) (p : Fin b.actions.length) :=
  statement (b.actions.get p) (h.domain _ (List.get_mem b.actions p))

theorem row (i : PublicInputs) (d : i.CircuitDomain .postNu63) :
    actionCircuit.publicInputRows (statement i d) ⟨0⟩ = i.instanceValues.map toField := by
  rw [actionCircuit_publicInputRows_zero]
  cases i with
  | mk anchor cv nf rk cmx spends outputs disable =>
    cases disable with
    | none => contradiction
    | some bit => rfl

private theorem singleton {n : Nat} (h : n = 1) (f : Nat → List Fp) :
    List.ofFn (fun j : Fin n => f j.val) = [f 0] := by
  subst n
  simp [List.ofFn_succ]

theorem columns {b : Input} (h : Supported b) :
    adaptiveActionStatementRawInstances (params b) (statements h) = b.columns (deployed b) := by
  funext p
  exact (singleton (adaptiveActionStatement_numInstanceColumns (params b))
    (fun j => actionCircuit.publicInputRows (statements h p) ⟨j⟩)).trans
    (congrArg (fun xs => [xs]) (row (b.actions.get p) _))

abbrev Family (b : Input) := ComputedAdaptiveActionStatementFSFamily (params b)

/-- Match an algebraic producer at the concrete Halo2 coins. Neither its
existence nor representations for a Rust producer follow from parsing bytes.
This record contains no statement about a private Action witness. -/
structure Matches {b : Input} (h : Supported b) (f : Family b) : Prop where
  digest : f.vkTranscriptRepr (basis b) = keyDigest Fixture.capturedPinnedKeyDescription
  inputs : (f.runOutput (basis b) f.halo2Coins).inputs = statements h
  proof : (readProof? (shape b)).run b.proof.data.toList =
    some ((f.runOutput (basis b) f.halo2Coins).toAlgebraicWfProof.proof.1, [])

variable {b : Input} {h : Supported b} {f : Family b}

theorem Matches.bytes (linked : Matches h f) (ok : b.Accepted postNu63) :
    f.acceptsBytes (basis b) Fixture.capturedPinnedKeyDescription b.proof.data.toList := by
  have actual := ok.changeCommit h (deployed b).commit (commit b)
  rw [← key] at actual
  refine ⟨?_, linked.proof⟩
  rw [linked.inputs, columns h]
  exact actual

theorem Matches.accepts (linked : Matches h f) (ok : b.Accepted postNu63) :
    f.accepts (basis b) f.halo2Coins :=
  f.accepts_of_acceptsBytes _ _ _ linked.digest (linked.bytes ok)

end Zcash.Primitives.Ironwood.Deployment
