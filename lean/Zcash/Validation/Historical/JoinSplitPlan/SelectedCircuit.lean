module

public import Zcash.Pools.Sprout.Circuit.WitnessConstruction
public import Zcash.Pools.Sprout.Circuit.HistoricalSetupCertificate
public import Zcash.Validation.Historical.JoinSplitMeaning
public import Zcash.Validation.Historical.JoinSplitPlan.SelectedEquation

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Pools.Sprout.Circuit Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Primitives.Groth16

/-- Neither `Holds`, an oracle witness nor knowledge of setup scalars is part
of satisfaction. The natural primary queue cannot use a noncanonical lift. -/
def selectedCircuit (artifact : Artifact.Validated) : CircuitModel where
  Assignment := Assignment
  satisfies revision identity packed a :=
    revision = .groth16 ∧ identity = keySha256 .groth16 ∧
    (groth16Scalars packed).map ZMod.val = packed ∧
    a.publicInputs = 1 :: groth16Scalars packed ∧ Satisfied artifact.system a
  witness a := some (JoinSplit.project a)

/-- The security assumption is restricted to this statement, key, proof
and artifact. It is not a claim that evaluating the verifier produces a
witness. Nothing here assumes the independent statement or its projection. -/
def ProofCall.Knowledge (call : ProofCall) (key : SelectedSproutKey)
    (artifact : Artifact.Validated) : Prop :=
  HistoricalSetup.Association key artifact →
  SproutProofEquation key (groth16Scalars call.input.packed) call.input.proof →
  ∃ a : Assignment, a.publicInputs = 1 :: groth16Scalars call.input.packed ∧
    Satisfied artifact.system a

/-- The two checker results have to concern the very same ordered artifact.
The offline certificate is reusable; no transaction reads the parameter file. -/
structure CertifiedCircuit extends HistoricalSetup.FileCertificate where
  recognized : JoinSplit.check artifact = true

variable {call : ProofCall}

/-- Correspondence uses only the captured structure and the exact logical
port mapping. It does not depend on the setup or on a proof's acceptance. -/
theorem ProofCall.selectedCorrespondence {artifact : Artifact.Validated}
    (checked : JoinSplit.check artifact = true)
    (packed : call.input.packed = pack call.input.revision call.input.inputs.packingBytes) :
    call.CircuitCorrespondence (selectedCircuit artifact) := by
  rintro a ⟨revision, _, _, ports, sat⟩
  rw [revision] at packed
  refine ⟨JoinSplit.project a, rfl, JoinSplit.sound checked sat ?_⟩
  rw [packed] at ports
  exact ports

/-- The scalar vector of the original equation and the association produced
by certification are the two distinct inputs to knowledge extraction. -/
theorem CertifiedCircuit.extract (c : CertifiedCircuit)
    (packed : call.input.packed = pack call.input.revision call.input.inputs.packingBytes)
    (knowledge : call.Knowledge c.key c.artifact) :
    call.LocalExtracts (selectedCircuit c.artifact) := by
  intro accepted
  obtain ⟨actual, eq⟩ := accepted.equation
  rw [actual.unique c.key] at eq
  obtain ⟨a, ports, sat⟩ := knowledge c.toFileCertificate.association eq
  refine ⟨a, accepted.revision, accepted.keyIdentity, ?_, ports, sat⟩
  rw [packed, accepted.revision, groth16Scalars_val]

end Zcash.Validation.Historical.JoinSplitPlan
