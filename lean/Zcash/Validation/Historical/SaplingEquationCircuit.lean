module

public import Zcash.Validation.Historical.SaplingCircuitProofs
public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertified
public import Zcash.Validation.Historical.SaplingGroth16.Composition

@[expose] public section

namespace Zcash.Validation.Historical.SaplingEquationCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Primitives
open SaplingCircuit

/-- Exact byte admission and the deterministic independent equation. The
    executable verifier does not consult the separately fixed setup relation. -/
def proofSystem : ProofSystem where
  Key := Groth16.SelectedKey
  keyId := fun {k} _ => historicalKeyId k
  verifies := fun key inputs bytes =>
    ∃ proof : Groth16.Proof, proof.Valid ∧ proof.encode = bytes ∧ Groth16.Groth16Equation key.key inputs proof
  setupFor := HistoricalSetup.Association

/-- Production consumers share one relation. Supplying an artifact does not
    discharge its precise historical association. -/
abbrev selection (keys : SaplingGroth16.Keys)
    (artifact : (k : SaplingCircuitKind) → Artifact.Validated k) : Selection proofSystem where
  artifact := artifact
  key := keys.get
  matchesHistoricalKey := fun _ => rfl

theorem selection_setup_iff {keys artifact} :
    (selection keys artifact).Setup ↔ ∀ k, HistoricalSetup.Association (keys.get k) (artifact k) :=
  Iff.rfl

/-- Each role retains the original parameter-file bytes of its own offline check. -/
abbrev Certificates (keys : SaplingGroth16.Keys)
    (artifact : (k : SaplingCircuitKind) → Artifact.Validated k)
    (raw : SaplingCircuitKind → ByteArray) : Prop :=
  ∀ k, HistoricalSetup.Certified (keys.get k) (artifact k) (raw k)

theorem certifiedSetup {keys artifact raw} (certs : Certificates keys artifact raw) :
    (selection keys artifact).Setup :=
  selection_setup_iff.mpr fun k => (certs k).association

theorem checked_iff_equation {keys artifact}
    {k : SaplingCircuitKind} {i : k.Inputs} {proof : ByteArray} :
    (selection keys artifact).Checked k i proof ↔ Groth16.SaplingProofEquation (keys.get k) i proof :=
  Iff.rfl

theorem checked_iff_local_success {keys artifact}
    {k : SaplingCircuitKind} {i : k.Inputs} {proof : ByteArray} :
    (selection keys artifact).Checked k i proof ↔ Groth16.checkSaplingProof (keys.get k) i proof = .ok () :=
  checked_iff_equation.trans Groth16.checkSaplingProof_iff.symm

end Zcash.Validation.Historical.SaplingEquationCircuit

namespace Zcash.Validation.Historical.SaplingGroth16

open SaplingAuthorization SaplingCircuit SaplingEquationCircuit
open Zcash.Pools.Sapling.Statement
open Zcash.Primitives

/-- The checked inventory already runs over the original V5/V6 spans. This
forgets only the route-specific proof representation, not the ordinal. -/
theorem Use.equationCircuitRows {result raw source receipt keys} {checked : Checked keys source}
    (use : Use result raw source receipt checked) {artifact} :
    CheckedRows (selection keys artifact) checked.signatures.plan source.circuitProofBytes := by
  constructor
  · intro index i found
    obtain ⟨proof, atProof, equation⟩ := use.spendProof found
    exact ⟨proof.extract raw,
      by simp [Occurrence.circuitProofBytes, atProof, use.signatureUse.original.bytes],
      checked_iff_equation.mpr equation⟩
  · intro index i found
    obtain ⟨proof, atProof, equation⟩ := use.outputProof found
    exact ⟨proof.extract raw,
      by simp [Occurrence.circuitProofBytes, atProof, use.signatureUse.original.bytes],
      checked_iff_equation.mpr equation⟩

/-- Match the checked inventory to the plan already held by the retained
accounting or lifecycle site. Both plans deterministically reconstruct from
the same associated receipt, including the complete signing context. -/
theorem Finished.matchCircuitUse {keys scope result raw source receipt plan}
    (done : Finished keys scope result) (site : AcceptedUse Blake2b256.hash result raw source receipt plan) :
    ∃ checked : Checked keys source, Use result raw source receipt checked ∧ checked.signatures.plan = plan := by
  obtain ⟨checked, use⟩ := done.useAt site.original site.paired site.shape
  have batch := Option.some.inj (use.signatureUse.native.symm.trans site.observed)
  have built := use.signatureUse.accepted.constructed
  rw [batch] at built
  exact ⟨checked, use, Except.ok.inj (built.symm.trans site.constructed)⟩

end Zcash.Validation.Historical.SaplingGroth16

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Primitives Zcash.Pools.Sapling.Statement
open SaplingCircuit SaplingEquationCircuit

/-- The retained V5/V6 site obtains its row checks from the actual checked
finish. No native successful operation is interpreted as a proof verdict. -/
theorem AcceptedUse.equationCircuitRows {scope result raw source receipt plan keys}
    (site : AcceptedUse Blake2b256.hash result raw source receipt plan)
    (done : SaplingGroth16.Finished keys scope result) {artifact} :
    CheckedRows (selection keys artifact) plan source.circuitProofBytes := by
  obtain ⟨_, use, same⟩ := done.matchCircuitUse site
  exact same ▸ use.equationCircuitRows

/-- Proof-system extraction supplies one ordered assignment inventory for
this run. Circuit correspondence, applied to those same numbered wires,
then yields its semantic projection, not an independently chosen witness. -/
theorem AcceptedUse.equationCircuitOrdered {scope result raw source receipt plan keys}
    (site : AcceptedUse Blake2b256.hash result raw source receipt plan)
    (done : SaplingGroth16.Finished keys scope result) {artifact}
    (c : Correspondence artifact) (setup : (selection keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) :=
  site.circuitOrdered c setup extract (site.equationCircuitRows done)

end Zcash.Validation.Historical.SaplingAuthorization
