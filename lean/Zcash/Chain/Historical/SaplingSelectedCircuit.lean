module

public import Zcash.Chain.Historical.SaplingEquationCircuit
public import Zcash.Pools.Sapling.Circuit.Correspondence

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Pools.Sapling.Statement
open Zcash.Primitives SaplingCircuit SaplingEquationCircuit SaplingAuthorization

namespace SaplingCircuit

/-- The gate checks public matrices only. In particular it receives no
    authorization receipt, extraction return, assignment, or signing key. -/
def checkSystems (artifact : (k : SaplingCircuitKind) → Artifact.Validated k) : Bool :=
  checkOutput (artifact .output) && checkSpend (artifact .spend)

/-- Fix the projection functions before learning which assignment was
    returned. The matrix checks discharge both semantic obligations. -/
def selected {artifact} (matrices : checkSystems artifact = true) : Correspondence artifact where
  spendWitness := Circuit.spendWitness
  outputWitness := Circuit.outputWitness
  spend _ _ hi h := spend_of_checked (Bool.and_eq_true_iff.mp matrices).2 h.1 hi h.2
  output _ _ hi h := output_of_checked (Bool.and_eq_true_iff.mp matrices).1 h.1 hi h.2

/-- The same ordered opening, independent of how the two checks were proved. -/
def projectAssignment (a : Assignments) : Witnesses :=
  ⟨a.spends.map fun x => Circuit.spendWitness x.get,
   a.outputs.map fun x => Circuit.outputWitness x.get⟩

end SaplingCircuit

/-- V5/V6 original checked use. No circuit correspondence, native proof
    verdict or native batch soundness is an assumption of this implication. -/
theorem SaplingAuthorization.AcceptedUse.selectedCircuitOrdered {scope result raw source receipt plan keys}
    (site : AcceptedUse Blake2b256.hash result raw source receipt plan)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (matrices : checkSystems artifact = true) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (projectAssignment a) :=
  site.equationCircuitOrdered done (selected matrices) setup extract

namespace UtxoProvenance

/-- The same systems and concrete meanings for V4. Proof bytes and anchors
    come from the V4 occurrence; signature interpretation stays separate. -/
theorem AcceptedV4SaplingUse.selectedCircuitOrdered {sha hash before raw time result ordinal tx view source receipt plan keys}
    (site : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (run : V4Computed keys source plan) {associated : SetupAssociation} {artifact}
    (matrices : checkSystems artifact = true) (setup : (selection associated keys artifact).Setup)
    {returns : SaplingV4.Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns ⟨source, receipt, plan⟩
      plan source.circuitProofBytes) :
    ∃ a, returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (projectAssignment a) :=
  site.equationCircuitOrdered run (selected matrices) setup extract

/-- The original index and exact proof span identify the same witness in
    the joint opening and in the transaction's nullifier equation. -/
theorem ConcreteSpendAt.selectedCircuitOpening {sha blocks before raw time result ordinal index tx transaction spend
    source receipt plan inputs proof signature scope keys}
    (site : ConcreteSpendAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (matrices : checkSystems artifact = true) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a x, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (projectAssignment a) ∧
      a.spends[index]? = some x ∧ SatisfiesInput (artifact .spend) inputs x ∧
      Groth16.SaplingProofEquation (keys.get .spend) inputs (proof.extract raw) ∧
      (projectAssignment a).spends[index]? = some (spendWitness x.get) ∧
      SpendMeaning Coordinates.group Concrete.primitives inputs (spendWitness x.get) ∧
      spend.nullifier = (Concrete.derive (spendWitness x.get)).nullifier :=
  site.equationCircuitOpening done (selected matrices) setup extract

theorem ConcreteOutputAt.selectedCircuitOpening {sha blocks before raw time result ordinal index tx transaction cmu
    source receipt plan inputs proof scope keys}
    (site : ConcreteOutputAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (matrices : checkSystems artifact = true) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a x, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      a.outputs[index]? = some x ∧ SatisfiesInput (artifact .output) inputs x ∧
      SaplingOutputOpening (circuitOutputCheck (selection associated keys artifact)) raw index inputs.cmu inputs proof
        (projectAssignment a).outputs (outputWitness x.get) ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit (outputWitness x.get).noteRandomness
        (outputWitness x.get).diversifiedBase.representation (outputWitness x.get).transmissionKey
        (outputWitness x.get).value).u) :=
  site.equationCircuitOpening done (selected matrices) setup extract

end UtxoProvenance
end Zcash.Validation.Historical
