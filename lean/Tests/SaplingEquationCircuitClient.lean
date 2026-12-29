import Zcash.Chain.Historical.SaplingEquationCircuit

open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit Zcash.Primitives
open Zcash.Validation.Historical
open SaplingAuthorization SaplingCircuit SaplingEquationCircuit UtxoProvenance

-- Consume an actual retained V5/V6 Output: the witness which opens its
-- inserted commitment is in the projection of this run's returned assignment.
example {sha blocks before raw time result ordinal index tx transaction cmu source receipt plan inputs proof scope keys}
    (site : ConcreteOutputAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a w, returns (transcript source receipt plan) = some a ∧
      Groth16.SaplingProofEquation (keys.get .output) inputs (proof.extract raw) ∧
      (c.project a).outputs[index]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit w.noteRandomness w.diversifiedBase.representation
        w.transmissionKey w.value).u) := by
  obtain ⟨a, x, returned, _, _, _, opening, leaf⟩ := site.equationCircuitOpening done c setup extract
  exact ⟨a, c.outputWitness x.get, returned, checked_iff_equation.mp opening.verifiedProof.2,
    opening.atWitness, opening.meaning, leaf⟩

-- Consume a V4 Spend's own physical row and anchor through the same circuit
-- semantics; no V5/V6 transaction reconstruction is needed.
example {sha hash before raw time result ordinal tx view source receipt plan keys}
    (site : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (run : V4Computed keys source plan) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : SaplingV4.Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns ⟨source, receipt, plan⟩
      plan source.circuitProofBytes) {index : Nat} {inputs : SpendInputs}
    (found : plan.spends[index]? = some inputs) :
    ∃ row a w, source.transaction.spends[index]? = some row ∧ decodeBase row.anchor = some inputs.anchor ∧
      returns ⟨source, receipt, plan⟩ = some a ∧
      Groth16.SaplingProofEquation (keys.get .spend) inputs (row.proofSpan.extract raw) ∧
      (c.project a).spends[index]? = some w ∧ row.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨row, a, x, physical, related, returned, _, _, _, _, equation, indexed, _, nullifier⟩ :=
    site.equationCircuitSpendAt run c setup extract found
  exact ⟨row, a, c.spendWitness x.get, physical, related.anchor, returned, equation, indexed, nullifier⟩
