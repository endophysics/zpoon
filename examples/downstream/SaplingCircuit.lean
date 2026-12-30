module

public import Zcash.Chain.Historical.SaplingSelectedCircuit

open Zcash.Pools.Sapling.Circuit Zcash.Pools.Sapling.Statement Zcash.Primitives
open Zcash.Validation.Historical
open SaplingAuthorization SaplingCircuit SaplingEquationCircuit UtxoProvenance

-- The exact proof span and nullifier come from the same original Spend as
-- the indexed opening returned by the transcript's extractor.
example {sha blocks before raw time result ordinal index tx transaction spend
    source receipt plan inputs proof signature scope keys}
    (site : ConcreteSpendAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (done : SaplingGroth16.Finished keys scope result) {artifact params}
    (matrices : checkSystems artifact = true) (certificates : Certificates keys artifact params)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a w, returns (transcript source receipt plan) = some a ∧
      Groth16.SaplingProofEquation (keys.get .spend) inputs (proof.extract raw) ∧
      (projectAssignment a).spends[index]? = some w ∧
      SpendMeaning Coordinates.group Concrete.primitives inputs w ∧
      spend.nullifier = (Concrete.derive w).nullifier := by
  obtain ⟨a, x, returned, _, _, _, _, equation, indexed, meaning, nullifier⟩ :=
    site.selectedCircuitOpening done matrices (certifiedSetup certificates) extract
  exact ⟨a, spendWitness x.get, returned, equation, indexed, meaning, nullifier⟩

-- Certificate admission gives a reduction for this exact matrix. The
-- historical group-element relation is a separate premise, not a digest.
example {k} {key : Groth16.SelectedKey k} {artifact raw}
    (cert : HistoricalSetup.PublicCertificate key artifact raw) (a : R1CS.Assignment)
    (sat : R1CS.Satisfied artifact.system a) :
    BellmanQAP.vanishing (BellmanQAP.stripDensity artifact.system) ∣
      BellmanQAP.residual (BellmanQAP.stripDensity artifact.system) a :=
  ((cert.satisfied_iff_dvd a).mp sat).2
