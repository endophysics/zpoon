module

public import Zcash.Validation.Historical.SaplingEquationCircuit
public import Zcash.Chain.Historical.SaplingCircuitClient

@[expose] public section

namespace Zcash.Validation.Historical.SaplingEquationCircuit

open Zcash.Pools.Sapling Zcash.Primitives
open SaplingCircuit

/-- V4 has physical proof spans in each effect row and no shared Spend
anchor. Reuse the local check and exhaustive row traversal, not the V5/V6
receipt gate or its signature grammar. -/
structure V4Computed (keys : SaplingGroth16.Keys) (source : SaplingV4.Occurrence)
    (plan : SaplingAuthorization.Plan) : Prop where
  spends : SaplingGroth16.ProofRows keys.Computed source.transaction.bytes .spend plan.spends
    (source.transaction.spends.map (·.proofSpan))
  outputs : SaplingGroth16.ProofRows keys.Computed source.transaction.bytes .output plan.outputs
    (source.transaction.saplingOutputs.map (·.proofSpan))

/-- Check only V4 proof rows. The caller supplies the source plan; the
accepted-use theorems below fix it to the historical site's actual plan.
This does not replace V4 receipt validation or its signature policy. -/
@[no_expose]
def checkV4 (keys : SaplingGroth16.Keys) (source : SaplingV4.Occurrence) (plan : SaplingAuthorization.Plan) :
    Except (SaplingGroth16.InventoryError Groth16.CheckError) (PLift (V4Computed keys source plan)) := do
  let spends ← SaplingGroth16.checkRows keys.verify source.transaction.bytes .spend 0 plan.spends
    (source.transaction.spends.map (·.proofSpan))
  let outputs ← SaplingGroth16.checkRows keys.verify source.transaction.bytes .output 0 plan.outputs
    (source.transaction.saplingOutputs.map (·.proofSpan))
  return ⟨⟨spends.down, outputs.down⟩⟩

theorem V4Computed.circuitRows {keys source plan} (run : V4Computed keys source plan)
    {associated : SetupAssociation} {artifact} :
    CheckedRows (selection associated keys artifact) plan source.circuitProofBytes := by
  constructor
  · intro index i found
    obtain ⟨span, atSpan, ok⟩ := run.spends.atLeft found
    exact ⟨span.extract source.transaction.bytes,
      by simpa [SaplingV4.Occurrence.circuitProofBytes, List.getElem?_map, Option.map_map, Function.comp_def]
        using congrArg (Option.map (·.extract source.transaction.bytes)) atSpan,
      checked_iff_local_success.mpr ok⟩
  · intro index i found
    obtain ⟨span, atSpan, ok⟩ := run.outputs.atLeft found
    exact ⟨span.extract source.transaction.bytes,
      by simpa [SaplingV4.Occurrence.circuitProofBytes, List.getElem?_map, Option.map_map, Function.comp_def]
        using congrArg (Option.map (·.extract source.transaction.bytes)) atSpan,
      checked_iff_local_success.mpr ok⟩

end Zcash.Validation.Historical.SaplingEquationCircuit

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit Zcash.Primitives
open SaplingAuthorization SaplingCircuit SaplingEquationCircuit

/-- A local V4 proof check is interpreted with the accepted occurrence's
original per-Spend anchors and ordered indices, not a modernized plan. -/
theorem AcceptedV4SaplingUse.equationCircuitOrdered {sha hash before raw time result ordinal tx view source receipt plan keys}
    (site : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (run : V4Computed keys source plan) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : SaplingV4.Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns ⟨source, receipt, plan⟩
      plan source.circuitProofBytes) :
    ∃ a, returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) :=
  site.circuitOrdered c setup extract run.circuitRows

/-- Apply the Output lifecycle consumer to the actual retained V5/V6
commitment, with the local equation checks of the accepted finish. -/
theorem ConcreteOutputAt.equationCircuitOpening {sha blocks before raw time result ordinal index tx transaction cmu
    source receipt plan inputs proof scope keys}
    (site : ConcreteOutputAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a x, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      a.outputs[index]? = some x ∧ SatisfiesInput (artifact .output) inputs x ∧
      SaplingOutputOpening (circuitOutputCheck (selection associated keys artifact)) raw index inputs.cmu inputs proof
        (c.project a).outputs (c.outputWitness x.get) ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit (c.outputWitness x.get).noteRandomness
        (c.outputWitness x.get).diversifiedBase.representation (c.outputWitness x.get).transmissionKey
        (c.outputWitness x.get).value).u) :=
  site.circuitOpening c setup extract (site.accounting.use.equationCircuitRows done)

/-- Apply the same semantic Output consumer to a physically selected V4
commitment. Its proof was checked locally; V4 signatures are not reinterpreted. -/
theorem ConcreteV4OutputAt.equationCircuitOpening {sha hash before raw time result ordinal index tx view cmu
    source receipt plan inputs row keys}
    (site : ConcreteV4OutputAt sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row)
    (run : V4Computed keys source plan) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : SaplingV4.Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns ⟨source, receipt, plan⟩
      plan source.circuitProofBytes) :
    ∃ a x, returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows artifact plan a ∧
      a.outputs[index]? = some x ∧ SatisfiesInput (artifact .output) inputs x ∧
      SaplingOutputOpening (circuitOutputCheck (selection associated keys artifact)) raw index inputs.cmu inputs row.proofSpan
        (c.project a).outputs (c.outputWitness x.get) ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit (c.outputWitness x.get).noteRandomness
        (c.outputWitness x.get).diversifiedBase.representation (c.outputWitness x.get).transmissionKey
        (c.outputWitness x.get).value).u) :=
  site.circuitOpening c setup extract run.circuitRows

/-- A retained V5/V6 Spend's original nullifier is derived by the very
witness selected from the ordered return, even in the value-zero case.
This proof-only result does not replace binding-opening extraction. -/
theorem ConcreteSpendAt.equationCircuitOpening {sha blocks before raw time result ordinal index tx transaction spend
    source receipt plan inputs proof signature scope keys}
    (site : ConcreteSpendAt sha Blake2b256.hash blocks before raw time result ordinal index tx transaction spend
      source receipt plan inputs proof signature)
    (done : SaplingGroth16.Finished keys scope result) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns (transcript source receipt plan)
      plan source.circuitProofBytes) :
    ∃ a x, returns (transcript source receipt plan) = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) ∧
      a.spends[index]? = some x ∧ SatisfiesInput (artifact .spend) inputs x ∧
      Groth16.SaplingProofEquation (keys.get .spend) inputs (proof.extract raw) ∧
      (c.project a).spends[index]? = some (c.spendWitness x.get) ∧
      SpendMeaning Coordinates.group Concrete.primitives inputs (c.spendWitness x.get) ∧
      spend.nullifier = (Concrete.derive (c.spendWitness x.get)).nullifier := by
  let use := site.accounting.use
  have checked := use.equationCircuitRows (associated := associated) (artifact := artifact) done
  obtain ⟨a, returned, sat, ordered⟩ := use.circuitOrdered c setup extract checked
  obtain ⟨_, physical, _, x, _, _, atProof, _, _, valid, atX, sx, _, atWitness, meaning⟩ :=
    use.inputs.circuitSpendAt use.original c checked sat site.indexed
  have same := Option.some.inj (atProof.symm.trans site.proofAt)
  exact ⟨a, x, returned, sat, ordered, atX, sx, same ▸ checked_iff_equation.mp valid, atWitness, meaning,
    site.nullifier.symm.trans (Concrete.spendEquations meaning).nullifier⟩

/-- A V4 Spend's witness uses its own original anchor and the exact local
proof check at the same ordinal. No V5/V6 shared-anchor link is used. -/
theorem AcceptedV4SaplingUse.equationCircuitSpendAt {sha hash before raw time result ordinal tx view source receipt plan keys}
    (site : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (run : V4Computed keys source plan) {associated : SetupAssociation} {artifact}
    (c : Correspondence artifact) (setup : (selection associated keys artifact).Setup)
    {returns : SaplingV4.Transcript → Option Assignments}
    (extract : ProofExtraction (selection associated keys artifact) returns ⟨source, receipt, plan⟩
      plan source.circuitProofBytes) {index : Nat} {inputs : SpendInputs}
    (found : plan.spends[index]? = some inputs) :
    ∃ row a x, source.transaction.spends[index]? = some row ∧ SaplingV4.SpendSource Coordinates.group row inputs ∧
      returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) ∧
      a.spends[index]? = some x ∧ SatisfiesInput (artifact .spend) inputs x ∧
      Groth16.SaplingProofEquation (keys.get .spend) inputs (row.proofSpan.extract raw) ∧
      (c.project a).spends[index]? = some (c.spendWitness x.get) ∧
      SpendMeaning Coordinates.group Concrete.primitives inputs (c.spendWitness x.get) ∧
      row.nullifier = (Concrete.derive (c.spendWitness x.get)).nullifier := by
  have checked := run.circuitRows (associated := associated) (artifact := artifact)
  obtain ⟨a, returned, sat, ordered⟩ := site.circuitOrdered c setup extract checked
  obtain ⟨row, atRow, related⟩ := site.inputs.spends.atIndex found
  obtain ⟨bytes, exactProof, valid⟩ := checked.spend index inputs found
  have originalBytes : bytes = row.proofSpan.extract raw := by
    symm
    simpa [SaplingV4.Occurrence.circuitProofBytes, atRow, site.original.bytes] using exactProof
  obtain ⟨x, atX, sx⟩ := sat.spends.atLeft found
  have meaning := c.spend inputs x ⟨related.cv.valid, related.rk.valid⟩ sx
  refine ⟨row, a, x, atRow, related, returned, sat, ordered, atX, sx, originalBytes ▸ checked_iff_equation.mp valid,
    ?_, meaning, related.nullifier.symm.trans (Concrete.spendEquations meaning).nullifier⟩
  simp [Correspondence.project, List.getElem?_map, atX]

end Zcash.Validation.Historical.UtxoProvenance
