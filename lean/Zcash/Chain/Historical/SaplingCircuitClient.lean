module

public import Zcash.Chain.Historical.SaplingCircuitLifecycle

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open Zcash.Encoding.Fields (Span)
open SaplingAuthorization SaplingCircuit

/-- Adapt only the Output proof check to the existing creator interface. The
full selected key is used by `verifies`; the historical ID is not a VK. -/
def circuitOutputCheck {system : ProofSystem} (s : Selection system)
    (id : String) (inputs : List BaseField) (proof : ByteArray) : Prop :=
  id = outputKey ∧ system.verifies (s.key .output) (inputs.map Jubjub.toField) proof

/-- A proof-only client on an actual V5/V6 commitment insertion. Unlike
spender balance, it does not require interpreting or extracting a binding
signature. The leaf is read back from the semantic Output commitment. -/
theorem ConcreteOutputAt.circuitOpening {sha hash blocks before raw time result ordinal index tx transaction cmu
    source receipt plan inputs proof system} {s : Selection system}
    (selected : ConcreteOutputAt sha hash blocks before raw time result ordinal index tx transaction cmu
      source receipt plan inputs proof)
    (c : Correspondence s.artifact) (setup : s.Setup) {returns : Transcript → Option Assignments}
    (extraction : ProofExtraction s returns (transcript source receipt plan) plan source.circuitProofBytes)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a x, returns (transcript source receipt plan) = some a ∧ SatisfiedRows s.artifact plan a ∧
      a.outputs[index]? = some x ∧ SatisfiesInput (s.artifact .output) inputs x ∧
      SaplingOutputOpening (circuitOutputCheck s) raw index inputs.cmu inputs proof
        (c.project a).outputs (c.outputWitness x.get) ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit (c.outputWitness x.get).noteRandomness
        (c.outputWitness x.get).diversifiedBase.representation (c.outputWitness x.get).transmissionKey
        (c.outputWitness x.get).value).u) := by
  let use := selected.accounting.use
  obtain ⟨a, returned, sat, _⟩ := use.circuitOrdered c setup extraction checked
  obtain ⟨_, physical, x, _, related, atProof, _, valid, atX, sx, _, atWitness, meaning⟩ :=
    use.inputs.circuitOutputAt use.original c checked sat selected.indexed
  have same := Option.some.inj (atProof.symm.trans selected.proofAt)
  exact ⟨a, x, returned, sat, atX, sx,
    ⟨rfl, ⟨related.cv.external, related.ephemeral.external⟩, ⟨rfl, same ▸ valid⟩, atWitness, meaning⟩,
    selected.commitment.trans (congrArg some meaning.2.2.noteCommitment)⟩

/-- The same client for a physical V4 Output. The readback uses the V4
commitment row and proof, without inventing a shared component. -/
theorem ConcreteV4OutputAt.circuitOpening {sha hash before raw time result ordinal index tx view cmu
    source receipt plan inputs row system} {s : Selection system}
    (selected : ConcreteV4OutputAt sha hash before raw time result ordinal index tx view cmu source receipt plan inputs row)
    (c : Correspondence s.artifact) (setup : s.Setup) {returns : SaplingV4.Transcript → Option Assignments}
    (extraction : ProofExtraction s returns ⟨source, receipt, plan⟩ plan source.circuitProofBytes)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a x, returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows s.artifact plan a ∧
      a.outputs[index]? = some x ∧ SatisfiesInput (s.artifact .output) inputs x ∧
      SaplingOutputOpening (circuitOutputCheck s) raw index inputs.cmu inputs row.proofSpan
        (c.project a).outputs (c.outputWitness x.get) ∧
      decodeBase cmu = some ((Concrete.primitives.noteCommit (c.outputWitness x.get).noteRandomness
        (c.outputWitness x.get).diversifiedBase.representation (c.outputWitness x.get).transmissionKey
        (c.outputWitness x.get).value).u) := by
  obtain ⟨a, returned, sat, _⟩ := selected.use.circuitOrdered c setup extraction checked
  obtain ⟨physical, x, atRow, related, _, valid, atX, sx, _, atWitness, meaning⟩ :=
    selected.use.circuitOutputAt c checked sat selected.indexed
  cases Option.some.inj (atRow.symm.trans selected.atRow)
  exact ⟨a, x, returned, sat, atX, sx,
    ⟨rfl, ⟨related.cv.external, related.ephemeral.external⟩, ⟨rfl, valid⟩, atWitness, meaning⟩,
    selected.commitment.trans (congrArg some meaning.2.2.noteCommitment)⟩

end Zcash.Validation.Historical.UtxoProvenance
