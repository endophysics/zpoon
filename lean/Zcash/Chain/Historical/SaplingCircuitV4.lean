module

public import Zcash.Validation.Historical.SaplingCircuitProofs
public import Zcash.Chain.Historical.SaplingLifecycle.V4Creator

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling SaplingCircuit

/-- Read the V4 proof span from its own physical row. In particular there
is no V5-shaped component with a shared anchor. -/
def Occurrence.circuitProofBytes (source : Occurrence) : ProofBytes :=
  ⟨fun n => (source.transaction.spends[n]?).map (fun row => row.proofSpan.extract source.transaction.bytes),
   fun n => (source.transaction.saplingOutputs[n]?).map (fun row => row.proofSpan.extract source.transaction.bytes)⟩

end Zcash.Validation.Historical.SaplingV4

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open SaplingAuthorization (Ordered Rows)
open SaplingCircuit

variable {sha hash before raw time result ordinal tx view source receipt plan system} {s : Selection system}

theorem AcceptedV4SaplingUse.checkedCircuitProofs {native alg}
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (adapter : SaplingV4.AdapterMeaning native source receipt)
    (sound : SaplingV4.BatchSound native alg source.job (SaplingV4.batch plan source))
    (bridge : NativeProofBridge alg s) : CheckedRows s plan source.circuitProofBytes := by
  have verified := use.verifiedProofs adapter sound
  constructor
  · intro index i found
    obtain ⟨row, atRow, _, consumed⟩ := use.inputs.spendAt found
    obtain ⟨call, atCall, _, valid⟩ := verified.spend index i found
    cases Option.some.inj (atCall.symm.trans consumed)
    exact ⟨row.proofSpan.extract source.transaction.bytes,
      by simp [SaplingV4.Occurrence.circuitProofBytes, atRow], bridge.spend i _ valid⟩
  · intro index i found
    obtain ⟨row, atRow, _, consumed⟩ := use.inputs.outputAt found
    obtain ⟨call, atCall, _, valid⟩ := verified.output index i found
    cases Option.some.inj (atCall.symm.trans consumed)
    exact ⟨row.proofSpan.extract source.transaction.bytes,
      by simp [SaplingV4.Occurrence.circuitProofBytes, atRow], bridge.output i _ valid⟩

theorem AcceptedV4SaplingUse.circuitOrdered
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (c : Correspondence s.artifact) (setup : s.Setup) {returns : SaplingV4.Transcript → Option Assignments}
    (extraction : ProofExtraction s returns ⟨source, receipt, plan⟩ plan source.circuitProofBytes)
    (checked : CheckedRows s plan source.circuitProofBytes) :
    ∃ a, returns ⟨source, receipt, plan⟩ = some a ∧ SatisfiedRows s.artifact plan a ∧
      Ordered Coordinates.group Concrete.primitives plan (c.project a) := by
  obtain ⟨a, returned, sat⟩ := extraction setup checked
  refine ⟨a, returned, sat, sat.ordered c ?_ ?_⟩
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, related, _⟩ := use.inputs.spendAt found
    exact ⟨related.cv.valid, related.rk.valid⟩
  · intro i mem
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    obtain ⟨_, _, related, _⟩ := use.inputs.outputAt found
    exact ⟨related.cv.valid, related.ephemeral.valid⟩

/-- V4 retains the original row's decoded anchor, proof and signature span.
There is no assertion about signature validity in the proof circuit. -/
theorem AcceptedV4SaplingUse.circuitSpendAt
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (c : Correspondence s.artifact) (checked : CheckedRows s plan source.circuitProofBytes)
    {a} (sat : SatisfiedRows s.artifact plan a) {index : Nat} {i : SpendInputs}
    (found : plan.spends[index]? = some i) :
    ∃ (row : WireV4.Spend.View) (x : R1CS.Assignment),
      source.transaction.spends[index]? = some row ∧ SaplingV4.SpendSource Coordinates.group row i ∧
      (SaplingV4.batch plan source).spends[index]? = some (SaplingV4.spendCall raw i row) ∧
      s.Checked .spend i (row.proofSpan.extract raw) ∧ a.spends[index]? = some x ∧
      SatisfiesInput (s.artifact .spend) i x ∧
      (x.publicInputs.map Jubjub.ofField).map Fin.val = 1 :: (SaplingV4.spendCall raw i row).inputs ∧
      (c.project a).spends[index]? = some (c.spendWitness x.get) ∧
      SpendMeaning Coordinates.group Concrete.primitives i (c.spendWitness x.get) := by
  obtain ⟨row, physical, related, consumed⟩ := use.inputs.spendAt found
  rw [use.original.bytes] at consumed
  obtain ⟨bytes, exactProof, valid⟩ := checked.spend index i found
  have eq : bytes = row.proofSpan.extract raw := by
    symm
    simpa [SaplingV4.Occurrence.circuitProofBytes, physical, use.original.bytes] using exactProof
  obtain ⟨x, atX, sx⟩ := sat.spends.atLeft found
  refine ⟨row, x, physical, related, consumed, eq ▸ valid, atX, sx, sx.2.symm ▸ primary_words .spend i,
    ?_, c.spend i x ⟨related.cv.valid, related.rk.valid⟩ sx⟩
  simp [Correspondence.project, List.getElem?_map, atX]

theorem AcceptedV4SaplingUse.circuitOutputAt
    (use : AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan)
    (c : Correspondence s.artifact) (checked : CheckedRows s plan source.circuitProofBytes)
    {a} (sat : SatisfiedRows s.artifact plan a) {index : Nat} {i : OutputInputs}
    (found : plan.outputs[index]? = some i) :
    ∃ (row : WireV4.Output.View) (x : R1CS.Assignment),
      source.transaction.saplingOutputs[index]? = some row ∧ SaplingV4.OutputSource Coordinates.group row i ∧
      (SaplingV4.batch plan source).outputs[index]? = some (SaplingV4.outputCall raw i row) ∧
      s.Checked .output i (row.proofSpan.extract raw) ∧ a.outputs[index]? = some x ∧
      SatisfiesInput (s.artifact .output) i x ∧
      (x.publicInputs.map Jubjub.ofField).map Fin.val = 1 :: (SaplingV4.outputCall raw i row).inputs ∧
      (c.project a).outputs[index]? = some (c.outputWitness x.get) ∧
      OutputMeaning Coordinates.group Concrete.primitives i (c.outputWitness x.get) := by
  obtain ⟨row, physical, related, consumed⟩ := use.inputs.outputAt found
  rw [use.original.bytes] at consumed
  obtain ⟨bytes, exactProof, valid⟩ := checked.output index i found
  have eq : bytes = row.proofSpan.extract raw := by
    symm
    simpa [SaplingV4.Occurrence.circuitProofBytes, physical, use.original.bytes] using exactProof
  obtain ⟨x, atX, sx⟩ := sat.outputs.atLeft found
  refine ⟨row, x, physical, related, consumed, eq ▸ valid, atX, sx, sx.2.symm ▸ primary_words .output i,
    ?_, c.output i x ⟨related.cv.valid, related.ephemeral.valid⟩ sx⟩
  simp [Correspondence.project, List.getElem?_map, atX]

end Zcash.Validation.Historical.UtxoProvenance
