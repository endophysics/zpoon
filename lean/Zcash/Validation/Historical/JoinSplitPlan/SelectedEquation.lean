module

public import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
public import Zcash.Pools.Sprout.Circuit.Packing

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Groth16 Zcash.Pools.Sprout.Circuit

/-- Logical public input bytes and multipacking are properties of the
original plan, not fields which a detached verifier result can choose. -/
theorem plannedPacking {sha blake prepared projection inventory tx row}
    (planned : plan sha blake prepared projection = .ok inventory) (selected : tx ∈ inventory)
    (inTx : row ∈ tx.proofs) :
    row.publicBytes = row.input.inputs.packingBytes ∧
      row.input.packed = pack row.input.revision row.publicBytes := by
  obtain ⟨_, _, _, _, _, proofs⟩ := transaction_source planned selected
  rw [proofs] at inTx
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp inTx
  simp only [makeProof, and_self]

/-- Only one leading constant, ahead of the same nine unreduced integers
on which the local equation was checked. -/
theorem ProofCall.OriginalGroth16.ports {row : ProofCall} {auth raw}
    (source : row.OriginalGroth16 auth raw) :
    primary row.input.inputs = 1 :: groth16Scalars row.input.packed := by
  obtain ⟨_, _, wire, bytes⟩ := source.wire
  have packing := packingBytes_original wire row.hSig
  rw [bytes, ← source.statement] at packing
  change 1 :: groth16Scalars (pack .groth16 row.input.inputs.packingBytes) = _
  rw [source.packed, packing, source.packingOriginal]

/-- An original proof accepted with any prepared cache uses literally this
selected key, not another key with the same IC count or label. -/
theorem ProofCall.OriginalGroth16.selectedEquation {row : ProofCall} {auth raw}
    (source : row.OriginalGroth16 auth raw) (key : SelectedSproutKey) :
    SproutProofEquation key (primary row.input.inputs).tail (row.proofSpan.extract raw) := by
  rw [source.ports, List.tail_cons, ← source.proofBytes]
  obtain ⟨actual, eq⟩ := source.localChecked.equation
  rwa [actual.unique key] at eq

end Zcash.Validation.Historical.JoinSplitPlan
