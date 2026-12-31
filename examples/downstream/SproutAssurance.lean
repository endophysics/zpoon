module

public import Zcash.Chain.Historical.SproutSelectedCircuit

@[expose] public section

namespace Downstream.SproutAssurance

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical JoinSplitPlan MixedBlockValidation
open Zcash.Primitives Zcash.Pools.Sprout.Circuit Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS

/-- Compose two actual admissions once. No substitute setup/circuit relation
or native proof job is supplied at the installed occurrence. -/
theorem installed {p script path i j native deployment}
    {key : Groth16.SelectedSproutKey} {artifact : Artifact.Validated} {raw radix radixOne}
    {checked : PLift (HistoricalSetup.Certified key artifact raw)}
    (_ok : HistoricalSetup.certify key artifact raw radix radixOne = .ok checked)
    (shape : JoinSplit.check artifact = true)
    (history : SproutHistory p script path) (call : SproutProofAt p.blake path i j)
    (verified : LocalSproutGroth16 p call.edge) (hash : p.blake = Blake2b256.hash)
    (revision : call.row.input.revision = .groth16)
    (signed : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (knowledge : call.row.Knowledge key artifact) :
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw ∧
    Groth16.SproutProofEquation key (primary call.row.input.inputs).tail
      (call.row.proofSpan.extract call.edge.source.raw) ∧
    ∃ selected : SproutAssignment native (selectedCircuit artifact) Ed25519.concreteSha512 p.blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era ∧
      let a : Assignment := selected.assignment
      Satisfied artifact.system a ∧ a.publicInputs = primary call.row.input.inputs ∧
      JoinSplit.project a = selected.witness ∧ selected.witness.hiddenDelta = publicDelta call.row.input.inputs ∧
      (∀ slot, (selected.witness.old slot).note.addressKey = prfAddr (selected.witness.old slot).secret 0) ∧
      (∀ slot, commitmentAt call.row.input.inputs slot = (selected.witness.new slot).commitment) := by
  let c : CertifiedCircuit := ⟨⟨key, artifact, raw, checked.down⟩, shape⟩
  obtain ⟨source, equation, entry, same, adapter⟩ := call.assignCertified (native := native)
    history c verified hash revision signed knowledge
  obtain ⟨sat, ports, projected, delta⟩ := entry.certifiedReadback
  subst call
  exact ⟨source, equation, entry, rfl, adapter, sat, ports, projected, delta,
    entry.holds.spendAuthority, entry.holds.newCommitment⟩

#print axioms SproutProofAt.assignCertified
#print axioms certifiedHolding

end Downstream.SproutAssurance
