module

public import Zcash.Chain.Historical.SproutSelectedCircuit

@[expose] public section

namespace Downstream.SproutAssurance

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical JoinSplitPlan MixedBlockValidation
open Zcash.Primitives Zcash.Pools.Sprout.Circuit Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS

/-- Apply the loaded certificate to the original installed occurrence. The
certificate already contains structural recognition for its own artifact;
no substitute setup, circuit or native proof job is supplied here. -/
def Installed (c : CertifiedCircuit) : Prop :=
  ∀ {p script path i j native deployment}
    (history : SproutHistory p script path) (call : SproutProofAt p.blake path i j)
    (verified : LocalSproutGroth16 p call.edge) (hash : p.blake = Blake2b256.hash)
    (revision : call.row.input.revision = .groth16)
    (signed : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (knowledge : call.row.Knowledge c.key c.artifact),
    call.row.OriginalGroth16 call.tx.authorization call.edge.source.raw ∧
    Groth16.SproutProofEquation c.key (primary call.row.input.inputs).tail
      (call.row.proofSpan.extract call.edge.source.raw) ∧
    ∃ selected : SproutAssignment native (selectedCircuit c.artifact) Ed25519.concreteSha512 p.blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era ∧
      let a : Assignment := selected.assignment
      Satisfied c.artifact.system a ∧ a.publicInputs = primary call.row.input.inputs ∧
      JoinSplit.project a = selected.witness ∧ selected.witness.hiddenDelta = publicDelta call.row.input.inputs ∧
      (∀ slot, (selected.witness.old slot).note.addressKey = prfAddr (selected.witness.old slot).secret 0) ∧
      (∀ slot, commitmentAt call.row.input.inputs slot = (selected.witness.new slot).commitment)

theorem installed (c : CertifiedCircuit) : Installed c := by
  intro p script path i j native deployment history call verified hash revision signed knowledge
  obtain ⟨source, equation, entry, same, adapter⟩ := call.assignCertified (native := native)
    history c verified hash revision signed knowledge
  obtain ⟨sat, ports, projected, delta⟩ := entry.certifiedReadback
  subst call
  exact ⟨source, equation, entry, rfl, adapter, sat, ports, projected, delta,
    entry.holds.spendAuthority, entry.holds.newCommitment⟩

/-- Produce one dependent result offline. Its proof can be specialized repeatedly
without loading files in an acceptance or publication turn. -/
@[no_expose] def loadInstalled (matrix params radix radixOne : System.FilePath)
    (eval : Zcash.Pools.Sapling.Circuit.BellmanSetupPairing.Evaluator := .lean) :
    IO (Except CertifiedCircuit.LoadError { c : CertifiedCircuit // Installed c }) := do
  return (← CertifiedCircuit.load matrix params radix radixOne eval).map fun c => ⟨c, installed c⟩

#print axioms SproutProofAt.assignCertified
#print axioms certifiedHolding

end Downstream.SproutAssurance
