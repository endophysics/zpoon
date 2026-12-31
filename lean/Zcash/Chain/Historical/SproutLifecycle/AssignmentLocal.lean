module

public import Zcash.Chain.Historical.SproutLifecycle.Assignment
public import Zcash.Chain.Historical.SproutLocalJoinSplit

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical
open MixedBlockValidation
open Zcash.Pools.Sprout.Statement

/-- Use the locally checked transaction-level profile and concrete SHA-512
at the same original proof. The native provider now covers only proof jobs;
local signature validity supplies neither extraction nor circuit meaning. -/
theorem SproutProofAt.assignFromLocal {p script path i j native circuit deployment}
    (call : SproutProofAt p.blake path i j) (history : SproutHistory p script path)
    (provider : JoinSplitProofProvider native call.edge.before call.edge.source.raw call.edge.result)
    (localChecked : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (extraction : call.row.Extracts native circuit)
    (correspondence : call.row.CircuitCorrespondence circuit) :
    ∃ selected : SproutAssignment native circuit Ed25519.concreteSha512 p.blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era := by
  have signature := call.checked.localAuthorization localChecked
  have accepted := call.checked.nativeProof (call.source history) (by simpa using provider)
  obtain ⟨assignment, witness, satisfies, projects, holds, _⟩ :=
    call.row.statement accepted extraction correspondence
  exact ⟨⟨call, .inl accepted, assignment, satisfies, witness, projects, holds, _, signature⟩, rfl, rfl⟩

/-- Both verifier results are local and occurrence/transaction scoped. The
compiled checks establish no circuit correspondence or extraction. -/
theorem SproutProofAt.assignFromLocalGroth16 {blake path i j native circuit deployment}
    (call : SproutProofAt blake path i j)
    (accepted : call.row.LocalGroth16)
    (localChecked : LocalJoinSplitAuthorization deployment blake call.edge.result)
    (extraction : call.row.LocalExtracts circuit)
    (correspondence : call.row.CircuitCorrespondence circuit) :
    ∃ selected : SproutAssignment native circuit Ed25519.concreteSha512 blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era :=
  call.assignFromGroth16 accepted extraction correspondence (call.checked.localAuthorization localChecked)

end Zcash.Chain.Historical.Branch
