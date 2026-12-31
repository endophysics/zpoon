module

import Zcash.Chain.Historical.SproutLifecycle.AssignmentLocal

open Zcash.Primitives Zcash.Primitives.Groth16 Zcash.Primitives.Historical
open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan
open MixedBlockValidation
open Zcash.Pools.Sprout.Statement

example (key : SelectedSproutKey) :
    key.key.encode = sproutKeyBytes ∧ key.cache = prepare key.key ∧ key.key.ic.length = 10 ∧
      decodeKeyPrefix 10 sproutKeyBytes = .ok (key.key, sproutKeyBytes.size) :=
  ⟨key.exactBytes, key.cache_eq, key.arity, key.fullConsumption⟩

example {p script path i j} (call : SproutProofAt p.blake path i j)
    (history : SproutHistory p script path) (key : SelectedSproutKey)
    (ok : call.row.checkGroth16 key = .ok ()) :
    ∃ (selected : SelectedSproutKey) (proof : Proof),
      selected.key.encode = sproutKeyBytes ∧
      call.row.proofSpan = Description.proofSpan call.row.site.description ∧
      decodeProof (call.row.proofSpan.extract call.edge.source.raw) = .ok proof ∧ proof.Valid ∧
      Groth16Equation selected.key (groth16Scalars (pack .groth16 call.row.publicBytes)) proof := by
  have atEdge := call.originalGroth16 history (ProofCall.localGroth16_of_check ok)
  obtain ⟨selected, proof, decoded, valid, _, equation⟩ := atEdge.equation
  exact ⟨selected, proof, selected.exactBytes, atEdge.proofSpan, decoded, valid, equation⟩

example {blake path i j native circuit deployment} (call : SproutProofAt blake path i j)
    (key : SelectedSproutKey) (ok : call.row.checkGroth16 key = .ok ())
    (signature : LocalJoinSplitAuthorization deployment blake call.edge.result)
    (extract : call.row.LocalExtracts circuit) (correct : call.row.CircuitCorrespondence circuit) :
    ∃ selected : SproutAssignment native circuit Ed25519.concreteSha512 blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era :=
  call.assignFromLocalGroth16 (ProofCall.localGroth16_of_check ok) signature extract correct

#print axioms SelectedSproutKey.fullConsumption
#print axioms groth16Scalars_val
#print axioms ProofCall.localGroth16_of_check
#print axioms CheckedJoinSplit.originalGroth16
#print axioms SproutProofAt.assignFromLocalGroth16
