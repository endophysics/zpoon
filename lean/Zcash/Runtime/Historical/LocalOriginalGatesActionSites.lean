module

public import Zcash.Runtime.Historical.LocalOriginalGatesSapling
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.Ironwood.LocalAuthorizationProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Pools.Orchard.Historical (Bundle SourceBundle SourceCanonicalProofLength SourceProofLength)

/-- Rejoin a scheduled job to its exact original indexed byte view, ordered
context, and era-selected pool and proof revision, before any verification. -/
theorem actionOriginal {sha blake parent raw time scope job} {pool : Pool}
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope) (member : job ∈ scope.prepared.jobs)
    (kind : job.kind = pool.jobKind) :
    ∃ site : Occurrence, site.job = job ∧ site.Original scope.prepared scope.commitments.projection raw := by
  obtain ⟨tx, bundle, atPrepared, present, owned⟩ := Ironwood.LocalAuthorization.scheduled_owner
    prep.binding.2.2.2 kind member
  have atTx : scope.commitments.projection.block.transactions[job.txIndex]? = some tx := by
    simpa only [prep.binding.2.1] using atPrepared
  have projection := prep.commitments.projection
  have bound : job.txIndex < scope.commitments.projection.view.transactions.length := by
    rw [projection.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let view := scope.commitments.projection.view.transactions[job.txIndex]
  have indexed : scope.commitments.projection.view.transactions[job.txIndex]? = some view := List.getElem?_eq_getElem bound
  obtain ⟨planned, projected, planView, hit, roles⟩ := projection.transaction_at_role indexed
  have sameTx := Option.some.inj (hit.symm.trans atTx)
  subst projected
  obtain ⟨proofs, format, branch, _, _, orchard, ironwood, _⟩ := transactions tx (List.mem_of_getElem? atTx)
  obtain ⟨transaction, component, tail, readback⟩ := component_source (originalFrame projection)
    (indexed.trans (congrArg some planView.symm)) roles prep.admission.supportedNext.1 format branch orchard present
  obtain ⟨revision, policy⟩ := selected_revision readback.allowed readback.region
  have shape : SourceBundle parent.profile.consensus.subsidy.maxMoney (some bundle) := by
    cases pool with
    | orchard => exact (show tx.orchard = some bundle from present) ▸ orchard.1
    | ironwood => exact (show tx.ironwood = some bundle from present) ▸ ironwood
  have size : 0 < component.actions.length ∧ component.actions.length < 2 ^ 16 := by
    have positive : 0 < bundle.actions.length := List.length_pos_iff.mpr shape.1
    simpa only [readback.length] using And.intro positive shape.2.1
  have proofSize (canonical : revision ≠ .insecurePreNu62) : SourceProofLength component.actions.length tail.proof.length := by
    have exactLength : SourceCanonicalProofLength (some bundle) := by
      cases pool with
      | orchard =>
          have active := orchard_canonical_active prep.admission.eraSelected policy canonical
          exact (show tx.orchard = some bundle from present) ▸ proofs.1 active
      | ironwood => exact (show tx.ironwood = some bundle from present) ▸ proofs.2.1
    simpa only [SourceCanonicalProofLength, readback.length, readback.proofLength] using exactLength
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt fold atTx
  have exactContext : scope.prepared.scriptContexts[job.txIndex]? = some job.previousOutputs := by
    rw [congrArg Job.previousOutputs owned]
    simp [verifyJob, semanticBaseJob, context]
  have boundJob : BoundNativeJob scope.prepared job := by rw [owned]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let site : Occurrence := ⟨job, pool, revision, transaction, component, tail⟩
  exact ⟨site, rfl, ⟨⟨kind, boundJob, exactContext, policy, readback.allowed, readback.branch,
    readback.region, readback.tailAt, size, readback.flags, proofSize⟩, prep.binding.2.1.symm,
    readback.original, readback.bytes, readback.wire,
    tx, bundle, atPrepared, present, readback.balance, readback.length, readback.anchor⟩⟩

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
