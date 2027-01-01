import Zcash.Runtime.Historical.WorkerLocalExecution
import Zcash.Validation.Historical.ExperimentalReservation

namespace Zcash.Validation.Historical.ExperimentalReservation

open Zcash.Chain.Historical.Branch (Edge)
open Zcash.Upgrades.Historical (sourceEraAt)

/-- The selected format authority on the original occurrences of this edge.
Network scope is supplied explicitly; this does not authenticate a profile as
public Mainnet or Testnet from its editable name. -/
structure OriginalVersionAssessment (deployment : Deployment)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (edge : Edge) : Prop where
  original : MixedBlockProjection.Source sha blake ⟨edge.source.raw, 0, edge.source.raw.size⟩
    edge.result.commitments.projection
  era : sourceEraAt edge.before.profile.consensus (edge.before.height + 1) = some edge.result.prepared.era
  operational : ∀ tx ∈ edge.result.commitments.projection.block.transactions,
    SourceTransactionFormat edge.result.prepared.era tx
  agreement : BlockExperimentalReservationAgreement deployment edge.result.prepared.era
      edge.result.commitments.projection.block ↔
    ∀ tx ∈ edge.result.commitments.projection.block.transactions,
      SourceProtocolTransactionFormat deployment edge.result.prepared.era tx

/-- Read the format authority from the same original projection and actual
preparation, independently of the choice of authorization provider. -/
theorem OriginalVersionAssessment.ofPrepared {sha blake} {edge : Edge} (deployment : Deployment)
    (source : MixedBlockValidation.PreparedSource sha blake edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope)
    (prepared : prepareBlock edge.before edge.result.commitments.projection.block edge.source.receivedAt =
      .ok edge.result.prepared) :
    OriginalVersionAssessment deployment sha blake edge := by
  have operational : ∀ tx ∈ edge.result.commitments.projection.block.transactions,
      SourceTransactionFormat edge.result.prepared.era tx := by
    intro tx member
    have bound : edge.result.prepared.block = edge.result.commitments.projection.block :=
      source.binding.2.1
    exact (prepareBlock_success_transactions _ _ _ _ prepared tx (bound.symm ▸ member)).2.1
  refine ⟨source.commitments.projection, source.admission.eraSelected, operational, ?_⟩
  constructor
  · intro agrees tx member
    exact ((agreement_iff_source _ _ _).mp (agrees tx member)).mp (operational tx member)
  · intro protocol tx member
    exact (agreement_iff_source _ _ _).mpr ⟨fun _ => protocol tx member, And.left⟩

end Zcash.Validation.Historical.ExperimentalReservation

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical.ExperimentalReservation

/-- The same contextual result for an observed selected-mode edge, including
freshly replayed and published edges. -/
theorem LocalProofObserved.experimentalReservation {p check mode keys edge}
    (observed : LocalProofObserved p check mode keys edge) (deployment : Deployment) :
    OriginalVersionAssessment deployment p.sha p.blake edge := by
  obtain ⟨out, same, done⟩ := observed
  have source := done.source.selected
  have prepared := done.source.prepareBlock
  rw [same] at source prepared
  exact .ofPrepared deployment source.1 prepared

end Zcash.Chain.Historical.Branch

namespace Zcash.Runtime.Historical.BranchProbe.WorkerLocalExecution

open WorkerPreparation WorkerAuthorization
open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical.ExperimentalReservation

/-- The actual local worker uses the operational interpretation, even on a
public deployment. It agrees with the literal note exactly on the returned
assessment's domain, not merely because its decoder succeeded. -/
theorem configured_attempt_experimentalReservation {p providers equihash replay limit c input}
    {ok : Checked c input} (deployment : Deployment)
    (selected : LocalSelection p providers) (sprout : providers.localSprout = true)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) c input) (.ok ok)) :
    OriginalVersionAssessment deployment p.sha p.blake (recorded ok) :=
  (configured_attempt selected sprout ran).1.experimentalReservation deployment

end Zcash.Runtime.Historical.BranchProbe.WorkerLocalExecution
