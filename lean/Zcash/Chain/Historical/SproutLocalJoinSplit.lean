module

public import Zcash.Chain.Historical.SproutJoinSplit
public import Zcash.Validation.Historical.LocalJoinSplit

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement
open JoinSplitPlan (Ed25519Deployment Ed25519Adapter LocalSignatureMode SignatureInput signatureRevision)

/-- The locally checked receipt observations, indexed by this accepted
source and selected authority. The ordinary inventory independently ties
these observations to original transaction spans and their signing digests. -/
def LocalJoinSplitAuthorization (deployment : Ed25519Deployment) (_blake : Blake2b256.Interpretation)
    (accepted : Accepted) : Prop :=
  ∀ r ∈ accepted.receipts, ∀ observation, r.sproutSignature = some observation →
    deployment.supports accepted.prepared.era = true ∧
      (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512
        ⟨signatureRevision accepted.prepared.era, observation.publicKey, observation.signature, observation.sighash⟩

theorem localSignatureReceipts_authorization {mode scope supplied result}
    (localOk : localSignatureReceipts mode scope supplied = .ok result.receipts)
    (scopeEq : result.checked.scope = scope) : LocalJoinSplitAuthorization mode.deployment blake result := by
  have run : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
      scope.commitments.projection supplied = .ok result.receipts := by
    cases checked : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify mode scope.prepared
        scope.commitments.projection supplied <;>
      simp_all [localSignatureReceipts, Except.mapError]
  intro receipt member observation observed
  have good := JoinSplitPlan.normalizeSignatures_verified run member observed
  simp only [Accepted.prepared, scopeEq]
  exact ⟨good.1, (Ed25519Adapter.verify_eq_true_iff _ _).mp good.2⟩

theorem CheckedJoinSplit.localAuthorization {deployment blake accepted tx row}
    (checked : CheckedJoinSplit blake accepted tx row)
    (localChecked : LocalJoinSplitAuthorization deployment blake accepted) :
    (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input := by
  obtain ⟨_, ok, selected⟩ := checked.inventory
  obtain ⟨planned, matched⟩ := JoinSplitPlan.check_success ok
  obtain ⟨r, mem, _, _, _, obs, _⟩ := JoinSplitPlan.signature_receipt matched selected
  have verified := (localChecked r mem _ obs).2
  obtain ⟨_, _, _, _, auth, _⟩ := JoinSplitPlan.transaction_source planned selected
  have revision : tx.authorization.input.revision = signatureRevision accepted.prepared.era := by rw [auth]; rfl
  have same : (⟨signatureRevision accepted.prepared.era, tx.authorization.observation.publicKey,
      tx.authorization.observation.signature, tx.authorization.observation.sighash⟩ : SignatureInput) =
        tx.authorization.input := by
    cases inputEq : tx.authorization.input with
    | mk rev key signature message =>
      simp only [inputEq] at revision
      simp [JoinSplitPlan.AuthorizationCall.observation, inputEq, revision]
  rwa [same] at verified

/-- Hidden-note conclusions keep only the actual proof verifier,
proof-specific extraction and circuit correspondence premises. Local
Ed25519 validity is a conclusion, not a meaning supplied by the caller. -/
theorem CheckedJoinSplit.localStatement {sha blake before cursor time accepted tx row native circuit deployment}
    (checked : CheckedJoinSplit blake accepted tx row)
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before)
    (localChecked : LocalJoinSplitAuthorization deployment blake accepted)
    (provider : JoinSplitProofProvider native before (cursor.bytes.extract cursor.position cursor.limit) accepted)
    (extract : row.Extracts native circuit) (correct : row.CircuitCorrespondence circuit) :
    (deployment.adapter accepted.prepared.era).Valid Ed25519.concreteSha512 tx.authorization.input ∧
      JoinSplitEffects before accepted row.site ∧
      ∃ assignment w, circuit.Satisfies row.input assignment ∧ circuit.witness assignment = some w ∧
        Holds row.input.inputs w ∧
        w.hiddenDelta = row.site.description.fields.vpubOld - row.site.description.fields.vpubNew ∧
        row.site.leaves = [(w.new 0).commitment, (w.new 1).commitment] :=
  ⟨checked.localAuthorization localChecked,
    checked.proofStatement source invariant (checked.nativeProof source provider) extract correct⟩

end Zcash.Validation.Historical.MixedBlockValidation
