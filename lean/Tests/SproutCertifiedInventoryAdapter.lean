module

import Zcash.Chain.Historical.SproutSelectedCircuit

namespace Tests.SproutCertifiedInventoryAdapter

open Zcash.Primitives Zcash.Validation.Historical MixedBlockValidation JoinSplitPlan
open Zcash.Chain.Historical.Branch

-- The same pre-Canopy occurrence must not collapse to a single adapter
-- merely because both deployments can prove the same signature validity.
example {p script path native start i j edge site}
    (history : SproutHistory p script path) (cert : CertifiedCircuit)
    (hash : p.blake = Blake2b256.hash)
    (accepted : ∀ deployment, ∀ {i j}, start ≤ i → ∀ call : SproutProofAt p.blake path i j,
      LocalSproutGroth16 p call.edge ∧ call.row.input.revision = .groth16 ∧
      LocalJoinSplitAuthorization deployment p.blake call.edge.result ∧
      call.row.Knowledge cert.key cert.artifact)
    (indexed : path.records.reverse[i]? = some edge) (inScope : start ≤ i)
    (row : edge.sproutSites[j]? = some site)
    (preCanopy : signatureRevision edge.result.prepared.era = .preCanopy) :
    let legacy := SproutInventoryContext.fromCertificates (native := native) start history cert hash (accepted .legacy)
    let modern := SproutInventoryContext.fromCertificates (native := native) start history cert hash (accepted .modern)
    (legacy.selection ⟨indexed, inScope⟩ row).adapter = .sodium1015 ∧
      (modern.selection ⟨indexed, inScope⟩ row).adapter = .sodium1018ZcashPatches := by
  refine ⟨?_, ?_⟩
  · simpa only [Ed25519Deployment.adapter, preCanopy] using
      SproutInventoryContext.fromCertificates_selection_adapter (native := native)
        start history cert hash (accepted .legacy) ⟨indexed, inScope⟩ row
  · simpa only [Ed25519Deployment.adapter, preCanopy] using
      SproutInventoryContext.fromCertificates_selection_adapter (native := native)
        start history cert hash (accepted .modern) ⟨indexed, inScope⟩ row

end Tests.SproutCertifiedInventoryAdapter
