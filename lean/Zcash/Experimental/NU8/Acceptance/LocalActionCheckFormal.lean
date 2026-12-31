import Zcash.Experimental.NU8.Acceptance.LocalActionCheckSource
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck

open Zcash.Primitives.Ironwood
open Zcash.Validation.Historical.Ironwood

/-- The selected concrete deployment verifies the exact constructed input,
    independently of where SpendAuth was decided. -/
theorem Residual.formal (a : Residual) (checker : a.checker = LocalDecision.check) :
    Supported a.input ∧ a.input.Accepted postNu63 :=
  (LocalDecision.check_postNu63_iff (b := a.input) (by
    change a.prepared.input.revision = _
    rw [a.prepared.inputAt])).mp (checker ▸ a.proof)

/-- Complete consumption and canonical serialization of the original V7 proof
    span, with no supplied bytes or substitute verifier. -/
theorem Residual.consumedModern (a : Residual) (checker : a.checker = LocalDecision.check)
    {j b} (source : a.site = .v7 j) (bundle : j.bundle = .protocol b) :
    let bytes := Authorization.Shielded.Ironwood.proofBytes b
    ∃ ps, (Zcash.Snark.readProof? (postNu63.shape a.input.actions.length)).run bytes.data.toList = some (ps, []) ∧
      Zcash.Snark.serializeProof ps = bytes.data.toList := by
  dsimp only
  rw [← (a.modernArguments source bundle).1]
  exact (a.formal checker).2.canonical

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck
