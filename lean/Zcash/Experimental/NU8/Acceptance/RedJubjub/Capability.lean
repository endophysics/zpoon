module

import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
public import Zcash.Experimental.NU8.Policy.AdmissionExec
public import Zcash.Experimental.NU8.Economics.Exec

@[expose] public section
namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

/-- Capability of the typed local checker, not permission to admit this
variant. Consensus policy can reject the original bytes before constructing
this job. A rejected typed capability does not consume any signature verdict. -/
theorem unsupported_capability {j : Authorization.Shielded.Job} {p : Authorization.Shielded.SaplingPlan}
    (wire : j.bundle = .sapling p) (unsupported : supported p = false) (i : Nat) (e : MixedShielded.Evidence) :
    checkJob i (.modern j) e = stop (.unsupported "Sapling signature variant") := by
  simp [checkJob,prepare,RedJubjub.wire,wire,unsupported,bind,Except.bind,prepareFailure]

/-- Policy preflight classifies unknown signature metadata as consensus
invalidity, even though a manually presented plan is outside the local
verifier's advertised capability. -/
theorem rejected_metadata : Economics.classify (.preflight (.onTransaction 0 .metadata)) = .rejected (.policy (.preflight (.onTransaction 0 .metadata))) := by decide

/-- An illustrative but inactive registry pair is not an implemented bundle. -/
theorem rejected_inactive : Economics.classify (.preflight (.onTransaction 0 .activation)) = .rejected (.policy (.preflight (.onTransaction 0 .activation))) := by decide

end Zcash.Experimental.NU8.Acceptance.RedJubjub
