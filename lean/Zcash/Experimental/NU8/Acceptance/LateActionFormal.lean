import Zcash.Experimental.NU8.Acceptance.LateAction
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Experimental.NU8.Acceptance.LocalActionCheck
open Zcash.Primitives.Ironwood
open Zcash.Validation.Historical.Ironwood

/-- The selected post-NU6.3 mathematical relation, including canonical
    original proof-byte consumption, instantiates the modular adapter. -/
theorem deployedDecision : Decision LocalDecision.check (fun b => b.Accepted postNu63) := by
  constructor
  · intro b revision valid
    exact (LocalDecision.check_postNu63_iff revision).mpr valid
  · intro b revision invalid
    apply LocalDecision.check_invalid_iff.mpr
    refine ⟨⟨invalid.count, by simpa [revision] using invalid.domain⟩, ?_⟩
    exact fun h => invalid.invalid ((Selected.postNu63_iff revision).mp h)

end Zcash.Experimental.NU8.Acceptance.LocalActionCheck
