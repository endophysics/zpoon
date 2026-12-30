import Zcash.Validation.Historical.Ironwood.Local
import Zcash.Validation.Historical.Ironwood.LocalAuthorization

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood

/-- The selected executable uses the concrete post-NU6.3 parameters. There
is no caller-selected key or native Boundary at the checker call. -/
def LocalDecision.check (b : Input) : LocalAuthorization.Verdict :=
  match Local.check b with
  | .accepted => .accepted
  | .invalid => .invalid
  | .unsupported => .unsupported

theorem LocalDecision.check_iff {b : Input} :
    check b = .accepted ↔ Supported b ∧ b.Accepted postNu63 := by
  rw [← Local.check_iff]
  cases h : Local.check b <;> simp [check, h]

theorem LocalAuthorization.Site.supported {scope} (site : LocalAuthorization.Site LocalDecision.check scope) :
    Supported (input site.source site.plan) :=
  (LocalDecision.check_iff.mp site.ran).1

theorem LocalAuthorization.Site.formal {scope} (site : LocalAuthorization.Site LocalDecision.check scope) :
    (input site.source site.plan).Accepted Zcash.Primitives.Ironwood.postNu63 :=
  (LocalDecision.check_iff.mp site.ran).2

end Zcash.Validation.Historical.Ironwood
