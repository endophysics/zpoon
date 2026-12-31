import Zcash.Primitives.Ironwood.Selected
import Zcash.Validation.Historical.Ironwood.LocalAuthorization

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood Zcash.Pools.Orchard.Statement

/-- The key and reader come from the input's source-selected revision.
Malformed payloads in the representable domain are invalid, not unsupported. -/
def LocalDecision.check (b : Input) : LocalAuthorization.Verdict :=
  if Selected.check b then .accepted
  else if Selected.InDomain b then .invalid else .unsupported

theorem LocalDecision.check_iff {b : Input} :
    check b = .accepted ↔ Selected.Supported b ∧ Selected.Accepted b := by
  rw [← Selected.check_iff]
  cases h : Selected.check b <;> by_cases domain : Selected.InDomain b <;> simp [check, h, domain]

theorem LocalDecision.check_unsupported_iff {b : Input} :
    check b = .unsupported ↔ ¬ Selected.InDomain b := by
  by_cases inDomain : Selected.InDomain b
  · cases h : Selected.check b <;> simp [check, h, inDomain]
  · have rejected : Selected.check b = false := Bool.eq_false_iff.mpr fun accepted =>
      inDomain (Selected.check_iff.mp accepted).1.domain
    simp [check, rejected, inDomain]

theorem LocalDecision.check_invalid_iff {b : Input} :
    check b = .invalid ↔ Selected.InDomain b ∧ ¬ (Selected.Supported b ∧ Selected.Accepted b) := by
  rw [← Selected.check_iff]
  cases h : Selected.check b <;> by_cases domain : Selected.InDomain b <;> simp [check, h, domain]

theorem LocalDecision.check_postNu63_iff {b : Input} (revision : b.revision = .postNu63) :
    check b = .accepted ↔ Supported b ∧ b.Accepted postNu63 :=
  check_iff.trans (Selected.postNu63_iff revision)

theorem LocalAuthorization.Site.supported {scope} (site : LocalAuthorization.Site LocalDecision.check scope) :
    Selected.Supported (input site.source site.plan) :=
  (LocalDecision.check_iff.mp site.ran).1

theorem LocalAuthorization.Site.formal {scope} (site : LocalAuthorization.Site LocalDecision.check scope) :
    Selected.Accepted (input site.source site.plan) :=
  (LocalDecision.check_iff.mp site.ran).2

theorem LocalAuthorization.Site.logicalArity {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) {use : ActionAuthorization.ActionUse}
    (row : use ∈ site.plan.actions) :
    use.inputs.instanceValues.length = instanceArity site.source.revision :=
  PublicInputs.instanceValues_length
    (site.supported.domain.rows _ (List.mem_map_of_mem row))

theorem LocalAuthorization.Site.formalPostNu63 {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) (modern : site.source.revision = .postNu63) :
    (input site.source site.plan).Accepted postNu63 :=
  ((LocalDecision.check_postNu63_iff modern).mp site.ran).2

end Zcash.Validation.Historical.Ironwood
