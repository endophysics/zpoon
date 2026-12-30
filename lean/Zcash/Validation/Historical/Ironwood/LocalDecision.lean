import Zcash.Validation.Historical.Ironwood.Local
import Zcash.Validation.Historical.Ironwood.LocalAuthorization
import Zcash.Validation.Historical.RedPallas.Bundle

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood
open Zcash.Pools.Orchard.Statement ActionAuthorization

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

/-- The selected concrete aggregate verifier, stated at the shared encoded
boundary. The witnesses here are public input rows, not circuit witnesses. -/
def LocalDecision.aggregate : RedPallas.Aggregate :=
  fun revision rows bytes =>
    ∃ actions : List PublicInputs,
      actions.map (fun action => action.instanceValues.map encodeBase) = rows ∧
        Supported ⟨revision, actions, bytes⟩ ∧
        (Input.mk revision actions bytes).Accepted postNu63

private theorem LocalDecision.planAggregate {source : Occurrence} {plan : Plan}
    (ran : LocalDecision.check (input source plan) = .accepted) :
    LocalDecision.aggregate source.revision (Pallas.readback source plan).instances source.proofBytes := by
  obtain ⟨supported, accepted⟩ := LocalDecision.check_iff.mp ran
  refine ⟨(input source plan).actions, ?_, supported, accepted⟩
  rw [Pallas.instances_readback, ← input_instances source plan, List.map_map]
  rfl

theorem LocalAuthorization.CheckedOccurrence.localVerification {source : Occurrence}
    (checked : LocalAuthorization.CheckedOccurrence LocalDecision.check true source) :
    Verification (RedPallas.algorithms LocalDecision.aggregate) source checked.plan :=
  RedPallas.verified (checked.signed rfl) (LocalDecision.planAggregate checked.ran)

theorem LocalAuthorization.Site.localVerification {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) (full : site.Full) :
    Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan :=
  RedPallas.verified (site.signatureVerified full) (LocalDecision.planAggregate site.ran)

theorem LocalAuthorization.Site.localSignatures {scope}
    (site : LocalAuthorization.Site LocalDecision.check scope) (full : site.Full) :
    site.Signatures (RedPallas.algorithms LocalDecision.aggregate) :=
  let verified := site.localVerification full
  ⟨verified.spends, verified.binding⟩

end Zcash.Validation.Historical.Ironwood
