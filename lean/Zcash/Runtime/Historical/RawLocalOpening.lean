import Zcash.Runtime.Historical.RawLocalOpeningCore
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open WorkerReplay (World)
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch

abbrev Capability := CapabilityFor LocalDecision.check
abbrev Opened := OpenedFor LocalDecision.check

abbrev Opened.toCapability {host keys deployment profile raw p initial t}
    (opened : Opened host keys deployment profile raw p initial t) :
    Capability host keys deployment p t :=
  opened.toCapabilityFor

/-- The selected in-process checker, exact parameters and genesis are installed
by the actual startup at the supplied entry world. -/
theorem startLocal_complete {deployment profile raw s}
    (source : Source deployment profile raw) (keys : KeySource) (host : ReferenceHost) (ready : host.live 9 s) :
    ∃ (p : Providers) (initial : State) (t : World),
      startLocal LocalDecision.check (.local deployment) profile raw s = .ok (.ok (p, ⟨⟨initial, []⟩, 0⟩)) t ∧
      Opened host keys deployment profile raw p initial t :=
  startLocal_complete_for LocalDecision.check source keys host ready

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
