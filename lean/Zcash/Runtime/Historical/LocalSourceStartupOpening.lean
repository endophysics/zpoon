import Zcash.Runtime.Historical.LocalSourceStartup
import Zcash.Runtime.Historical.RawLocalOpening

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

/-- The selected field projection of an actual reference and parameter
opening. A compatible adapter can expose these same fields without reusing
this worker's controller, references or generation. -/
def StartupSelection.ofCapability {host keys sdk providers world}
    (capability : RawLocalOpening.Capability host keys sdk providers world) : StartupSelection sdk providers :=
  ⟨keys.sapling, keys.groth16, keys.phgr, capability.selection, capability.sapling, capability.proofRoute,
    capability.script, capability.noScriptChallenge⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
