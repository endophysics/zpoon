import Zcash.Runtime.Historical.LocalStartupProofs
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Primitives Zcash.Validation.Historical JoinSplitPlan Ironwood

/-- The selected policy and exact parameter owners projected from startup.
No IO return, availability or next-attempt result is part of this value. -/
structure StartupSelection (sdk : Ed25519Deployment) (providers : Providers) where
  saplingKey : SaplingGroth16.Keys
  groth16 : Groth16.SelectedSproutKey
  phgr : PHGR.SelectedKey
  startup : BranchProbe.LocalSelection LocalDecision.check (.local sdk) providers
  sapling : providers.localSapling = some saplingKey
  proofRoute : providers.proofRoute = ⟨.standalone groth16, .standalone phgr⟩
  script : providers.script = ScriptLocal.combined
  challenge : providers.scriptChallenge = none

end Zcash.Runtime.Historical.BranchProbe.LocalSource
