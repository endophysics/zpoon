module

public import Zcash.Runtime.Historical.RawLocalOpeningPhgr
import Zcash.Runtime.Historical.CanonicalPhgrAlphaA
import Zcash.Runtime.Historical.CanonicalPhgrAlphaC
import Zcash.Runtime.Historical.CanonicalPhgrGamma
import Zcash.Runtime.Historical.CanonicalPhgrGammaBeta2
import Zcash.Runtime.Historical.CanonicalPhgrRCZ

public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open Zcash.Primitives.PHGR PhgrRepresentation

/-- The selected PHGR verifying key with a kernel-checked representation of
its immutable Montgomery byte stream. This certifies the point, subgroup,
and ordered query layout; digest identity and setup security are separate. -/
def canonicalPhgr : {key : VerifyingKey // KeyCoordinates sproutKeyBytes key} :=
  ⟨⟨alphaA, alphaB, alphaC, gamma, gammaBeta1, gammaBeta2, rCZ, icBase,
      [ic0, ic1, ic2, ic3, ic4, ic5, ic6, ic7, ic8]⟩,
    wire_size, wire_header, alphaA_at alphaA_subgroup, alphaB_at,
    alphaC_at alphaC_subgroup, gamma_at gamma_subgroup, gammaBeta1_at,
    gammaBeta2_at gammaBeta2_subgroup, rCZ_at rCZ_subgroup, icBase_at, rfl,
    .cons ic0_at (.cons ic1_at (.cons ic2_at (.cons ic3_at (.cons ic4_at
      (.cons ic5_at (.cons ic6_at (.cons ic7_at (.cons ic8_at (.nil _)))))))))⟩

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
