import Zcash.Runtime.Historical.BranchProbe
import Zcash.Validation.Historical.Ironwood.LocalDecision

def main : List String → IO UInt32 :=
  Zcash.Runtime.Historical.BranchProbe.run Zcash.Validation.Historical.Ironwood.LocalDecision.check
