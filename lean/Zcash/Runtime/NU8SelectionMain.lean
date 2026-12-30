import Zcash.Runtime.NU8Selection
import Zcash.Runtime.NU8RedPallas
import Zcash.Validation.Historical.Ironwood.LocalDecision

def main (args : List String) : IO Unit :=
  Zcash.Runtime.NU8Selection.run args (some Zcash.Runtime.NU8RedPallas.observed)
    (some Zcash.Validation.Historical.Ironwood.LocalDecision.check)
