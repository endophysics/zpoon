import Zcash.Runtime.Historical.RedJubjub.Cli
import Zcash.Validation.Historical.Ironwood.LocalDecision

def main (args : List String) : IO UInt32 :=
  Zcash.Runtime.Historical.RedJubjub.run Zcash.Validation.Historical.Ironwood.LocalDecision.check args
