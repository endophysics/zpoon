module

import Zcash.Experimental.NU8.Acceptance.Pallas
import Zcash.Runtime.NU8Acceptance

public def main (args : List String) : IO Unit :=
  Zcash.Runtime.NU8Acceptance.runWith args Zcash.Experimental.NU8.Acceptance.Pallas.withConcrete .historical
