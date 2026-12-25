module

import ZpoonPallasNU8
import Zcash.Runtime.NU8Acceptance

public def main (args : List String) : IO Unit :=
  Zcash.Runtime.NU8Acceptance.runWith args ZpoonPallasNU8.withConcrete .historical
