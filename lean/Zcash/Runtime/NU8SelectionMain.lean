module

public import Zcash.Runtime.NU8Selection

import Zcash.Runtime.NU8RedPallas

public def main (args : List String) : IO Unit :=
  Zcash.Runtime.NU8Selection.run args (some Zcash.Runtime.NU8RedPallas.observed)
