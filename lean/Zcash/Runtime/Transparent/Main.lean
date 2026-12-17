module

import Zcash.Runtime.FileWorker
import Zcash.Runtime.Transparent.Protocol

/-- Native seeded transparent plan worker; no runtime substitution or mutation selector. -/
public def main (args : List String) : IO Unit :=
  Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.Transparent.Protocol.maxFrameBytes
    Zcash.Runtime.Transparent.Protocol.process args
