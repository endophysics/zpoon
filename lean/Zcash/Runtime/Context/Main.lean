module

import Zcash.Runtime.FileWorker
import Zcash.Runtime.ContextProtocol

/-- Native contextual consensus worker; M0 BZCQ/BZCR semantics remain unchanged. -/
public def main (args : List String) : IO Unit :=
  Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.ContextProtocol.maxFrameBytes
    Zcash.Runtime.ContextProtocol.process args
