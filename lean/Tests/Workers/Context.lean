module

import Zcash.Runtime.FileWorker
import Tests.Controls.Context
meta import Zcash.Runtime.FileWorker
meta import Tests.Controls.Context

/-- Mutation selectors exist only in this test executable, never in production context workers. -/
public def main (args : List String) : IO Unit :=
  match args with
  | name :: paths =>
      Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.ContextProtocol.maxFrameBytes
        (Zcash.Runtime.ContextProtocol.processWith (Tests.Controls.Context.evaluate name)) paths
  | [] => Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.ContextProtocol.maxFrameBytes
    Zcash.Runtime.ContextProtocol.process []
