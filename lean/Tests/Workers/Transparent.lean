module

import Zcash.Runtime.FileWorker
import Tests.Controls.Transparent
meta import Zcash.Runtime.FileWorker
meta import Tests.Controls.Transparent

/-- Mutation selectors exist only in this seeded test executable, never in production. -/
public def main (args : List String) : IO Unit :=
  match args with
  | mutant :: paths =>
      Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.Transparent.Protocol.maxFrameBytes
        (Zcash.Runtime.Transparent.Protocol.processWith (Tests.Controls.Transparent.evaluate mutant)) paths
  | [] =>
      Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.Transparent.Protocol.maxFrameBytes
        Zcash.Runtime.Transparent.Protocol.process []
