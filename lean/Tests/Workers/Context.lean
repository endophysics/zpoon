import Zcash.Runtime.FileWorker
import Tests.Controls.Context

/-- Mutation selectors exist only in this test executable, never in production context workers. -/
def main (args : List String) : IO Unit :=
  match args with
  | name :: paths =>
      Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.ContextProtocol.maxFrameBytes
        (Zcash.Runtime.ContextProtocol.processWith (Tests.Controls.Context.evaluate name)) paths
  | [] => Zcash.Runtime.FileWorker.mainBytesWith Zcash.Runtime.ContextProtocol.maxFrameBytes
    Zcash.Runtime.ContextProtocol.process []
