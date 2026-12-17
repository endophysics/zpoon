module
import all Zcash.Runtime.Historical.Protocol

public import Zcash.Chain.Historical
public import Zcash.Runtime.Historical.Protocol

public section

namespace Zcash.Runtime.Historical

open Zcash.Chain.Historical
open Zcash.Validation.Historical
open Zcash.Runtime.Historical.Protocol

/-- Transport decoding and dispatch preserve worker reachability, including the
malformed-line branch. Runtime is the only layer that imports the protocol. -/
theorem processLine_preserves_workerReachable (worker : Worker) (line : String)
    (reachable : WorkerReachable worker) :
    WorkerReachable (processLine worker line).1 := by
  unfold processLine processLineWith
  split
  · exact reachable
  · rename_i request decoded
    cases request <;> change WorkerReachable _ <;>
      first
      | exact WorkerReachable.initialize _ _ _ _ reachable
      | exact WorkerReachable.prepare _ _ _ reachable
      | exact reachable
      | exact WorkerReachable.finalize _ _ reachable
      | exact WorkerReachable.snapshot _ reachable
      | exact WorkerReachable.close _ reachable

end Zcash.Runtime.Historical
