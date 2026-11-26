import Zcash.Chain.Historical
import Zcash.Runtime.Historical.Protocol

namespace Zcash.Runtime.Historical

open Zcash.Chain.Historical
open Zcash.Validation.Historical
open Zcash.Runtime.Historical.Protocol

private theorem dispatchedWorker {α : Type} (action : Worker × WorkerResponse)
    (snapshot : State → α) (other : WorkerResponse → α) :
    (let (next, response) := action
      match response with
      | .snapshotBegin state => (next, snapshot state)
      | response => (next, other response)).1 = action.1 := by
  cases action with
  | mk next response =>
    cases response <;> rfl

/-- Transport decoding and dispatch preserve worker reachability, including the
malformed-line branch. Runtime is the only layer that imports the protocol. -/
theorem processLine_preserves_workerReachable (worker : Worker) (line : String)
    (reachable : WorkerReachable worker) :
    WorkerReachable (processLine worker line).1 := by
  unfold processLine
  split
  · exact reachable
  · rename_i request decoded
    cases request <;> dsimp only <;>
      erw [dispatchedWorker] <;>
      first
      | exact WorkerReachable.initialize _ _ _ _ reachable
      | exact WorkerReachable.prepare _ _ _ reachable
      | exact WorkerReachable.finalize _ _ reachable
      | exact WorkerReachable.snapshot _ reachable
      | exact WorkerReachable.close _ reachable

end Zcash.Runtime.Historical
