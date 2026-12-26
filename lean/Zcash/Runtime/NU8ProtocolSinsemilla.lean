module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
public import Zcash.Runtime.Historical.BranchRuntime

public section
namespace Zcash.Runtime.NU8ProtocolSinsemilla

open Lean Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
open Zcash.Runtime.Historical
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Pools.Orchard.NoteTree (nodeBytes)

/-- Use the same portable request and result representation as the native
trace. Tag the actual local call, including an independently checkable reply
in its original round. The sink cannot change either value. -/
def observe (trace : IO.Ref (Array Json)) : ActionObserver IO := fun req answer => do
  let row := match NoteTree.requestJson req, answer with
    | .ok request, .ok replies =>
      let replies := replies.toArray.map fun reply =>
        let owner := (NoteTree.requestJson reply.echo).toOption.getD .null
        Json.mkObj [("request",owner), ("result",(reply.result.map (.str ∘ encodeHex ∘ nodeBytes)).getD .null)]
      Json.mkObj [("source",.str "local-sinsemilla"),("request",request),("replies",.arr replies)]
    | .error e, _ | _, .error e =>
      Json.mkObj [("source",.str "local-sinsemilla"),("error",.str (reprStr e))]
  trace.modify (·.push row)

/-- Only the historical exchange changes; live jobs and the original native
appends retained for comparison are not re-created or skipped. -/
def historical (memo : IO.Ref Memo) (trace : Option (IO.Ref (Array Json)) := none) :
    Zcash.Chain.Historical.Branch.Backend Zcash.Runtime.Historical.BranchProbe.Transport →
    Zcash.Chain.Historical.Branch.Backend Zcash.Runtime.Historical.BranchProbe.Transport :=
  fun b => withHistoricalExchange (m := BranchProbe.Transport) b (fun req => do
    let reply ← liftM (m := BaseIO) (memo.modifyGet (·.exchange req))
    if let some trace := trace then liftM (observe trace req reply)
    return reply)

end Zcash.Runtime.NU8ProtocolSinsemilla
