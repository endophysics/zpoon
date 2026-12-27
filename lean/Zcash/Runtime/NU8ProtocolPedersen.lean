module

public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
public import Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.SaplingTree

public section
namespace Zcash.Runtime.NU8ProtocolPedersen

open Lean Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
open Zcash.Runtime.Historical
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Pools.Sapling.NoteTree (nodeBytes)

/-- The output-only trace uses the native wire's request/result representation
but names the actual local source. No provider process is entered here. -/
def observe (trace : IO.Ref (Array Json)) : Observer IO := fun req answer => do
  let row := match SaplingTree.requestJson req, answer with
    | .ok request, .ok replies =>
      let replies := replies.toArray.map fun reply =>
        let owner := (SaplingTree.requestJson reply.echo).toOption.getD .null
        Json.mkObj [("request",owner), ("result",.str (encodeHex (nodeBytes reply.result)))]
      Json.mkObj [("source",.str "local-pedersen"),("request",request),("replies",.arr replies)]
    | .error e, _ | _, .error e =>
      Json.mkObj [("source",.str "local-pedersen"),("error",.str (reprStr e))]
  trace.modify (·.push row)

/-- Use the same historical local compression as the branch worker. Retain
its authorizer, whole-append comparisons and final inspection. -/
def historical (trace : Option (IO.Ref (Array Json)) := none)
    (b : Zcash.Chain.Historical.Branch.Backend BranchProbe.Transport) :
    Zcash.Chain.Historical.Branch.Backend BranchProbe.Transport :=
  {b with authorize := fun scope receipts => do
    let calls ← b.authorize scope receipts
    return {calls with sapling := sapling (fun req answer =>
      if let some trace := trace then liftM (observe trace req answer) else pure ())}}

end Zcash.Runtime.NU8ProtocolPedersen
