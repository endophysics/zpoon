module

public import Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Experimental.NU8.Coins.Exec
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.WireV7.DigestObservation
meta import Zcash.Runtime.Historical.Protocol

public section

namespace Zcash.Runtime.TypedCoinProbe
open Lean Zcash.Types Zcash.Network.Historical Zcash.Encoding.Fields
open Zcash.Experimental.NU8.Coins Zcash.Accounting.PoolEffects Zcash.Transaction.V7
open Zcash.Runtime.WireV7.Transport

open Zcash.Runtime.TypedCoinReport

private def parse (base : Consensus) (j : Json) : Except String Json := do
  let (id, p, q) ← TypedCoinInput.decodeRequest base j
  if TypedCoinInput.overLimit q then
    return Json.mkObj [("id",toJson id),("parent",renderParent q.parent),("error",.str "limit")]
  let (retained, result) := submit p q
  match result with
  | .error e => return Json.mkObj [("id",toJson id),("parent",renderParent retained),("error",toJson e.diagnostic)]
  | .ok q =>
    let out ← report id retained q
    if out.compress.utf8ByteSize > 16 * 1024 * 1024 then
      return Json.mkObj [("id",toJson id),("parent",renderParent retained),("error",.str "limit")]
    return out

def evaluate (base : Consensus) (j : Json) : Except String Json :=
  .ok ((parse base j).toOption.getD (Json.mkObj [("error",.str "transport")]))

def run : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Lean.Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  runBatch (evaluate base)

end Zcash.Runtime.TypedCoinProbe

def main : IO Unit := Zcash.Runtime.TypedCoinProbe.run
