module

public import Zcash.Runtime.V7LegacyDriver
meta import Zcash.Runtime.V7LegacyDriver

public section

namespace Zcash.Runtime.V7LegacyProbe
open Lean Zcash.Network.Historical Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport

/-- `drive` feeds each actual answer back into its suspension. Only a complete
replay can publish a proposal. A rejected prefix is diagnostic data only. -/
def evaluate (backend : ScriptBackend.Backend) (base : Consensus) (request : Json) : IO Json := do
  let .ok (id, p, q) := TypedCoinInput.decodeRequest base request
    | return Json.mkObj [("error", .str "transport")]
  let common := [("id", toJson id), ("parent", TypedCoinReport.renderParent q.parent)]
  let refuse := fun e => Json.mkObj (("error", Json.str e) :: common)
  if TypedCoinInput.overLimit q then return refuse "limit"
  let out ← match (Authorization.submit p q).2 with
    | .error e => return refuse e
    | .ok out => pure out
  let some attempt ← collect backend id q.parameters.job out | return refuse "limit"
  let t : Transcript := ⟨binding p q, attempt.records⟩
  response id q.parent attempt (finish p q out t)

def run (native : String) : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Json.parse raw >>= (·.getObjVal? "consensus") >>= Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  let backend ← ScriptBackend.Backend.create native
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxBytes
  let stdout ← IO.getStdout
  try
    repeat
      match ← reader.readFrame with
      | .error e => throw (IO.userError e)
      | .ok none => break
      | .ok (some line) =>
        let .ok request := Json.parse line | throw (IO.userError "malformed legacy request")
        let result := (← evaluate backend base request).compress
        if result.utf8ByteSize > maxBytes then throw (IO.userError "legacy response limit")
        stdout.putStrLn result
        stdout.flush
  finally backend.stop

end Zcash.Runtime.V7LegacyProbe

def main (args : List String) : IO Unit := do
  let [native] := args | throw (IO.userError "expected historical-canopy-reference path")
  Zcash.Runtime.V7LegacyProbe.run native
