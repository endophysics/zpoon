module

public import Zcash.Runtime.WireV7.AuthorizationWire
public import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.WireV7.AuthorizationWire
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Experimental.NU8.Authorization.Shielded.Coverage

public section

namespace Zcash.Runtime.WireV7.AuthorizationProbe
open Lean Zcash.Network.Historical Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Runtime.WireV7.Transport Zcash.Runtime.WireV7.AuthorizationWire

/-- Read all input before writing any replies. `communicate` drains both worker
pipes concurrently, including when one large job precedes many smaller ones.
Timeout, process failure and malformed replies never mean invalid signatures. -/
private def exchange (native : String) (jobs : List Job) : IO (Except String (List Answer × List Json)) := do
  if jobs.isEmpty then return .ok ([], [])
  let lines := String.join (jobs.map fun j => (request j).compress ++ "\n")
  if lines.utf8ByteSize > 32 * 1024 * 1024 then return .error "limit"
  let supervisor := "import subprocess,sys\nr=subprocess.run([sys.argv[1]],input=sys.stdin.buffer.read(),capture_output=True,timeout=60)\nif r.returncode or r.stderr or len(r.stdout)>67108864: sys.exit(1)\nsys.stdout.buffer.write(r.stdout)"
  let result ← IO.Process.output {cmd := "python3", args := #["-I", "-S", "-c", supervisor, native]} (some lines)
  if result.exitCode != 0 || !result.stderr.isEmpty then return .error "provider"
  return (decode jobs result.stdout).mapError fun e =>
    if e == "representation" then e else "provider"

/-- No shared proposal cache: every request starts again at its supplied cut.
Only a checked successful result can expose conditional proposed effects. -/
def evaluate (base : Consensus) (native : String) (j : Json) : IO Json := do
  let .ok (id,p,q) := TypedCoinInput.decodeRequest base j | return Json.mkObj [("error",.str "transport")]
  let failed := fun (reason : String) (evidence : List Json) => Json.mkObj [
    ("id",.str id),("parent",TypedCoinReport.renderParent q.parent),
    ("error",.str reason),("native",toJson evidence)]
  if TypedCoinInput.overLimit q then return failed "limit" []
  let plan := prepare p q
  match plan with
  | .error e => return failed e []
  | .ok plan =>
    match ← exchange native plan.rows.flatten with
    | .error e => return failed e []
    | .ok (answers,evidence) =>
      match finish plan answers with
      | .error .association => return failed "provider" evidence
      | .error .invalid => return failed "invalid" evidence
      | .ok covered =>
        let .ok proposal := TypedCoinReport.report id q.parent covered.plan.proposal | return failed "report" []
        return Json.mkObj [("id",.str id),("scope",.str "v7-shielded-only"),
          ("proposal",proposal),("native",toJson evidence)]

def run (native : String) : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  let stdout ← IO.getStdout
  for line in (← inputBatch).splitOn "\n" do
    if line.isEmpty then continue
    let result ← evaluate base native (← IO.ofExcept (Json.parse line))
    stdout.putStr (result.compress ++ "\n")
    stdout.flush

end Zcash.Runtime.WireV7.AuthorizationProbe

def main (args : List String) : IO Unit := do
  let [worker] := args | throw (IO.userError "expected shielded-native executable")
  Zcash.Runtime.WireV7.AuthorizationProbe.run worker
