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

/-- Bound the request as it is assembled. The supervisor concurrently feeds the
worker and drains both pipes with cumulative limits; it publishes no partial
output on timeout, overflow, process failure or stderr. -/
private def exchange (native : String) (jobs : List Job) : IO (Except String (List Answer × List Json)) := do
  if jobs.isEmpty then return .ok ([], [])
  let mut parts := []
  let mut size := 0
  for job in jobs do
    let line := (request job).compress ++ "\n"
    size := size + line.utf8ByteSize
    if size > 32 * 1024 * 1024 then return .error "limit"
    parts := line :: parts
  let lines := String.join parts.reverse
  let supervisor := String.intercalate "\n" [
    "import os, selectors, signal, subprocess, sys, time",
    "data = sys.stdin.buffer.read()",
    "p = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)",
    "sel = selectors.DefaultSelector()",
    "out = bytearray()",
    "err = 0",
    "pos = 0",
    "deadline = time.monotonic() + 60",
    "ok = False",
    "try:",
    "    for pipe in (p.stdin, p.stdout, p.stderr):",
    "        os.set_blocking(pipe.fileno(), False)",
    "    sel.register(p.stdin, selectors.EVENT_WRITE)",
    "    sel.register(p.stdout, selectors.EVENT_READ)",
    "    sel.register(p.stderr, selectors.EVENT_READ)",
    "    while sel.get_map():",
    "        remaining = deadline - time.monotonic()",
    "        if remaining <= 0:",
    "            raise TimeoutError()",
    "        for key, _ in sel.select(remaining):",
    "            pipe = key.fileobj",
    "            if pipe is p.stdin:",
    "                if pos < len(data):",
    "                    pos += os.write(pipe.fileno(), memoryview(data)[pos:pos + 65536])",
    "                if pos == len(data):",
    "                    sel.unregister(pipe)",
    "                    pipe.close()",
    "            else:",
    "                chunk = os.read(pipe.fileno(), 65536)",
    "                if not chunk:",
    "                    sel.unregister(pipe)",
    "                    pipe.close()",
    "                elif pipe is p.stdout:",
    "                    if len(out) + len(chunk) > 67108864:",
    "                        raise ValueError('stdout limit')",
    "                    out.extend(chunk)",
    "                else:",
    "                    err += len(chunk)",
    "                    if err > 1048576:",
    "                        raise ValueError('stderr limit')",
    "    remaining = deadline - time.monotonic()",
    "    if remaining <= 0 or p.wait(timeout=remaining) != 0 or err:",
    "        raise ValueError('provider failure')",
    "    ok = True",
    "except (OSError, ValueError, TimeoutError, subprocess.TimeoutExpired):",
    "    pass",
    "finally:",
    "    sel.close()",
    "    if not ok:",
    "        try:",
    "            os.killpg(p.pid, signal.SIGKILL)",
    "        except ProcessLookupError:",
    "            pass",
    "        p.wait()",
    "if not ok:",
    "    sys.exit(1)",
    "sys.stdout.buffer.write(out)"]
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
