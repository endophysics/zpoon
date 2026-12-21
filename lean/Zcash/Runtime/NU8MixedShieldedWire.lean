module

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Runtime.WireV7.AuthorizationWire

public section

namespace Zcash.Runtime.NU8MixedShieldedWire
open Lean Zcash.Types Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Runtime.WireV7.Transport

private def hex (b : ByteArray) : Json := .str (encodeHex b)
private def word (x : Hash32) : Json := hex x.toWireBytes
private def signed (message : ByteArray) (signature : ByteArray) : Json :=
  Json.mkObj [("message", hex message), ("signature", hex signature)]

/-- Requests retain the original bytes and the complete resolved spent vector
in their echoed scope. The native worker's success is not a checked receipt. -/
def scope (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Json :=
  Json.mkObj [
    ("cut", Zcash.Runtime.TypedCoinReport.renderCut p.request.parent.economics.cut),
    ("job", toJson p.request.parameters.job),
    ("fingerprint", word p.block.fingerprint),
    ("header", word p.block.headerId),
    ("ordinal", toJson r.ordinal),
    ("source", hex (r.view.span.extract r.view.bytes)),
    ("start", toJson r.view.span.start), ("stop", toJson r.view.span.stop),
    ("previous", toJson (r.previousOutputs.map fun o =>
      Json.mkObj [("value", toJson o.value), ("scriptPubKey", hex o.scriptPubKey)]))]

private def sapling (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String Json := do
  let v := Zcash.Validation.Historical.SaplingAuthorization.componentOf r.view
  let some (balance, _) := v.balance | throw "balance"
  let some binding := v.bindingSig | throw "binding"
  if v.spends.length ≥ 65536 ∨ v.outputs.length ≥ 65536 then throw "unsupported"
  if v.spends.length ≠ v.spendProofs.length ∨ v.spends.length ≠ v.spendAuthSigs.length ∨
      v.outputs.length ≠ v.outputProofs.length then throw "cardinality"
  let raw := r.view.bytes
  let spends := (v.spends.zip (v.spendProofs.zip v.spendAuthSigs)).map fun (s, proof, signature) =>
    Json.mkObj [("cv", word s.cv), ("nf", word s.nullifier), ("rk", word s.rk),
      ("proof", hex (proof.extract raw)), ("auth", signed r.message.val (signature.extract raw))]
  let outputs := (v.outputs.zip v.outputProofs).map fun (o, proof) =>
    Json.mkObj [("cv", word o.cv), ("cmu", word o.cmu), ("epk", word o.ephemeralKey),
      ("proof", hex (proof.extract raw))]
  let body := Json.mkObj [("balance", toJson balance),
    ("anchor", optional (fun a => word a.1) v.anchor),
    ("spends", toJson spends), ("outputs", toJson outputs),
    ("binding", signed r.message.val (binding.extract raw))]
  return Json.mkObj [("scope", scope p r), ("pool", .str "sapling"),
    ("revision", .str "Sapling"), ("bundle", body)]

private def action (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) (ironwood : Bool) : Except String Json := do
  let pool := if ironwood then Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
    else Zcash.Validation.Historical.ActionAuthorization.Pool.orchard
  let some component := r.view.region pool | throw "pool"
  let some tail := component.tail | throw "tail"
  if component.actions.length ≥ 65536 then throw "unsupported"
  if component.actions.length ≠ tail.actionSigs.length then throw "cardinality"
  let raw := r.view.bytes
  let actions := (component.actions.zip tail.actionSigs).map fun (a, signature) =>
    Json.mkObj [("cv", word a.cv), ("nf", word a.nullifier), ("rk", word a.rk),
      ("cmx", word a.cmx), ("epk", word a.ephemeralKey),
      ("auth", signed r.message.val (signature.extract raw))]
  let body := Json.mkObj [("balance", toJson tail.balance), ("anchor", word tail.anchor),
    ("flags", toJson tail.flags.toNat), ("actions", toJson actions),
    ("proof", hex (tail.proof.extract raw)),
    ("binding", signed r.message.val (tail.bindingSig.extract raw))]
  return Json.mkObj [("scope", scope p r), ("pool", .str (if ironwood then "ironwood" else "orchard")),
    ("revision", .str "PostNu6_3"), ("bundle", body)]

def requests (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String (List Json) :=
  r.pools.mapM fun pool => match pool with
    | .sapling => sapling p r
    | .orchard => action p r false
    | .ironwood => action p r true

/-- Bounded JSONL exchange. Echoes associate observations with exact requests;
they do not by themselves establish the correctness of native verification. -/
def collect (native : String) (jobs : List Json) : IO (Except String (List Json)) := do
  if jobs.isEmpty then return .ok []
  let input := String.join (jobs.map fun j => j.compress ++ "\n")
  if input.utf8ByteSize > 32 * 1024 * 1024 then return .error "limit"
  let supervisor := String.intercalate "\n" [
    "import os, selectors, signal, subprocess, sys, time",
    "data = sys.stdin.buffer.read()",
    "p = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)",
    "sel = selectors.DefaultSelector(); out = bytearray(); err = 0; pos = 0",
    "deadline = time.monotonic() + 60; ok = False",
    "try:",
    "    for pipe in (p.stdin, p.stdout, p.stderr): os.set_blocking(pipe.fileno(), False)",
    "    sel.register(p.stdin, selectors.EVENT_WRITE)",
    "    sel.register(p.stdout, selectors.EVENT_READ); sel.register(p.stderr, selectors.EVENT_READ)",
    "    while sel.get_map():",
    "        remaining = deadline - time.monotonic()",
    "        if remaining <= 0: raise TimeoutError()",
    "        for key, _ in sel.select(remaining):",
    "            pipe = key.fileobj",
    "            if pipe is p.stdin:",
    "                if pos < len(data): pos += os.write(pipe.fileno(), memoryview(data)[pos:pos+65536])",
    "                if pos == len(data): sel.unregister(pipe); pipe.close()",
    "            else:",
    "                chunk = os.read(pipe.fileno(), 65536)",
    "                if not chunk: sel.unregister(pipe); pipe.close()",
    "                elif pipe is p.stdout:",
    "                    if len(out) + len(chunk) > 67108864: raise ValueError('stdout limit')",
    "                    out.extend(chunk)",
    "                else:",
    "                    err += len(chunk)",
    "                    if err > 1048576: raise ValueError('stderr limit')",
    "    remaining = deadline - time.monotonic()",
    "    if remaining <= 0 or p.wait(timeout=remaining) != 0 or err: raise ValueError('provider failure')",
    "    ok = True",
    "except (OSError, ValueError, TimeoutError, subprocess.TimeoutExpired): pass",
    "finally:",
    "    sel.close()",
    "    if not ok:",
    "        try: os.killpg(p.pid, signal.SIGKILL)",
    "        except ProcessLookupError: pass",
    "        p.wait()",
    "if not ok: sys.exit(1)",
    "sys.stdout.buffer.write(out)"]
  let response ← IO.Process.output {cmd := "python3", args := #["-I", "-S", "-c", supervisor, native]} (some input)
  if response.exitCode != 0 || !response.stderr.isEmpty then return .error "provider"
  return do
    let lines := response.stdout.splitOn "\n"
    if lines.getLast? != some "" || lines.length != jobs.length + 1 then throw "cardinality"
    let mut replies := []
    for job in jobs, line in lines do
      let reply ← Json.parse line
      if line != reply.compress || (← reply.getObjVal? "request") != job then throw "association"
      replies := reply :: replies
    return replies.reverse

private def requestJob (p : Zcash.Experimental.NU8.Policy.Prepared) : Job → Except String Json
  | .old r .sapling => sapling p r
  | .old r .orchard => action p r false
  | .old r .ironwood => action p r true
  | .modern j => .ok (Zcash.Runtime.WireV7.AuthorizationWire.request j)

private def readWord (j : Json) : Except String Hash32 := do
  let some w := Hash32.ofWireBytes (← decodeHex j) | throw "word"
  return w

private def exactSize (j : Json) (n : Nat) : Except String Unit := do
  if (← j.getObj?).size != n then throw "object"

private def role (r : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Role := do
  let i ← r.getObjVal? "index"
  match ← (← r.getObjVal? "role").getStr? with
  | "spendProof" => return .spendProof (← i.getNat?)
  | "outputProof" => return .outputProof (← i.getNat?)
  | "spendSignature" => return .spendSignature (← i.getNat?)
  | "actionSignature" => return .actionSignature (← i.getNat?)
  | "aggregateProof" => if i.isNull then return .aggregateProof else throw "index"
  | "binding" => if i.isNull then return .binding else throw "index"
  | _ => throw "role"

private def args (j : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Arguments := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "proof" =>
    exactSize j 3
    let rows ← (← (← j.getObjVal? "instances").getArr?).toList.mapM fun row => do
      (← row.getArr?).toList.mapM readWord
    return .proof rows (← decodeHex (← j.getObjVal? "proof"))
  | "signature" =>
    exactSize j 4
    let msg ← decodeHex (← j.getObjVal? "message")
    if h : msg.size = 32 then
      return .signature (← readWord (← j.getObjVal? "key")) ⟨msg,h⟩ (← decodeHex (← j.getObjVal? "signature"))
    else throw "message"
  | _ => throw "kind"

private def receipt (j : Json) : Except String Zcash.Experimental.NU8.Authorization.Shielded.Receipt := do
  exactSize j 4
  return ⟨⟨← role j, ← args (← j.getObjVal? "args")⟩, ← (← j.getObjVal? "accepted").getBool?⟩

def decodeEvidence (j : Json) : Except String Evidence := do
  if let .ok rejected := j.getObjVal? "rejected" then
    exactSize j 2
    if (← rejected.getStr?).isEmpty then throw "provider"
    throw "invalid"
  exactSize j 3
  return ⟨← readWord (← j.getObjVal? "derived"),
    ← (← (← j.getObjVal? "calls").getArr?).toList.mapM receipt⟩

/-- Collect all old and V7 jobs in source order. The caller must pass the
decoded evidence to the mixed finisher; collection is not authorization. -/
def run (native : String) (p : Plan) : IO (Except String (List Evidence × List Json)) := do
  let requests ← match (jobs p).mapM (requestJob p.prepared) with
    | .error e => return .error (if e == "unsupported" then "unsupported" else "provider")
    | .ok requests => pure requests
  let .ok responses ← collect native requests | return .error "provider"
  let es ← match responses.mapM decodeEvidence with
    | .error e => return .error (if e == "invalid" then "invalid" else "provider")
    | .ok es => pure es
  let records := (requests.zip responses).map fun (request, response) =>
    Json.mkObj [("request", request), ("response", response)]
  return .ok (es, records)

end Zcash.Runtime.NU8MixedShieldedWire
