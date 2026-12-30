module

public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Runtime.WireV7.AuthorizationWire
public import Zcash.Runtime.NU8Framing

public section

namespace Zcash.Runtime.NU8MixedShieldedWire
open Lean Zcash.Types Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Runtime.WireV7.Transport

/-- Transport representation bounds, not consensus rules. Production callers
use `productionLimits`; smaller values are useful to bounded test providers. -/
structure Limits where
  requestBytes : Nat := 32 * 1024 * 1024
  outputBytes : Nat := 64 * 1024 * 1024
  stderrBytes : Nat := 1024 * 1024
  deadlineMs : Nat := 60000
  itemBound : Nat := 65536

def productionLimits : Limits := {}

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

/-- Derive the largest checked vector from the original job. Keep the payload
lazy so a rejected cardinality never allocates the corresponding JSON. -/
structure Schema where
  items : Nat
  payload : Unit → Except String Json

def Schema.request (bound : Nat) (s : Schema) : Except String Json :=
  if s.items ≥ bound then .error "unsupported" else s.payload ()

private def sapling (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String Schema := do
  let v := Zcash.Validation.Historical.SaplingAuthorization.componentOf r.view
  let some (balance, _) := v.balance | throw "balance"
  let some binding := v.bindingSig | throw "binding"
  return ⟨max v.spends.length v.outputs.length, fun _ => do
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
      ("revision", .str "Sapling"), ("bundle", body)]⟩

private def action (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) (ironwood : Bool) : Except String Schema := do
  let pool := if ironwood then Zcash.Validation.Historical.ActionAuthorization.Pool.ironwood
    else Zcash.Validation.Historical.ActionAuthorization.Pool.orchard
  let some component := r.view.region pool | throw "pool"
  let some tail := component.tail | throw "tail"
  return ⟨component.actions.length, fun _ => do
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
      ("revision", .str "PostNu6_3"), ("bundle", body)]⟩

def schema (p : Zcash.Experimental.NU8.Policy.Prepared) : Job → Except String Schema
  | .old r .sapling => sapling p r
  | .old r .orchard => action p r false
  | .old r .ironwood => action p r true
  | .modern j =>
    let count := match j.bundle with
      | .sapling s => max s.spends.length s.outputs.length
      | .protocol a => a.actions.length
    .ok ⟨count, fun _ => .ok (Zcash.Runtime.WireV7.AuthorizationWire.request j)⟩

def requestJob (limits : Limits) (p : Zcash.Experimental.NU8.Policy.Prepared) (j : Job) : Except String Json :=
  (schema p j).bind (Schema.request limits.itemBound)

def requests (p : Zcash.Experimental.NU8.Policy.Prepared) (r : OldRow) : Except String (List Json) :=
  r.pools.mapM fun pool => requestJob productionLimits p (.old r pool)

/-- Only the process may decide this phase. Even a foreign echo from an
earlier line is unobservable if the process exits unsuccessfully. -/
abbrev Packet := Except String String

def process (limits : Limits) (native input : String) : IO Packet := do
  let args := #["-I", "-S", "-B", "tools/nu8_transport_exchange.py", "--limits",
    toString limits.deadlineMs, toString limits.outputBytes, toString limits.stderrBytes, native]
  let result ← (IO.Process.output {cmd := "python3", args} (some input)).toBaseIO
  let .ok response := result | return .error "capability"
  if response.exitCode != 0 || !response.stderr.isEmpty then
    return .error (match response.exitCode.toNat with
      | 11 => "capability" | 12 => "timeout" | 14 => "limit" | _ => "provider")
  -- Apply the same cap to the UTF-8 bytes retained by Lean after decoding.
  if response.stdout.utf8ByteSize > limits.outputBytes then return .error "limit"
  return .ok response.stdout

structure Frames where
  result : Except String (List Json)
  rows : List Json

/-- One complete byte stream, one cardinality check, then line/echo checks
in source order. The diagnostic rows are recorded even on framing failure. -/
def frames (jobs : List Json) : Packet → Frames
  | .error e => ⟨.error e, []⟩
  | .ok stdout =>
    if jobs.isEmpty then ⟨.ok [], []⟩ else
    let lines := stdout.splitOn "\n"
    let replies := (jobs.zip lines).map fun (job, line) => (job, line, (Json.parse line).toOption.getD (.str line))
    let check : Except String (List Json) := do
      if lines.getLast? != some "" || lines.length != jobs.length + 1 then throw "cardinality"
      for (job,line,reply) in replies do
        if line != reply.compress then throw "malformed"
        if (← reply.getObjVal? "request") != job then throw "foreign"
      return replies.map (·.2.2)
    ⟨check, replies.map fun (request, _, reply) => Json.mkObj [("request",request),("response",reply)]⟩

def exchange (limits : Limits) (native : String) (jobs : List Json) : IO Packet := do
  if jobs.isEmpty then return .ok ""
  let .ready input := NU8Framing.pack limits.requestBytes 0 [] jobs
    | return .error "limit"
  process limits native input

def collectWithTrace (limits : Limits) (native : String) (jobs : List Json) (trace : IO.Ref (List Json)) :
    IO (Except String (List Json)) := do
  let result := frames jobs (← exchange limits native jobs)
  unless result.rows.isEmpty do trace.set result.rows
  return result.result

def collect (native : String) (jobs : List Json) : IO (Except String (List Json)) := do
  let trace ← IO.mkRef []
  collectWithTrace productionLimits native jobs trace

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

private def decodeFailure (j : Json) (failure : Json) : Except String α := do
  exactSize j 2
  let request ← j.getObjVal? "request"
  let category ← Zcash.Runtime.WireV7.AuthorizationWire.refusal request failure
  throw category

private def decodeCalls (payload : Json) : Except String Evidence := do
  return .mk (← readWord (← payload.getObjVal? "derived"))
    (← (← (← payload.getObjVal? "calls").getArr?).toList.mapM receipt)

def decodeEvidence (j : Json) : Except String Evidence := do
  if let .ok failure := j.getObjVal? "failure" then
    decodeFailure j failure
  else
    exactSize j 3
    decodeCalls j

/-- Kept separate from the complete decoder: a residual reply has no
per-Action receipt and cannot satisfy an ordinary verification request. -/
def decodeResidual (j : Json) : Except String Evidence := do
  if let .ok failure := j.getObjVal? "failure" then
    decodeFailure j failure
  else
    exactSize j 2
    let payload ← j.getObjVal? "residual"
    exactSize payload 2
    let e ← decodeCalls payload
    match e.receipts with
    | [proof,binding] =>
      if proof.call.role == .aggregateProof && binding.call.role == .binding then pure e
      else throw "residual roles"
    | _ => throw "residual cardinality"

def encode (limits : Limits) (p : Plan) : Except String (List Json) :=
  ((jobs p).mapM (requestJob limits p.prepared)).mapError
    fun e => if e == "unsupported" then "unsupported" else "provider"

/-- Evidence is decoded only after every line has passed association.
Even successful decoding is not authorization. -/
def evidence (replies : Except String (List Json)) : Except String (List Evidence) := do
  let responses ← replies.mapError fun e =>
    if e == "limit" || e == "timeout" || e == "capability" || e == "foreign" then e else "provider"
  (responses.mapM decodeEvidence).mapError fun e =>
    if e == "invalid" || e == "unsupported" || e == "operational" then e else "provider"

/-- Collect all old and V7 jobs in source order. -/
def runWithTrace (limits : Limits) (native : String) (p : Plan) (trace : IO.Ref (List Json)) :
    IO (Except String (List Evidence × List Json)) := do
  match encode limits p with
  | .error e => return .error e
  | .ok requests =>
    let responses ← collectWithTrace limits native requests trace
    match evidence responses with
    | .error e => return .error e
    | .ok es => return .ok (es, ← trace.get)

def run (native : String) (p : Plan) : IO (Except String (List Evidence × List Json)) := do
  let trace ← IO.mkRef []
  runWithTrace productionLimits native p trace

end Zcash.Runtime.NU8MixedShieldedWire
