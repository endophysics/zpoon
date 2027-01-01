module

public import Zcash.Experimental.NU8.Authorization.PQ.Coverage
public import Zcash.Experimental.NU8.Authorization.PQ.Concrete
public import Zcash.Runtime.TypedCoinInput
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.NU8Framing
import Zcash.Primitives.Sha256.Exec
meta import Zcash.Experimental.NU8.Authorization.PQ.Coverage
meta import Zcash.Runtime.TypedCoinInput
meta import Zcash.Runtime.TypedCoinReport
meta import Zcash.Runtime.Historical.Frames

public section

namespace Zcash.Runtime.V7PQ
open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Runtime.WireV7.Transport

inductive VerifyMode where
  | native
  | localBonsai (identity : Build)
  | local (identity : Build)

structure Backend where
  native : String
  build : Build
  lockFile : String
  trace : Bool
  mode : VerifyMode := .native

/-- In hybrid mode the identity also binds the independent SHA provider.
The full local mode binds only the executable running both operations. -/
def Backend.identity (b : Backend) : Build :=
  match b.mode with
  | .native => b.build
  | .localBonsai identity | .local identity => identity

def VerifyMode.localHash : VerifyMode → Bool
  | .local _ => true
  | _ => false

/-- Bind the executable containing the local verifier and the independently
selected native SHA provider into a composite identity. -/
def localMode (binarySha256 lockSha256 : String) : IO VerifyMode := do
  let app ← IO.appPath
  let result ← IO.Process.output {cmd := "python3", args := #["-I", "-S", "-c",
    "import hashlib,sys; print(hashlib.file_digest(open(sys.argv[1],'rb'),'sha256').hexdigest())", app.toString]}
  unless result.exitCode == 0 && result.stderr.isEmpty do
    throw (IO.userError "local Bonsai executable identity unavailable")
  let digest := result.stdout.trimAscii.toString
  unless digest.length == 64 do throw (IO.userError "invalid local Bonsai executable identity")
  return .localBonsai ⟨"lean-bonsai-v1:" ++ digest,
    "native-sha256:" ++ binarySha256 ++ ":" ++ lockSha256⟩

/-- Identify the actual worker without launching a separate SHA process. -/
def fullLocalMode : IO VerifyMode := do
  let bytes ← IO.FS.readBinFile (← IO.appPath)
  let digest := encodeHex (Zcash.Primitives.Sha256.hash bytes).val
  return .local ⟨"lean-bonsai-v1:" ++ digest, "lean-sha256:" ++ digest⟩

abbrev Driver := ExceptT String IO

def maxBytes : Nat := 0

private def hex (b : ByteArray) : Json := .str (encodeHex b)

private def point (c : Coins.Coin) : Except String Json := do
  let .pq o := c.payload | throw "association"
  return Json.mkObj [("hash", hex c.point.hash.toWireBytes), ("index", dec c.point.index.toNat),
    ("kind", .str "pq"), ("value", signed o.value), ("created", dec c.created),
    ("coinbase", toJson c.coinbase), ("version", signed c.version), ("creator", optional dec c.creator),
    ("format", dec o.format.toNat), ("scheme", dec o.scheme.toNat), ("commitment", hex o.commitment.toWireBytes)]

private def location (site : VM.Site) : List (String × Json) :=
  [("pc", toJson site.pc), ("opcode", toJson site.opcode), ("ordinal", toJson site.ordinal)]

/-- The selected coin, the original cursor (including its complete backing
buffer), body, message and signing domain are never supplied independently. -/
def binding (id : String) (h : Header) (site : VM.Site) : Except String Json := do
  let s := h.session.scope
  let i := h.input
  let some (j, source) := s.sources[i.occurrence]? | throw "association"
  unless j == i.occurrence do throw "association"
  let original := Json.mkObj [("bytes", hex source.bytes), ("start", dec source.position), ("limit", dec source.limit)]
  return Json.mkObj (location site ++ [("id", .str id), ("job", dec s.job), ("epoch", dec s.epoch),
    ("cut", TypedCoinReport.renderCut s.cut), ("occurrence", toJson j), ("source", original),
    ("kind", .str "pq"), ("index", toJson i.index), ("span", span i.span), ("coin", ← point i.coin),
    ("body", hex h.body), ("lockTime", toJson i.lockTime), ("sequence", toJson i.sequence),
    ("sighashVariant", toJson (0 : Nat)), ("revision", .str h.implementation),
    ("parameterHash", .str h.parameters), ("binarySha256", .str h.session.build.binarySha256),
    ("lockSha256", .str h.session.build.lockSha256)])

def hashRequest (bound : Json) (double : Bool) (input : ByteArray) : Json :=
  Json.mkObj [("binding", bound), ("operation", .str (if double then "hash256" else "sha256")),
    ("input", hex input)]

def verifyRequest (bound : Json) (h : Header) (key signature : ByteArray) : Json :=
  Json.mkObj [("binding", bound), ("operation", .str "verify"), ("key", hex key),
    ("signature", hex signature), ("message", hex h.input.message.val), ("context", hex h.ctx)]

def replyCapacity (request : Json) : Nat := NU8Framing.extent request + 128

/-- A fresh bounded child per reached operation. No successful partial frame,
extra result, duplicate field, contradictory status, timeout or failing exit
can select a VM continuation. A missing provider is distinct from rejection.
Only qualification requests the exact consumed request/reply on stderr. -/
private def supervisor : String := include_str "../../../tools/nu8_transport_exchange.py"

private def exchange (backend : Backend) (request : Json) (field : String) : Driver Json := do
  let opened : Except IO.Error (Except String String) ← liftM <| (IO.FS.withTempFile fun file input =>
    IO.FS.withTempFile fun _ output => do
      file.putStr (NU8Framing.line request)
      file.flush
      -- Exact full-request echo, one boolean or one 32-byte result, and LF.
      let bound := replyCapacity request
      match ← NU8Framing.supervise #["-I","-S","-c",supervisor,
          "--pq-spool",toString bound,input.toString,output.toString,
          backend.native,backend.build.binarySha256,backend.build.lockSha256,backend.lockFile] with
      | .error e => return (Except.error e : Except String String)
      | .ok () => return Except.ok (← IO.FS.readFile output)).toBaseIO
  let .ok packet := opened | throw "limit"
  let data ← ExceptT.mk (pure packet)
  let .ok reply := Json.parse data | throw "malformed"
  let .ok value := reply.getObjVal? field | throw "malformed"
  unless reply == Json.mkObj [("request", request), (field, value)] do throw "association"
  if backend.trace then (← IO.getStderr).putStr data
  return value

def receipt (h : Header) (e : VM.Event) : Receipt := ⟨h, e⟩

def localDigest (double : Bool) (input : ByteArray) : Zcash.Primitives.Sha256.Digest :=
  if double then Zcash.Primitives.Sha256.double input else Zcash.Primitives.Sha256.hash input

def hashEffect (backend : Backend) (id : String) (h : Header)
    (site : VM.Site) (double : Bool) (input : ByteArray) : Driver ByteArray := do
  if backend.mode.localHash then return (localDigest double input).val
  let .ok bound := binding id h site | throw "association"
  let .ok output := decodeHex (← exchange backend (hashRequest bound double input) "output")
    | throw "malformed"
  unless output.size == 32 do throw "malformed"
  return output

def verifyEffect (backend : Backend) (id : String) (h : Header)
    (site : VM.Site) (key signature : ByteArray) : Driver Bool := do
  match backend.mode with
  | .native =>
    let .ok bound := binding id h site | throw "association"
    let request := verifyRequest bound h key signature
    let .ok accepted := (← exchange backend request "accepted").getBool? | throw "malformed"
    return accepted
  | .localBonsai _ =>
    let .ok _ := binding id h site | throw "association"
    return Bonsai.verify Bonsai.concrete key h.input.message.val h.ctx signature
  | .local _ =>
    return Bonsai.verify Bonsai.concrete key h.input.message.val h.ctx signature

/-- The only recursion past a verification site is via its actual reply. In
particular an empty signature and a budget refusal never reach `exchange`. -/
def drive (backend : Backend) (id : String) (h : Header) (plan : VM.Plan)
    (calls : Array Receipt := #[]) : Driver (List Receipt × Except VM.Failure Nat) := do
  unless h.session.build == backend.identity do throw "identity"
  match plan with
  | .done result => return (calls.toList, result)
  | .hash site double input resume =>
    let output ← hashEffect backend id h site double input
    drive backend id h (resume output) (calls.push (receipt h (.hash site double input output)))
  | .verify site key signature resume =>
    let accepted ← verifyEffect backend id h site key signature
    drive backend id h (resume accepted) (calls.push (receipt h (.verify site key signature accepted)))

private def eventJson : VM.Event → Json
  | .verify site key signature accepted => Json.mkObj (location site ++ [("operation", .str "verify"),
      ("key", hex key), ("signature", hex signature), ("accepted", toJson accepted)])
  | .hash site double input output => Json.mkObj (location site ++ [
      ("operation", .str (if double then "hash256" else "sha256")), ("input", hex input), ("output", hex output)])

/-- A diagnostic replay uses the same step and dispatch functions and the
already consumed replies. It must agree with the checked execution result. -/
private structure Diagnosis where
  reason : VM.Failure
  phase : String
  pc : Option Nat := none

private def reasonName : VM.Failure → String
  | .scriptSize => "scriptSize" | .malformed => "malformed"
  | .pushCount => "pushCount" | .pushOnly => "pushOnly" | .minimal => "minimal"
  | .argumentSize => "argumentSize" | .bodySize => "bodySize" | .commitment => "commitment"
  | .elementSize => "elementSize" | .opCount => "opCount" | .disabled => "disabled"
  | .invalid => "invalid" | .stackSize => "stackSize" | .stackBytes => "stackBytes"
  | .underflow => "underflow" | .numeric => "numeric" | .conditional => "conditional"
  | .verify => "verify" | .returned => "returned" | .lockTime => "lockTime"
  | .falseTop => "falseTop" | .keySize => "keySize" | .signatureSize => "signatureSize"
  | .budget => "budget"

private def Diagnosis.json (d : Diagnosis) : Json :=
  Json.mkObj [("phase", .str d.phase), ("reason", .str (reasonName d.reason)),
    ("pc", optional toJson d.pc)]

private def diagnoseLoop (ctx : VM.Context) (limit : Nat) (body : ByteArray)
    (fuel count : Nat) (s : VM.State) (events : List VM.Event) : Option (Diagnosis × List VM.Event) := do
  if s.pc == body.size then
    match VM.finish count s with
    | .done (.error e) => some (⟨e, "final", none⟩, events)
    | _ => none
  else match fuel with
  | 0 => some (⟨.malformed, "framing", none⟩, events)
  | fuel + 1 =>
    match Zcash.Pools.Transparent.Script.step body s.pc with
    | none => some (⟨.malformed, "framing", none⟩, events)
    | some ins =>
      let step := VM.advance ctx body s ins
      let dispatched := VM.dispatch (fun _ _ => .done (.ok 0)) limit count ins.start ins.opcode step
      let next (n : Nat) (state : VM.State) (tail : List VM.Event) :=
        diagnoseLoop ctx limit body fuel n state tail
      match dispatched with
      | .done (.error e) => some (⟨e, "instruction", some ins.start⟩, events)
      | .done (.ok _) =>
        match step with
        | .done (.ok state) => next count state events
        | .check _ sig resume =>
          if !sig.isEmpty then none else
          match resume false with
          | .ok state => next count state events
          | .error _ => none
        | _ => none
      | .hash _ _ _ _ =>
        match step, events with
        | .hash _ _ resume, .hash _ _ _ output :: tail =>
          let state := resume output
          match VM.stackFailure state with
          | some e => some (⟨e, "instruction", some ins.start⟩, tail)
          | none => next count state tail
        | _, _ => none
      | .verify _ _ _ _ =>
        match step, events with
        | .check _ _ resume, .verify _ _ _ accepted :: tail =>
          if !accepted then some (⟨.verify, "instruction", some ins.start⟩, tail)
          else match resume true with
            | .error e => some (⟨e, "instruction", some ins.start⟩, tail)
            | .ok state =>
              match VM.stackFailure state with
              | some e => some (⟨e, "instruction", some ins.start⟩, tail)
              | none => next (count + 1) state tail
        | _, _ => none

private def diagnose (job : Job) (opened : VM.Input) (events : List VM.Event)
    (reason : VM.Failure) : Option Diagnosis := do
  match VM.replay (program job opened) events with
  | some (.error actual) => guard (actual == reason)
  | _ => none
  let body := opened.body.data
  let initial : VM.State := { stack := (opened.arguments.map VM.Push.data).reverse }
  let result : Option (Diagnosis × List VM.Event) :=
    if body.size > 10000 then some (⟨.bodySize, "initial", none⟩, events)
    else match VM.stackFailure initial with
      | some e => some (⟨e, "initial", none⟩, events)
      | none => diagnoseLoop ⟨job.lockTime, job.sequence⟩ (VM.budget job.span.length) body body.size 0 initial events
  let (d, remaining) ← result
  guard (d.reason == reason && remaining.isEmpty)
  return d

def render (r : Record) (failure : Option Json) : Json :=
  let i := r.input
  let resource := r.resource
  Json.mkObj [("occurrence", toJson i.occurrence), ("index", toJson i.index), ("script", hex i.script),
    ("body", optional hex r.body), ("start", toJson i.span.start), ("stop", toJson i.span.stop),
    ("lockTime", toJson i.lockTime), ("sequence", toJson i.sequence), ("message", hex i.message.val),
    ("commitment", hex i.commitment), ("budget", toJson resource.budget), ("static", toJson resource.opcodes),
    ("sigops", toJson resource.sigops), ("dynamic", toJson resource.dynamic),
    ("outcome", .str (if failure.isNone then "ok" else "rejected")),
    ("failure", optional id failure),
    ("events", .arr (r.events.toArray.map eventJson))]

structure Attempt where
  records : List Record
  observations : Array Json
  failure : Option (Nat × Nat × VM.Failure)

def collect (backend : Backend) (id : String) (s : Session) (out : Coins.Proposal) : Driver Attempt := do
  let mut records := #[]
  let mut observations := #[]
  let mut size := 0
  let mut failure := none
  for input in jobs out do
    let (body, calls, result, detail) ← match VM.parse input.script input.commitment with
      | .error e =>
        let phase := if e == .commitment then "commitment" else "parse"
        pure (none, [], Except.error e, some (Diagnosis.json ⟨e, phase, none⟩))
      | .ok opened => do
        let body := opened.body.data
        let (calls, result) ← drive backend id (header s input body) (program input opened)
        let detail ← match result with
          | .ok _ => pure none
          | .error e =>
            let some d := diagnose input opened (calls.map Receipt.event) e | throw "driver"
            pure (some d.json)
        pure (some body, calls, result, detail)
    let r : Record := ⟨input, body, calls⟩
    let observation := render r detail
    let some next := NU8Framing.retain maxBytes size observation | throw "limit"
    observations := NU8Framing.observe size next observations observation
    size := next
    records := records.push r
    if let .error e := result then
      failure := some (input.occurrence, input.index, e)
      break
  return ⟨records.toList, observations, failure⟩

end Zcash.Runtime.V7PQ
