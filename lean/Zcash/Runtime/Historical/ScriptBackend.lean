module

public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Runtime.SignatureDigest.Blake2b
public import Zcash.Pools.Transparent.Script.VM.Types
public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Validation.Historical.ScriptLocalExec

public section

namespace Zcash.Runtime.Historical.ScriptBackend

open Lean
open Zcash.Runtime.LegacyIdentity (encodeHex decodeHex)
open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256

def childConfig : IO.Process.StdioConfig := ⟨.piped, .piped, .inherit⟩
private def maxFrame : Nat := 40 * 1024 * 1024
private def maxBatch : Nat := 1024
structure Session where private mk ::
  child : IO.Process.Child childConfig
  replies : Frames.Reader

inductive FailureKind where
  | resource | capability | timeout | protocol | provider | transport
  deriving Repr, BEq

structure Failure where
  kind : FailureKind
  detail : String
  deriving Repr

structure Backend where private mk ::
  path : String
  session : IO.Ref (Option Session)
  fault : IO.Ref (Option Failure)
  script : Zcash.Validation.Historical.ScriptLocal.Profile

def Backend.create (path : String) (script : Zcash.Validation.Historical.ScriptLocal.Profile := {}) : IO Backend := do
  pure ⟨path, ← IO.mkRef none, ← IO.mkRef none, script⟩

/-- The typed cause is set at the point of refusal, not inferred from exception text. -/
def Backend.takeFailure (backend : Backend) : IO (Option Failure) :=
  backend.fault.swap none

def Backend.stop (backend : Backend) : IO Unit := do
  if let some session ← backend.session.swap none then
    -- The supervisor translates SIGTERM to bounded worker-group retirement.
    -- Do not SIGKILL it or signal a numeric group ID after it has exited.
    session.child.kill false
    if (← session.child.wait) == 17 then
      throw (IO.userError "script-backend worker retirement failed")

private def supervisor : String := include_str "../../../../tools/nu8_transport_exchange.py"

private def openSession (backend : Backend) : IO Session := do
  if let some session ← backend.session.get then return session
  let child ← IO.Process.spawn {
    toStdioConfig := childConfig, cmd := "python3",
    args := #["-I", "-S", "-c", supervisor, "--legacy", "60000", toString maxFrame,
      backend.path, "--script-primitive-lines"] }
  let session := ⟨child, ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle child.stdout) (maxFrame - 1)⟩
  backend.session.set (some session)
  unless (← child.stdout.getLine) == "READY\n" do
    throw (IO.userError "historical script supervisor did not start")
  return session

private def phaseName : VM.Phase → String
  | .unlock => "unlock" | .lock => "lock" | .redeem => "redeem"
private def algorithmName : VM.Algorithm → String
  | .ripemd160 => "ripemd160" | .sha1 => "sha1" | .sha256 => "sha256"
  | .hash160 => "hash160" | .hash256 => "hash256"
private def siteFields (s : VM.Site) : List (String × Json) :=
  [("phase", .str (phaseName s.phase)), ("program", .str (encodeHex s.program)),
   ("pc", toJson s.pc), ("opcode", toJson s.opcode), ("ordinal", toJson s.ordinal)]
private def candidateFields (c : VM.Candidate) : List (String × Json) :=
  siteFields c.site ++ [("signatureIndex", toJson c.signatureIndex),
    ("keyIndex", toJson c.keyIndex), ("operand", .str (encodeHex c.operand)),
    ("key", .str (encodeHex c.key))]

/-- The complete, occurrence-local event, including the pending result. -/
def eventJson : VM.Event → Json
  | .attempt c => Json.mkObj (("kind", .str "attempt") :: candidateFields c)
  | .hash s a input output => Json.mkObj (("kind", .str "hash") :: siteFields s ++
      [("algorithm", .str (algorithmName a)), ("input", .str (encodeHex input)),
       ("output", .str (encodeHex output))])
  | .verify t digest result => Json.mkObj (("kind", .str "verify") :: candidateFields t.candidate ++
      [("der", .str (encodeHex t.der)), ("tag", toJson t.tag.toNat),
       ("digest", .str (encodeHex digest)), ("result", toJson result)])

private def blakeJson (r : Batch.Request) : Json := Json.mkObj [
  ("kind", .str "blake"),
  ("identity", Json.mkObj [("job", toJson r.job), ("occurrence", toJson r.occurrence),
    ("stage", .str (Zcash.Runtime.SignatureDigest.stageName r.stage)), ("index", toJson r.index),
    ("signingRequest", toJson r.signingRequest), ("version", toJson r.version)]),
  ("personalization", .str (encodeHex r.personalization.val)), ("input", .str (encodeHex r.input))]

-- Preserve duplicate-key detection, including escaped duplicate names, before
-- JSON objects become maps. Context is arbitrary JSON, bounded in depth.
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def token (c : Char) : Parser Unit := pchar c *> ws
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonString : Parser String := pchar '"' *> Json.Parser.str <* ws
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def wireValue (nested : Option (Parser Json)) : Parser Json := do
  match ← peek! with
  | '"' => return .str (← jsonString)
  | 'n' => skipString "null" *> ws *> pure .null
  | 't' => skipString "true" *> ws *> pure (.bool true)
  | 'f' => skipString "false" *> ws *> pure (.bool false)
  | c =>
    if c == '-' || ('0' ≤ c && c ≤ '9') then return .num (← Json.Parser.num <* ws)
    else match nested with
    | none => fail "unexpected value"
    | some read =>
      if c == '[' then
        token '['
        if (← peek!) == ']' then token ']' *> pure (.arr #[]) else
          let first ← read
          let rows ← manyCore (token ',' *> read) #[first]
          token ']'
          return .arr rows
      else if c == '{' then
        token '{'
        if (← peek!) == '}' then token '}' *> pure (.obj ∅) else
          let field := do
            let key ← jsonString
            token ':'
            pure (key, ← read)
          let first ← field
          let fields ← many (token ',' *> field)
          token '}'
          let mut kvs := (∅ : Std.TreeMap.Raw String Json).insert first.1 first.2
          for (key, value) in fields do
            if kvs.contains key then fail "duplicate key"
            kvs := kvs.insert key value
          return .obj kvs
      else fail "unexpected value"
open Std.Internal.Parsec.String in
private def wireJson : Nat → Parser Json
  | 0 => wireValue none
  | n + 1 => wireValue (some (wireJson n))
open Std.Internal.Parsec Std.Internal.Parsec.String in
private def parseRows (line : String) : Except String (Array Json) :=
  Parser.run (ws *> wireJson 32 <* eof) line >>= Json.getArr?

private def failure (backend : Option Backend) (kind : FailureKind) (detail : String) : IO α := do
  if let some backend := backend then backend.fault.set (some ⟨kind, detail⟩)
  -- The historical probe also classifies local BLAKE failures, for which
  -- there is no provider session to inspect.
  let label := if kind == .resource then "resource" else reprStr kind
  throw (IO.userError s!"script-backend {label}: {detail}")

def Backend.refuse (backend : Backend) (kind : FailureKind) (detail : String) : IO α :=
  failure backend kind detail

private def exchange (backend : Backend) (requests : Array Json) : IO (Array Json) := do
  if requests.isEmpty then return #[]
  if requests.size > maxBatch then failure backend .resource "batch limit"
  let line := (Json.arr requests).compress ++ "\n"
  -- Leave space for the echoed requests and all result envelopes.
  if line.utf8ByteSize > maxFrame - 256 * maxBatch then failure backend .resource "frame limit"
  try
    let session ← try openSession backend catch e => failure backend .capability s!"{e}"
    let frame ← try
      session.child.stdin.putStr line
      session.child.stdin.flush
      session.replies.readFrame
    catch e => failure backend .transport s!"{e}"
    let body ← match frame with
      | .error e => failure backend .protocol e
      | .ok none =>
        match ← session.child.wait with
        | 2 => failure backend .provider "worker refused request"
        | 12 => failure backend .timeout "worker reply"
        | 14 => failure backend .protocol "frame exceeds operational limit"
        | 16 => failure backend .protocol "truncated request frame"
        | 17 => failure backend .transport "worker retirement failed"
        | _ => failure backend .transport "worker closed stdout"
      | .ok (some body) => pure body
    let rows ← match parseRows body with
      | .error e => failure backend .protocol e
      | .ok rows => pure rows
    if rows.size != requests.size then failure backend .protocol "cardinality"
    let mut results := #[]
    for i in [:requests.size] do
      let row := rows[i]!
      let object ← match row.getObj? with
        | .error _ => failure backend .protocol "reply object"
        | .ok o => pure o
      if object.size != 2 then failure backend .protocol "reply fields"
      let echo ← match row.getObjVal? "request" with
        | .error _ => failure backend .protocol "missing echo"
        | .ok v => pure v
      if echo != requests[i]! then failure backend .protocol "request association"
      let result ← match row.getObjVal? "result" with
        | .error _ => failure backend .protocol "missing result"
        | .ok v => pure v
      results := results.push result
    return results
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

private def resultBytes (backend : Option Backend) (value : Json) (width : Nat) : IO ByteArray := do
  let text ← match value.getStr? with
    | .error _ => failure backend .protocol "digest type"
    | .ok s => pure s
  if text.utf8ByteSize != 2 * width || !text.toList.all (fun c =>
      ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    failure backend .protocol "digest encoding"
  match decodeHex value with
  | .ok bytes => return bytes
  | .error _ => failure backend .protocol "digest encoding"

private def checkBlake (backend : Option Backend) (batch : List Batch.Request) : IO Unit := do
  if batch.length > maxBatch then failure backend .resource "batch limit"
  if batch.any (fun r => r.input.size > Batch.maxInputBytes) then failure backend .resource "BLAKE input limit"
  if batch.any (fun r => r.job ≥ 2 ^ 64 || r.occurrence ≥ 2 ^ 64 || r.index ≥ 2 ^ 64 ||
      r.signingRequest.any (· ≥ 2 ^ 64) || r.version.any (fun v => v != 3 && v != 4 && v != 6)) then
    failure backend .resource "BLAKE coordinate limit"
  if batch.foldl (fun n r => n + r.input.size) 0 > (maxFrame - 512 * maxBatch) / 2 then
    failure backend .resource "BLAKE frame limit"

/-- Local requests retain the same provider and wire resource limits. -/
private def localBlakeWith (backend : Option Backend) (batch : List Batch.Request) : IO (List Batch.Reply) := do
  checkBlake backend batch
  unless batch.isEmpty do
    let line := (Json.arr (batch.map blakeJson).toArray).compress ++ "\n"
    if line.utf8ByteSize > maxFrame - 256 * maxBatch then failure backend .resource "frame limit"
  return Zcash.Validation.Historical.ConcreteBlake.exchange batch

def Backend.localBlake (batch : List Batch.Request) : IO (List Batch.Reply) :=
  localBlakeWith none batch

def Backend.localBlakeFor (backend : Backend) (batch : List Batch.Request) : IO (List Batch.Reply) :=
  localBlakeWith backend batch

/-- Ordered typed BLAKE2b requests are sent in one worker frame. -/
def Backend.blake (backend : Backend) (batch : List Batch.Request) : IO (List Batch.Reply) := do
  try
    checkBlake backend batch
    let rows ← exchange backend (batch.map blakeJson).toArray
    let mut replies := []
    for (request, result) in batch.zip rows.toList do
      let digest ← resultBytes backend result 32
      replies := ⟨request, digest⟩ :: replies
    return replies.reverse
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

private def pending (backend : Backend) (event : VM.Event) : IO Unit := do
  match event with
  | .attempt _ => failure backend .protocol "attempt is not a primitive request"
  | .hash _ _ input output =>
    if !output.isEmpty then failure backend .protocol "hash output must be empty"
    if input.size > Batch.maxInputBytes then failure backend .resource "hash input limit"
  | .verify _ digest result =>
    if digest.size != 32 || result then failure backend .protocol "invalid verify request"

private def eventRequest (context : Json) (event : VM.Event) : Json :=
  Json.mkObj [("kind", .str "event"), ("context", context), ("event", eventJson event)]

private def checkLocalFrame (backend : Backend) (context : Json) (event : VM.Event) : IO Unit := do
  pending backend event
  let line := (Json.arr #[eventRequest context event]).compress ++ "\n"
  if line.utf8ByteSize > maxFrame - 256 * maxBatch then failure backend .resource "frame limit"

/-- A single pending hash or signature check; transport errors never become false. -/
def Backend.call (backend : Backend) (context : Json) (event : VM.Event) : IO VM.Event := do
  try
    pending backend event
    let request := eventRequest context event
    let rows ← exchange backend #[request]
    let result := rows[0]!
    match event with
    | .attempt _ => failure backend .protocol "attempt"
    | .hash s a input _ => return .hash s a input (← resultBytes backend result a.width)
    | .verify trial digest _ =>
      match result with
      | .bool b => return .verify trial digest b
      | _ => failure backend .protocol "verify result type"
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Dispatch locally before the provider, preserving the original endpoint's
request limits even for operations that no longer cross the wire. -/
def Backend.callSha (backend : Backend) (context : Json) (event : VM.Event) : IO VM.Event := do
  try
    if let .hash .. := event then checkLocalFrame backend context event
    match Zcash.Validation.Historical.ScriptSha.localAnswer event with
    | some reply => return reply
    | none =>
      match Zcash.Validation.Historical.ScriptSha.providerRequest event with
      | none => failure backend .protocol "missing local hash"
      | some request =>
        let reply ← backend.call context request
        return Zcash.Validation.Historical.ScriptSha.associate event reply
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Check the pending frame and answer an owned request without opening
a worker. Malformed requests retain their typed fault; neither a fault nor
a negative verification result licenses a native fallback. -/
def ownedFor (backend : Backend) (profile : Zcash.Validation.Historical.ScriptLocal.Profile)
    (context : Json) (event : VM.Event) : IO VM.Event := do
  checkLocalFrame backend context event
  let some reply := profile.answer event | failure backend .protocol "unowned Script request"
  return reply

end Zcash.Runtime.Historical.ScriptBackend
