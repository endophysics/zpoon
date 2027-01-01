module

public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Runtime.Historical.ScriptBackendSchema
public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Validation.Historical.ScriptLocalExec

public section

namespace Zcash.Runtime.Historical.ScriptBackend

open Lean
open Zcash.Runtime.LegacyIdentity (decodeHex)
open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256

def childConfig : IO.Process.StdioConfig := ⟨.piped, .piped, .inherit⟩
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

/-- The complete, occurrence-local event, including the pending result. -/
def eventJson (event : VM.Event) : Json := (Wire.object (eventFields event)).json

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

private def exchange (backend : Backend) (batch : List Wire) : IO (Array Json) := do
  let requests := batch.toArray
  let line := Wire.line batch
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
      if requests[i]?.all (fun req => echo != req.json) then
        failure backend .protocol "request association"
      let result ← match row.getObjVal? "result" with
        | .error _ => failure backend .protocol "missing result"
        | .ok v => pure v
      results := results.push result
    return results
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Check the RPC digest's fixed width and canonical lowercase encoding. -/
def decodeResult (width : Nat) (value : Json) : Except String ByteArray := do
  let text ← value.getStr?.mapError (fun _ => "digest type")
  if text.utf8ByteSize != 2 * width || !text.toList.all (fun c =>
      ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    throw "digest encoding"
  (decodeHex value).mapError (fun _ => "digest encoding")

private def resultBytes (backend : Option Backend) (value : Json) (width : Nat) : IO ByteArray :=
  match decodeResult width value with
  | .ok bytes => pure bytes
  | .error detail => failure backend .protocol detail

/-- Local BLAKE requests are never serialized or narrowed to native wire
coordinates. The same typed requests are echoed to the checked scheduler. -/
def Backend.localBlake (batch : List Batch.Request) : IO (List Batch.Reply) :=
  pure (Zcash.Validation.Historical.ConcreteBlake.exchange batch)

private def streamBlake (backend : Backend) (r : Batch.Request) (offset : Nat) :
    IO Batch.Reply := do
  let rows ← exchange backend [streamWire r offset]
  if _h : streamEnd r offset < r.input.size then
    unless (match rows[0]! with | .null => true | _ => false) do
      failure backend .protocol "unexpected incremental BLAKE result"
    streamBlake backend r (streamEnd r offset)
  else
    return ⟨r, ← resultBytes backend rows[0]! 32⟩
termination_by r.input.size - offset
decreasing_by unfold streamEnd streamChunkBytes at _h ⊢; omega

private def blakeBatches (backend : Backend) (acc : List Batch.Reply) :
    (batch : List Batch.Request) → IO (List Batch.Reply)
  | [] => pure acc.reverse
  | r :: rs => do
    if r.input.size > Batch.maxInputBytes then
      let reply ← streamBlake backend r 0
      blakeBatches backend (reply :: acc) rs
    else
      -- The first item fits alone. Leave one array position and the
      -- already-charged space for it when taking the remaining prefix.
      let cut := takeBatch blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs
      let batch := r :: cut.1
      let rows ← exchange backend (batch.map fun q => blakeWire q q.input)
      let mut next := acc
      for (request, result) in batch.zip rows.toList do
        let digest ← resultBytes backend result 32
        next := ⟨request, digest⟩ :: next
      blakeBatches backend next cut.2
termination_by batch => batch.length
decreasing_by
  · simp
  · change (takeBatch blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs).2.length < rs.length + 1
    exact Nat.lt_succ_of_le (takeBatch_remaining ..)

/-- Stable bounded frames. Oversized preimages get one personalized BLAKE
state over consecutive, associated pieces and exactly one typed reply. -/
def Backend.blake (backend : Backend) (batch : List Batch.Request) : IO (List Batch.Reply) := do
  try
    if batch.any (fun r => !decide (BlakeFits r)) then
      failure backend .resource "BLAKE coordinate limit"
    blakeBatches backend [] batch
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Validate the pending operation without imposing the transport envelope. -/
def checkRequest (event : VM.Event) : Except Failure Unit := do
  match event with
  | .attempt _ => throw ⟨.protocol, "attempt is not a primitive request"⟩
  | .hash _ _ _ output =>
    unless output.size == 0 do throw ⟨.protocol, "hash output must be empty"⟩
  | .verify trial digest result =>
    if digest.size != 32 || result || trial.candidate.operand != trial.der.push trial.tag then
      throw ⟨.protocol, "invalid verify request"⟩

def checkEvent (context : Json) (event : VM.Event) : Except Failure Unit := do
  checkRequest event
  unless decide (EventFieldsFit event) do throw ⟨.resource, "Script primitive field limit"⟩
  match contextWidth context with
  | none => throw ⟨.protocol, "Script context nesting limit"⟩
  | some width =>
    if width > maxContextBytes then throw ⟨.resource, "Script context limit"⟩

private def checkLocalFrame (backend : Backend) (context : Json) (event : VM.Event) : IO Unit :=
  match checkEvent context event with
  | .ok () => pure ()
  | .error e => failure backend e.kind e.detail

/-- Exchange one pending native event, retaining exact echo association and
retirement on failure. `Backend.call` checks the schema before invoking it. -/
def nativeEventExchange (backend : Backend) (context : Json) (event : VM.Event) : IO (Array Json) :=
  exchange backend [eventWire context event]

/-- A single pending hash or signature check; transport errors never become false. -/
def Backend.call (backend : Backend) (context : Json) (event : VM.Event) : IO VM.Event := do
  try
    checkLocalFrame backend context event
    let rows ← nativeEventExchange backend context event
    let result := rows[0]!
    match event with
    | .attempt _ => failure backend .protocol "attempt"
    | .hash s a input _ => pure (.hash s a input (← resultBytes backend result a.width))
    | .verify trial digest _ =>
      match result with
      | .bool b => pure (.verify trial digest b)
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

private def checkOwned (backend : Backend) (profile : Zcash.Validation.Historical.ScriptLocal.Profile)
    (context : Json) (event : VM.Event) : IO Unit :=
  if profile.hash.isSome && profile.verify.isSome then
    match checkRequest event with
    | .ok () => pure ()
    | .error e => failure backend e.kind e.detail
  else checkLocalFrame backend context event

/-- Answer an owned request without opening a worker. For a completely
local selection the pending operation must be well formed, but neither the
primitive nor its diagnostic context has to fit a native message. -/
def ownedFor (backend : Backend) (profile : Zcash.Validation.Historical.ScriptLocal.Profile)
    (context : Json) (event : VM.Event) : IO VM.Event := do
  checkOwned backend profile context event
  let some reply := profile.answer event | failure backend .protocol "unowned Script request"
  return reply

end Zcash.Runtime.Historical.ScriptBackend
