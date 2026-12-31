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
  | resource | protocol | provider | transport
  deriving Repr, BEq

structure Failure where
  kind : FailureKind
  detail : String
  deriving Repr

structure Backend where private mk ::
  path : String
  session : IO.Ref (Option Session)

def Backend.create (path : String) : IO Backend := do
  pure ⟨path, ← IO.mkRef none⟩

def Backend.stop (backend : Backend) : IO Unit := do
  if let some session ← backend.session.swap none then
    if (← session.child.tryWait).isNone then
      session.child.kill
      let _ ← session.child.wait
      pure ()

private def openSession (backend : Backend) : IO Session := do
  if let some session ← backend.session.get then return session
  let child ← IO.Process.spawn {
    toStdioConfig := childConfig, cmd := backend.path, args := #["--script-primitive-lines"] }
  let session := ⟨child, ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle child.stdout) (maxFrame - 1)⟩
  backend.session.set (some session)
  return session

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

private def failure (kind : FailureKind) (detail : String) : IO α :=
  let label := match kind with
    | .resource => "resource"
    | .protocol => "protocol"
    | .provider => "provider"
    | .transport => "transport"
  throw (IO.userError s!"script-backend {label}: {detail}")

private def exchange (backend : Backend) (batch : List Wire) : IO (Array Json) := do
  let requests := batch.toArray
  let line := Wire.line batch
  try
    let session ← try openSession backend catch e => failure .transport s!"{e}"
    let frame ← try
      session.child.stdin.putStr line
      session.child.stdin.flush
      session.replies.readFrame
    catch e => failure .transport s!"{e}"
    let body ← match frame with
      | .error e => failure .protocol e
      | .ok none =>
        if (← session.child.tryWait) == some 2 then
          failure .provider "worker refused request"
        else
          failure .transport "worker closed stdout"
      | .ok (some body) => pure body
    let rows ← match parseRows body with
      | .error e => failure .protocol e
      | .ok rows => pure rows
    if rows.size != requests.size then failure .protocol "cardinality"
    let mut results := #[]
    for i in [:requests.size] do
      let row := rows[i]!
      let object ← match row.getObj? with
        | .error _ => failure .protocol "reply object"
        | .ok o => pure o
      if object.size != 2 then failure .protocol "reply fields"
      let echo ← match row.getObjVal? "request" with
        | .error _ => failure .protocol "missing echo"
        | .ok v => pure v
      if requests[i]?.all (fun req => echo != req.json) then
        failure .protocol "request association"
      let result ← match row.getObjVal? "result" with
        | .error _ => failure .protocol "missing result"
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

private def resultBytes (value : Json) (width : Nat) : IO ByteArray :=
  match decodeResult width value with
  | .ok bytes => pure bytes
  | .error detail => failure .protocol detail

/-- Local BLAKE requests are never serialized or narrowed to native wire
coordinates. The same typed requests are echoed to the checked scheduler. -/
def Backend.localBlake (batch : List Batch.Request) : IO (List Batch.Reply) :=
  pure (Zcash.Validation.Historical.ConcreteBlake.exchange batch)

private def streamBlake (backend : Backend) (r : Batch.Request) (offset : Nat) :
    IO Batch.Reply := do
  let rows ← exchange backend [streamWire r offset]
  if _h : streamEnd r offset < r.input.size then
    unless (match rows[0]! with | .null => true | _ => false) do failure .protocol "unexpected incremental BLAKE result"
    streamBlake backend r (streamEnd r offset)
  else
    return ⟨r, ← resultBytes rows[0]! 32⟩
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
        let digest ← resultBytes result 32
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
      failure .resource "BLAKE coordinate limit"
    blakeBatches backend [] batch
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

def checkEvent (context : Json) (event : VM.Event) : Except Failure Unit := do
  match event with
  | .attempt _ => throw ⟨.protocol, "attempt is not a primitive request"⟩
  | .hash _ _ _ output =>
    unless output.size == 0 do throw ⟨.protocol, "hash output must be empty"⟩
  | .verify trial digest result =>
    if digest.size != 32 || result || trial.candidate.operand != trial.der.push trial.tag then
      throw ⟨.protocol, "invalid verify request"⟩
  unless decide (EventFieldsFit event) do throw ⟨.resource, "Script primitive field limit"⟩
  match contextWidth context with
  | none => throw ⟨.protocol, "Script context nesting limit"⟩
  | some width =>
    if width > maxContextBytes then throw ⟨.resource, "Script context limit"⟩

private def checkLocalFrame (context : Json) (event : VM.Event) : IO Unit :=
  match checkEvent context event with
  | .ok () => pure ()
  | .error e => failure e.kind e.detail

/-- Exchange one pending native event, retaining exact echo association and
retirement on failure. `Backend.call` checks the schema before invoking it. -/
def nativeEventExchange (backend : Backend) (context : Json) (event : VM.Event) : IO (Array Json) :=
  exchange backend [eventWire context event]

/-- A single pending hash or signature check; transport errors never become false. -/
def Backend.call (backend : Backend) (context : Json) (event : VM.Event) : IO VM.Event := do
  try
    checkLocalFrame context event
    let rows ← nativeEventExchange backend context event
    let result := rows[0]!
    match event with
    | .attempt _ => failure .protocol "attempt"
    | .hash s a input _ => pure (.hash s a input (← resultBytes result a.width))
    | .verify trial digest _ =>
      match result with
      | .bool b => pure (.verify trial digest b)
      | _ => failure .protocol "verify result type"
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Dispatch locally before the provider, preserving the original endpoint's
request limits even for operations that no longer cross the wire. -/
def Backend.callSha (backend : Backend) (context : Json) (event : VM.Event) : IO VM.Event := do
  try
    if let .hash .. := event then checkLocalFrame context event
    match Zcash.Validation.Historical.ScriptSha.localAnswer event with
    | some reply => return reply
    | none =>
      match Zcash.Validation.Historical.ScriptSha.providerRequest event with
      | none => failure .protocol "missing local hash"
      | some request =>
        let reply ← backend.call context request
        return Zcash.Validation.Historical.ScriptSha.associate event reply
  catch e =>
    try backend.stop catch _ => pure ()
    throw e

/-- Check the pending frame and answer an owned request without opening
a worker. Neither a malformed request nor
a negative verification result licenses a native fallback. -/
def owned (profile : Zcash.Validation.Historical.ScriptLocal.Profile)
    (context : Json) (event : VM.Event) : IO VM.Event := do
  checkLocalFrame context event
  let some reply := profile.answer event | failure .protocol "unowned Script request"
  return reply

end Zcash.Runtime.Historical.ScriptBackend
