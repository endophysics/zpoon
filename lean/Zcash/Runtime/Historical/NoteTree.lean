module

public import Zcash.Encoding.Fields.Exec
public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.Historical.NoteTreeWire
import Zcash.Encoding.Fields.Proofs
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Pools.Orchard.NoteTree.Compression
public import Zcash.Validation.Historical.NoteTreeStaged

public section

namespace Zcash.Runtime.Historical.NoteTree

open Lean Zcash.Types Zcash.Encoding.Fields
open Zcash.Runtime.LegacyIdentity (decodeHex)
open Zcash.Validation.Historical.NoteTreeStaged (Error Request Reply)
open Zcash.Pools.Orchard.NoteTree (Node nodeBytes packedMessage)
open Zcash.Pools.Orchard.Statement (pallasQ)

def childConfig : IO.Process.StdioConfig := ⟨.piped, .piped, .inherit⟩
abbrev maxFrameBytes : Nat := Wire.maxFrameBytes
private abbrev jobBound : Nat := Wire.jobBound
private abbrev wordBound : Nat := Wire.wordBound

structure Session where private mk ::
  child : IO.Process.Child childConfig
  replies : Frames.Reader

/-- Owned by one worker. A successful child is reused across rounds and jobs. -/
structure Backend where private mk ::
  path : String
  mode : String
  session : IO.Ref (Option Session)
  nextJob : IO.Ref Nat
  activeJob : IO.Ref (Option Nat)

def Backend.create (path : String) : IO Backend := do
  pure ⟨path, "--note-tree-lines", ← IO.mkRef none, ← IO.mkRef 1, ← IO.mkRef none⟩

def Backend.createSapling (path : String) : IO Backend := do
  pure ⟨path, "--sapling-tree-lines", ← IO.mkRef none, ← IO.mkRef 1, ← IO.mkRef none⟩

private def openSession (backend : Backend) : IO Session := do
  if let some session ← backend.session.get then return session
  let child ← IO.Process.spawn {
    toStdioConfig := childConfig, cmd := backend.path, args := #[backend.mode] }
  let session := ⟨child, ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle child.stdout) (maxFrameBytes - 1)⟩
  backend.session.set (some session)
  return session

def Backend.stop (backend : Backend) : IO Unit := do
  backend.activeJob.set none
  if let some session ← backend.session.swap none then
    if (← session.child.tryWait).isNone then
      session.child.kill
      let _ ← session.child.wait
      pure ()

/-- Every checked construction attempt gets a new identity, even after a failure. -/
def Backend.allocateJob (backend : Backend) : IO (Except Error Nat) := do
  let job ← backend.nextJob.get
  if job ≥ jobBound then
    try backend.stop catch _ => pure ()
    return .error .requestLimit
  backend.nextJob.set (job + 1)
  backend.activeJob.set (some job)
  return .ok job

private def wirePool : Validation.Historical.NoteTreeOccurrences.Pool → Wire.Pool
  | .orchard => .orchard
  | .ironwood => .ironwood

def requestWire (request : Request) : Except Error Wire.Query :=
  let ctx := request.context
  let call := request.call
  let (pool, phase) : Wire.Pool × Wire.Phase := match call.role with
    | .empty => (.shared, .empty)
    | .parent pool _ => (wirePool pool, .parent)
    | .append pool _ => (wirePool pool, .append)
    | .next pool _ => (wirePool pool, .next)
  if fits : ctx.job < jobBound ∧ call.role.position < wordBound then
    if round : request.round < wordBound then
      .ok {
        job := ⟨ctx.job, fits.1⟩, round := ⟨request.round, round⟩
        candidate := ctx.candidate, parent := ctx.parent, rawSha256 := ctx.rawSha256
        pool, phase, position := ⟨call.role.position, fits.2⟩, level := call.level
        left := ⟨nodeBytes call.left, by simp [nodeBytes, appendLE_size]⟩
        right := ⟨nodeBytes call.right, by simp [nodeBytes, appendLE_size]⟩
        message := ⟨packedMessage call.level call.left call.right, by simp [packedMessage, appendLE_size]⟩ }
    else .error .roundLimit
  else .error .requestLimit

/-- Canonical trace of a checked request, shared by native and local channels. -/
def requestJson (request : Request) : Except Error Json :=
  (requestWire request).map Wire.Query.json

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def token (c : Char) : Parser Unit := pchar c *> ws

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonString : Parser String := pchar '"' *> Json.Parser.str <* ws

open Std.Internal.Parsec Std.Internal.Parsec.String in
/-- The native grammar needs just unsigned decimal integers, strings, null,
and three levels of containers. Reject duplicate keys before a JSON map can
collapse them, including keys written with escapes. -/
private def wireValue (nested : Option (Parser Json)) : Parser Json := do
  match ← peek! with
  | '"' => return .str (← jsonString)
  | 'n' => skipString "null" *> ws *> pure .null
  | c =>
    if '0' ≤ c && c ≤ '9' then
      return toJson (← Json.Parser.nat <* ws)
    else match nested with
    | none => fail "unexpected note-tree value"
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
            if kvs.contains key then fail "duplicate note-tree reply key"
            kvs := kvs.insert key value
          return .obj kvs
      else fail "unexpected note-tree value"

open Std.Internal.Parsec.String in
private def wireJson : Nat → Parser Json
  | 0 => wireValue none
  | depth + 1 => wireValue (some (wireJson depth))

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def readReplyArray (line : String) : Except Validation.Historical.NoteTreeStaged.Error (Array Json) :=
  (Parser.run (ws *> wireJson 3 <* eof) line >>= Json.getArr?).mapError fun _ => .malformedReply

def parseResult : Json → Except Error (Option Node)
  | .null => .ok none
  | value => do
    let text ← value.getStr?.mapError fun _ => Error.malformedReply
    if text.utf8ByteSize != 64 then throw .malformedReply
    let bytes ← (decodeHex value).mapError fun _ => Error.malformedReply
    let (word, _) ← (readLE 32 ⟨bytes, 0, bytes.size⟩).mapError fun _ => Error.malformedReply
    if h : word < pallasQ then return some ⟨word, h⟩ else throw .malformedReply

/-- The frame layer has already checked cardinality, shape and association. -/
def replyValue (rows : Array Json) : Except Error Json :=
  rows[0]!.getObjVal? "result" |>.mapError fun _ => Error.malformedReply

def recordTrace (trace : Option (IO.Ref (Array Json))) (rows : Array Json) : IO Unit := do
  if let some trace := trace then
    trace.modify (·.push (Json.mkObj [("request", rows[0]!.getObjValD "request"), ("replies", .arr rows)]))

/-- EOF or an I/O failure is not mathematical null. Only an observed exit 2
identifies a native refusal; don't block on a child that merely closed stdout. -/
private def noReply (backend : Backend) : IO Error := do
  if let some session ← backend.session.get then
    try
      if (← session.child.tryWait) == some 2 then return .nativeRefusal
    catch _ => pure ()
  return .transportFailure

private def transact (backend : Backend) (line : String) : IO (Except Error String) := do
  try
    let session ← openSession backend
    session.child.stdin.putStr line
    session.child.stdin.flush
    match ← session.replies.readFrame with
    | .error _ => return .error .malformedReply
    | .ok none => return .error (← noReply backend)
    | .ok (some body) => return .ok body
  catch _ => return .error (← noReply backend)

/-- Retire a stream after an invalid algorithm-specific result. -/
def Backend.retire (backend : Backend) : IO Unit := do
  try backend.stop catch _ => pure ()

private def associate (expected : Json) (body : String) : Except Error (Array Json) := do
  let rows ← readReplyArray body
  if rows.size != 1 then throw .cardinality
  let row := rows[0]!
  let object ← row.getObj?.mapError (fun _ => Error.malformedReply)
  if object.size != 2 then throw .malformedReply
  let echo ← row.getObjVal? "request" |>.mapError (fun _ => Error.malformedReply)
  unless echo == expected do throw .association
  unless (row.getObjVal? "result").isOk do throw .malformedReply
  return rows

/-- Shared request guard and reply acceptance of both runtime channels.
The transport supplies the LF-terminated message's body or a typed failure. -/
def exchangeCore [Monad m] (active : m (Option Nat))
    (transact : String → m (Except Error String)) (query : Wire.Query) :
    m (Except Error (Array Json)) := do
  if (← active) != some query.job.val then return .error .association
  let encoded := query.encoded
  let line := "[" ++ encoded.1 ++ "]\n"
  if line.utf8ByteSize > maxFrameBytes then return .error .requestLimit
  let received ← transact line
  return received.bind fun body =>
    match Wire.canonicalResult encoded.1 body with
    | some value => .ok #[Wire.replyObject encoded.2 value]
    | none => associate encoded.2 body

/-- Shared framed session and strict association for both compression channels. -/
def Backend.exchangeJson (backend : Backend) (query : Wire.Query) :
    IO (Except Error (Array Json)) := do
  let result ← exchangeCore backend.activeJob.get (transact backend) query
  if let .error _ := result then backend.retire
  return result

/-- One dependent compression per round. Optional trace rows retain the sent
request object and returned reply array after association and format checks;
they are not evidence of the provider's mathematical truthfulness. -/
def Backend.exchange (backend : Backend) (trace : Option (IO.Ref (Array Json)))
    (request : Request) : IO (Except Error (List Reply)) := do
  let result ← match requestWire request with
    | .error error => pure (.error error)
    | .ok query => do
      match ← backend.exchangeJson query with
      | .error error => pure (.error error)
      | .ok rows =>
        match (replyValue rows).bind parseResult with
        | .error error => pure (.error error)
        | .ok node =>
          recordTrace trace rows
          pure (.ok [⟨request, node⟩])
  if let .error _ := result then backend.retire
  return result

end Zcash.Runtime.Historical.NoteTree
