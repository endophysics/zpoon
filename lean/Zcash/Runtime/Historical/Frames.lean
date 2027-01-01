module

public section

namespace Zcash.Runtime.Historical.Frames

structure Reader where
  stream : IO.FS.Stream
  maxBytes : Nat
  discardOversize : IO.Ref Bool

def Reader.ofStream (stream : IO.FS.Stream) (maxBytes : Nat) : IO Reader := do
  return ⟨stream, maxBytes, ← IO.mkRef false⟩

private partial def discardOversizedFrame (reader : Reader) : IO Bool := do
  let bytes ← reader.stream.read 1
  if bytes.isEmpty then return false
  if bytes.get! 0 = 10 then return true
  discardOversizedFrame reader

inductive ByteStep where
  | finish | oversize | extend
  deriving DecidableEq

/-- LF terminates a frame even at the exact payload ceiling. The ceiling
applies to non-LF payload bytes, not to the subsequent LF. -/
def classifyByte (ceiling used : Nat) (byte : UInt8) : ByteStep :=
  if byte = 10 then .finish else if used = ceiling then .oversize else .extend

theorem classifyByte_lf (ceiling used : Nat) :
    classifyByte ceiling used 10 = .finish := by
  simp [classifyByte]

theorem classifyByte_payload {ceiling used : Nat} {byte : UInt8}
    (room : used < ceiling) (notLF : byte ≠ 10) :
    classifyByte ceiling used byte = .extend := by
  simp [classifyByte, notLF, Nat.ne_of_lt room]

inductive Read where
  | eof
  | line (text : String) (bytes : Nat)
  | malformed (reason : String) (bytes : Nat)
  | oversize (bytes : Nat)

private partial def readBody (reader : Reader) (body : ByteArray) : IO Read := do
  let bytes ← reader.stream.read 1
  if bytes.isEmpty then
    return if body.isEmpty then .eof else .malformed "truncated request frame" body.size
  let byte := bytes.get! 0
  match classifyByte reader.maxBytes body.size byte with
  | .finish =>
    match String.fromUTF8? body with
    | none => return .malformed "request is not valid UTF-8" (body.size + 1)
    | some line => return .line line (body.size + 1)
  | .oversize =>
    reader.discardOversize.set true
    return .oversize (body.size + 1)
  | .extend => readBody reader (body.push byte)

/-- `Stream.read` uses stdio: a chunk read can wait past LF for its full size.
Read bounded frames without that deadlock or an unbounded line allocation.
The measured extent includes LF when received, or the consumed prefix on a
refusal. Discard an oversized suffix before reading the next record. -/
def Reader.readMeasured (reader : Reader) : IO Read := do
  if ← reader.discardOversize.get then
    let terminated ← discardOversizedFrame reader
    if !terminated then return .eof
    reader.discardOversize.set false
  readBody reader ByteArray.empty

/-- Legacy framed exchanges retain their string error API. -/
def Reader.readFrame (reader : Reader) : IO (Except String (Option String)) := do
  match ← reader.readMeasured with
  | .eof => return .ok none
  | .line line _ => return .ok (some line)
  | .malformed reason _ => return .error reason
  | .oversize _ => return .error "frame exceeds operational limit"
