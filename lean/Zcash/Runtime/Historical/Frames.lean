module

public section

namespace Zcash.Runtime.Historical.Frames

structure Reader where
  stream : IO.FS.Stream
  maxBytes : Nat
  discardOversize : IO.Ref Bool
  lastFrameBytes : IO.Ref Nat

def Reader.ofStream (stream : IO.FS.Stream) (maxBytes : Nat) : IO Reader := do
  return ⟨stream, maxBytes, ← IO.mkRef false, ← IO.mkRef 0⟩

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

private partial def readBody (reader : Reader) (body : ByteArray) : IO (Except String (Option String)) := do
  let bytes ← reader.stream.read 1
  if bytes.isEmpty then
    reader.lastFrameBytes.set body.size
    return if body.isEmpty then .ok none else .error "truncated request frame"
  let byte := bytes.get! 0
  match classifyByte reader.maxBytes body.size byte with
  | .finish =>
    reader.lastFrameBytes.set (body.size + 1)
    match String.fromUTF8? body with
    | none => return .error "request is not valid UTF-8"
    | some line => return .ok (some line)
  | .oversize =>
    reader.lastFrameBytes.set (body.size + 1)
    reader.discardOversize.set true
    return .error "frame exceeds operational limit"
  | .extend => readBody reader (body.push byte)

/-- `Stream.read` uses stdio: a chunk read can wait past LF for its full size.
Read bounded frames without that deadlock or an unbounded line allocation.
Discard an oversized suffix before reading the next record. -/
def Reader.readFrame (reader : Reader) : IO (Except String (Option String)) := do
  if ← reader.discardOversize.get then
    let terminated ← discardOversizedFrame reader
    if !terminated then
      reader.lastFrameBytes.set 0
      return .ok none
    reader.discardOversize.set false
  readBody reader ByteArray.empty
