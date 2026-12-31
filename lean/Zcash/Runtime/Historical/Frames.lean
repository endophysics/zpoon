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

private partial def readBody (reader : Reader) (body : ByteArray) : IO (Except String (Option String)) := do
  let bytes ← reader.stream.read 1
  if bytes.isEmpty then
    reader.lastFrameBytes.set body.size
    return if body.isEmpty then .ok none else .error "truncated request frame"
  let byte := bytes.get! 0
  if byte = 10 then
    reader.lastFrameBytes.set (body.size + 1)
    match String.fromUTF8? body with
    | none => return .error "request is not valid UTF-8"
    | some line => return .ok (some line)
  else if body.size = reader.maxBytes then
    reader.lastFrameBytes.set (body.size + 1)
    reader.discardOversize.set true
    return .error "frame exceeds operational limit"
  else
    readBody reader (body.push byte)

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
