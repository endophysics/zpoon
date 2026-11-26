import Zcash.Runtime.Historical.Protocol

namespace Zcash.Runtime.Historical.Main

open Lean Zcash.Runtime.Historical.Protocol Zcash.Validation.Historical

private def writeJson (stream : IO.FS.Stream) (json : Json) : IO Unit := do
  stream.putStr (Json.compress json ++ "\n")
  stream.flush

private partial def writeSnapshot (stream : IO.FS.Stream) (cursor : SnapshotCursor) : IO Unit :=
  match nextSnapshotFrame cursor with
  | none => pure ()
  | some (frame, next) => do
      writeJson stream frame
      writeSnapshot stream next

private def writeOutput (stream : IO.FS.Stream) : FrameOutput → IO Unit
  | .single frame => writeJson stream frame
  | .snapshot cursor => writeSnapshot stream cursor

private structure Reader where
  stream : IO.FS.Stream
  discardOversize : IO.Ref Bool

private partial def discardOversizedFrame (reader : Reader) : IO Bool := do
  let bytes ← reader.stream.read (USize.ofNat 1)
  if bytes.isEmpty then return false
  if bytes.get! 0 = 10 then return true
  discardOversizedFrame reader

private partial def readBody (reader : Reader) (body : ByteArray) : IO (Except String (Option String)) := do
  let bytes ← reader.stream.read (USize.ofNat 1)
  if bytes.isEmpty then
    return if body.isEmpty then .ok none else .error "truncated request frame"
  let byte := bytes.get! 0
  if byte = 10 then
    match String.fromUTF8? body with
    | none => return .error "request is not valid UTF-8"
    | some line => return .ok (some line)
  else if body.size = maxFrameBytes then
    reader.discardOversize.set true
    return .error "frame exceeds operational limit"
  else
    readBody reader (body.push byte)

/-- `Stream.read` uses stdio: a chunk read can wait past LF for its full size.
This bounded byte reader avoids both that deadlock and `getLine`'s unbounded
allocation. Oversized suffixes are discarded before the next frame. -/
private partial def readFrame (reader : Reader) : IO (Except String (Option String)) := do
  if ← reader.discardOversize.get then
    let terminated ← discardOversizedFrame reader
    if !terminated then return .ok none
    reader.discardOversize.set false
  readBody reader ByteArray.empty

partial def serve (reader : Reader) (stdout : IO.FS.Stream) (worker : Worker) : IO Unit := do
  match ← readFrame reader with
  | .error reason =>
      writeJson stdout (Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "operational"), ("reason", reason)])
      serve reader stdout worker
  | .ok none => pure ()
  | .ok (some line) =>
      let (next, output) := processLine worker line
      writeOutput stdout output
      match next with
      | .closed => pure ()
      | _ => serve reader stdout next

/-- Persistent state starts cold and can be initialized only from a
profile-bound genesis request; no snapshot import command exists. -/
def run (args : List String) : IO Unit := do
  if !args.isEmpty then
    IO.eprintln "historical_worker takes no command-line arguments"
    IO.Process.exit 2
  let reader := {
    stream := ← IO.getStdin
    discardOversize := ← IO.mkRef false
  }
  serve reader (← IO.getStdout) .cold

end Zcash.Runtime.Historical.Main

def main (args : List String) : IO Unit := Zcash.Runtime.Historical.Main.run args
