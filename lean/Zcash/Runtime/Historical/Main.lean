import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.Frames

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


partial def serve (reader : Frames.Reader) (stdout : IO.FS.Stream) (worker : Worker) : IO Unit := do
  match ← reader.readFrame with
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
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxFrameBytes
  serve reader (← IO.getStdout) .cold

end Zcash.Runtime.Historical.Main

def main (args : List String) : IO Unit := Zcash.Runtime.Historical.Main.run args
