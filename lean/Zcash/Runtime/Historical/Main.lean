module

import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.Historical.History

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


private partial def serveWith
    (process : Worker → String → IO (Worker × FrameOutput))
    (reader : Frames.Reader) (stdout : IO.FS.Stream) (worker : Worker) : IO Unit := do
  match ← reader.readFrame with
  | .error reason =>
      writeJson stdout (Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "operational"), ("reason", reason)])
      serveWith process reader stdout worker
  | .ok none => pure ()
  | .ok (some line) =>
      let (next, output) ← process worker line
      writeOutput stdout output
      match next with
      | .closed => pure ()
      | _ => serveWith process reader stdout next

def serve (reader : Frames.Reader) (stdout : IO.FS.Stream) (worker : Worker) : IO Unit :=
  serveWith (fun worker line => pure (processLine worker line)) reader stdout worker

/-- Persistent state starts cold and can be initialized only from a
profile-bound genesis request; no snapshot import command exists. -/
def run (args : List String) : IO Unit := do
  if !args.isEmpty then
    IO.eprintln "historical_worker takes no command-line arguments"
    IO.Process.exit 2
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxFrameBytes
  let stdout ← IO.getStdout
  match ← IO.getEnv "ZPOON_HISTORY_BLAKE2B" with
  | none => serve reader stdout .cold
  | some path =>
    if !(System.FilePath.mk path).isAbsolute then
      IO.eprintln "ZPOON_HISTORY_BLAKE2B must name an absolute primitive executable path"
      IO.Process.exit 2
    let backend ← History.Backend.create path
    try
      serveWith (processLineWith (History.finalize backend)) reader stdout .cold
    finally
      backend.stop

end Zcash.Runtime.Historical.Main

public def main (args : List String) : IO Unit := Zcash.Runtime.Historical.Main.run args
