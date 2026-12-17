module

import Zcash.Runtime.Offline.Protocol

namespace Worker.Offline

open Lean Zcash.Runtime.Offline.Protocol

private def writeJson (stream : IO.FS.Stream) (json : Json) : IO Unit := do
  stream.putStr (Json.compress json ++ "\n")
  stream.flush

private def failureAndExit (stdout : IO.FS.Stream) (failure : DecodeFailure) : IO α := do
  let reason := match failure with
    | .adapter reason | .unsupported reason | .context reason => reason
  writeJson stdout (adapterFailureJson reason)
  IO.Process.exit 2

private structure Reader where
  stream : IO.FS.Stream

-- The host caps encoded LF-free bodies before writing. A stdio chunk read can
-- wait for its full requested size even after a newline, deadlocking both
-- semantic phases; getLine completes as soon as the newline arrives.
private def readFrame (reader : Reader) :
    IO (Except DecodeFailure (Option (String × Reader))) := do
  let line ← reader.stream.getLine
  if line.isEmpty then
    return .ok none
  let bytes := line.toUTF8
  if maxFrameBytes + 1 < bytes.size then
    return .error (.adapter "frame exceeds operational limit")
  if line.back != '\n' then
    return .error (.adapter "truncated request frame")
  match String.fromUTF8? (bytes.extract 0 (bytes.size - 1)) with
  | none => pure (.error (.adapter "request is not valid UTF-8"))
  | some body => pure (.ok (some (body, reader)))

private def awaitEnd (reader : Reader) : IO Unit := do
  match ← readFrame reader with
  | .ok none => pure ()
  | .ok (some _) =>
      IO.eprintln "offline_worker received an extra request"
      IO.Process.exit 2
  | .error _ =>
      IO.eprintln "offline_worker received a malformed extra request"
      IO.Process.exit 2

/-- LF is transport-only: the worker validates one terminator and passes the
bounded LF-free body to the imported pure codec, which owns both semantic phases. -/
def run (args : List String) : IO Unit := do
  if !args.isEmpty then
    IO.eprintln "offline_worker takes no command-line arguments"
    IO.Process.exit 2
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let first ← readFrame { stream := stdin }
  let (first, reader) ← match first with
    | .ok (some value) => pure value
    | .ok none => failureAndExit stdout (.adapter "truncated request stream")
    | .error failure => failureAndExit stdout failure
  let pending : Pending ← match prepareLine first with
    | .error (json, code) =>
        writeJson stdout json
        awaitEnd reader
        IO.Process.exit code
    | .ok (pending, json) =>
        writeJson stdout json
        pure pending
  let second ← readFrame reader
  let (second, reader) ← match second with
    | .ok (some value) => pure value
    | .ok none => failureAndExit stdout (.adapter "truncated request stream")
    | .error failure => failureAndExit stdout failure
  let (json, code) := finalizeLine pending second
  writeJson stdout json
  awaitEnd reader
  if code != 0 then IO.Process.exit code

end Worker.Offline

public def main (args : List String) : IO Unit := Worker.Offline.run args
