module

import Zcash.Runtime.NU8ParallelWire
meta import Zcash.Runtime.NU8ParallelWire

open Lean Zcash.Runtime Zcash.Runtime.NU8ParallelWire
open Zcash.Experimental.NU8.Acceptance

private def collect (cap : Nat) (requests : List Json) : IO (Except Failure System.FilePath) :=
  withAdmittedRequests cap some requests <| withShieldedSpool fun dir => do
    let path := dir / "0"
    let raw := String.join (requests.map NU8Framing.line)
    IO.FS.writeFile path raw
    let packet : DiskPacket := .ok ⟨path, raw.utf8ByteSize⟩
    let .ok read ← packet.load | throw (IO.userError "healthy spool record refused")
    unless read == raw do throw (IO.userError "spool record changed")
    return .ok dir

private def requireSpool (out : Except Failure System.FilePath) : IO Unit := do
  let .error (.operation .spool _) := out | throw (IO.userError "expected typed operational spool refusal")

private def checkExtent : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "0"
  IO.FS.writeFile path "abc"
  let packet : DiskPacket := .ok ⟨path, 4⟩
  let read ← packet.load
  let .error "operational" := NU8MixedShieldedWire.evidence (NU8MixedShieldedWire.frames [.null] read).result
    | throw (IO.userError "stored record extent mismatch appeared to be a byte quota")
  pure ()

/-- Run `healthy` with a writable TMPDIR and `denied` with TMPDIR pointing
    to a regular file. Both use production admission and the real temp-directory service. -/
public def main (args : List String) : IO Unit := do
  let first := Json.mkObj [("request", .str "first")]
  let second := Json.mkObj [("request", .str "second")]
  let requests := [first, second]
  let cap := (NU8Framing.line first).utf8ByteSize + (NU8Framing.line second).utf8ByteSize
  -- Each request fits; their sum exceeds the available bytes by exactly one.
  let .error (.quota budget) ← collect (cap - 1) requests
    | throw (IO.userError "expected aggregate request-byte quota")
  unless budget.resource == .checkerBudget && budget.available == some (cap - 1) do
    throw (IO.userError "wrong quota dimension or available byte limit")
  match args with
  | ["healthy"] =>
    let .ok dir ← collect cap requests | throw (IO.userError "exact byte limit or healthy spool refused")
    if ← dir.pathExists then throw (IO.userError "temporary spool was not removed")
    checkExtent
    IO.println "Healthy spool: aggregate byte quota, exact-fit file roundtrip, extent refusal and cleanup passed"
  | ["denied"] =>
    match ← IO.FS.createTempDir.toBaseIO with
    | .error _ => pure ()
    | .ok dir =>
      IO.FS.removeDirAll dir
      throw (IO.userError "test requires actual temporary-directory creation denial")
    requireSpool (← collect cap requests)
    requireSpool (← collect cap [])
    let .error "operational" ← NU8MixedShieldedWire.process {} "unused" (NU8Framing.line first)
      | throw (IO.userError "temporary file failure was not operational at the native transport boundary")
    IO.println "Denied spool: exact-fit and empty requests operational; genuine byte quota remains quota"
  | _ => throw (IO.userError "expected healthy or denied")
