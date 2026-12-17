module

public import Zcash.Runtime.Binary

public section

namespace Zcash.Runtime.FileWorker

abbrev ProtocolError := Zcash.Runtime.Binary.ProtocolError

/-- Native mutation hook: all worker rule decisions pass through this pure function. -/
def processWith (checker : Zcash.Transaction.BlockView → Zcash.Transaction.LayoutResult) (input : ByteArray) :
    Except ProtocolError ByteArray :=
  Zcash.Runtime.Binary.processWith checker input

private def readChunkBytes : Nat := 65_536

/--
Read no more than the requested fuel. The caller supplies `maxFileBytes + 1`,
so a returned final byte is the oversized-file sentinel rather than an
unbounded allocation. Short reads recurse; an empty read is EOF.
-/
private def readBoundedLoop (handle : IO.FS.Handle) : Nat → ByteArray → IO ByteArray
  | 0, accumulated => pure accumulated
  | fuel + 1, accumulated => do
      let requested := Nat.min readChunkBytes (fuel + 1)
      let chunk ← handle.read requested.toUSize
      match chunk.size with
      | 0 => pure accumulated
      | count + 1 =>
          if fuel + 1 < count + 1 then
            -- `Handle.read` promises no more than `requested`; this defensive
            -- branch still returns the cap sentinel if a platform violates it.
            pure (accumulated ++ chunk.extract 0 (fuel + 1))
          else
            readBoundedLoop handle (fuel - count) (accumulated ++ chunk)
termination_by fuel _ => fuel

decreasing_by omega

private def readRequestFile (maxFileBytes : Nat) (path : String) : IO ByteArray :=
  IO.FS.withFile path .read fun handle =>
    readBoundedLoop handle (maxFileBytes + 1) ByteArray.empty

private def writeFreshResponse (path : String) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile path .writeNew fun handle => do
    handle.write bytes
    handle.flush

private def protocolFailure (error : ProtocolError) : IO Unit := do
  IO.eprintln ("BZC_PROTOCOL: " ++ error.message)
  IO.Process.exit 2

private def ioFailure (message : String) : IO Unit := do
  IO.eprintln ("BZC_IO: " ++ message)
  IO.Process.exit 3

/-- Bounded fresh-file worker effects shared by the independently framed pure protocols. -/
def mainBytesWith (maxFileBytes : Nat) (process : ByteArray → Except ProtocolError ByteArray)
    (args : List String) : IO Unit :=
  match args with
  | [inputPath, outputPath] =>
      try
        let request ← readRequestFile maxFileBytes inputPath
        match process request with
        | .error error => protocolFailure error
        | .ok response => writeFreshResponse outputPath response
      catch _ => ioFailure "file effect failed"
  | _ => ioFailure "expected input and fresh output paths"

/-- Worker CLI implementation shared by the layout worker and native-only controls. -/
def mainWith (checker : Zcash.Transaction.BlockView → Zcash.Transaction.LayoutResult) (args : List String) : IO Unit :=
  mainBytesWith Zcash.Runtime.Binary.maxFileBytes (processWith checker) args

end Zcash.Runtime.FileWorker
