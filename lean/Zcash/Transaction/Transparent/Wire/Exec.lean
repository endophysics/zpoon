module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Transaction.Transparent.Wire.Spec

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- Read one raw transparent input, keeping its script as a source span. -/
def readInput (cursor : Cursor) : Except DecodeError (InputView × Cursor) := do
  let (hash, afterHash) ← readHash32 cursor
  let (index, afterIndex) ← readUInt32 afterHash
  let (scriptSig, afterScript) ← readVarBytes afterIndex
  let (sequence, next) ← readUInt32 afterScript
  pure ({ previousOutput := { hash, index }, scriptSig, sequence }, next)

/-- Read one raw transparent output using the reusable raw framing reader, never the
monetary- or standalone-script-checked output wrapper. -/
def readOutput (cursor : Cursor) : Except DecodeError (OutputView × Cursor) := do
  let output ← readRawOutput cursor
  pure ({ value := output.value, scriptPubKey := output.script }, output.next)

/-- Append one transparent input into an existing wire accumulator. -/
def appendInput (out : ByteArray) (input : Input) : ByteArray :=
  let out := Hash32.appendWireBytes out input.previousOutput.hash
  let out := appendUInt32 out input.previousOutput.index
  let out := appendVarBytes out input.scriptSig
  appendUInt32 out input.sequence

/-- Append one raw transparent output into an existing wire accumulator. -/
def appendOutput (out : ByteArray) (output : Output) : ByteArray :=
  let out := appendI64 out output.value
  appendVarBytes out output.scriptPubKey

end Zcash.Transaction.Transparent.Wire
