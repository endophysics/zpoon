import Zcash.Encoding.Fields.CompositionExec
import Zcash.Header.Wire.Spec
import Zcash.Transaction.V1.Exec

namespace Zcash.Header.Wire

open Zcash.Encoding.Fields
open Zcash.Types


/-- Decode the raw header prefix.  This decoder deliberately does not perform
profile-specific Equihash, version, target, or commitment checks. -/
def decodePrefix (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (rawVersion, afterVersion) ← Zcash.Transaction.V1.readUInt32 cursor
  let (parentHash, afterParent) ← Zcash.Transaction.V1.readHash32 afterVersion
  let (merkleRoot, afterMerkle) ← Zcash.Transaction.V1.readHash32 afterParent
  let (commitment, afterCommitment) ← Zcash.Transaction.V1.readHash32 afterMerkle
  let (time, afterTime) ← Zcash.Transaction.V1.readUInt32 afterCommitment
  let (nBits, afterBits) ← Zcash.Transaction.V1.readUInt32 afterTime
  let (nonce, afterNonce) ← readBytes 32 afterBits
  let (solutionLength, afterLength) ← readCompactSize64 afterNonce
  let (solution, next) ← readBytes solutionLength afterLength
  let view : View :=
    { cursor
      span := { start := cursor.position, stop := next.position }
      rawVersion
      parentHash
      merkleRoot
      commitment
      time
      nBits
      nonce
      solution }
  pure (view, next)

/-- Decode exactly one header in the supplied bounded view. -/
def decodeExact (cursor : Cursor) : Except DecodeError View := do
  let (view, next) ← decodePrefix cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

/-- Append opaque bytes after an existing accumulator without making an
intermediate copy of the accumulator. -/
def appendBytes (out bytes : ByteArray) : ByteArray :=
  out.fastAppend bytes

/-- Append a value to an existing raw-header accumulator. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := Zcash.Transaction.V1.appendUInt32 out value.rawVersion
  let out := Hash32.appendWireBytes out value.parentHash
  let out := Hash32.appendWireBytes out value.merkleRoot
  let out := Hash32.appendWireBytes out value.commitment
  let out := Zcash.Transaction.V1.appendUInt32 out value.time
  let out := Zcash.Transaction.V1.appendUInt32 out value.nBits
  let out := appendBytes out value.nonce
  let out := appendCompactSize64 out value.solution.size
  appendBytes out value.solution

/-- Canonically encode a raw-header value if its CompactSize length is in range. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Header.Wire
