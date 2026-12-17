module

public import Zcash.Encoding.Words.Spec
public import Zcash.Encoding.Fields.Exec

@[expose] public section

namespace Zcash.Encoding.Words

open Zcash.Encoding.Fields Zcash.Types

/-- Read an unsigned four-byte field without truncating it to a host integer. -/
def readUInt32 (cursor : Cursor) : Except DecodeError (UInt32 × Cursor) := do
  let (value, next) ← readLE 4 cursor
  pure (UInt32.ofNat value, next)

/-- Read the raw little-endian 32-byte identity directly to `Hash32`. -/
def readHash32 (cursor : Cursor) : Except DecodeError (Hash32 × Cursor) := do
  let (value, next) ← readLE 32 cursor
  pure (BitVec.ofNat 256 value, next)

/-- Append one unsigned four-byte wire word. -/
def appendUInt32 (out : ByteArray) (value : UInt32) : ByteArray :=
  appendLE out 4 value.toNat

end Zcash.Encoding.Words
