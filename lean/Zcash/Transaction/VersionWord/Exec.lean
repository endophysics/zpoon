import Zcash.Encoding.Fields.Exec
import Zcash.Transaction.VersionWord.Spec

namespace Zcash.Transaction.VersionWord

open Zcash.Encoding

/-- Read and retain the complete four-byte transaction version word.  Field failures,
including any `Fields.DecodeError.resourceRefused`, remain distinct from body dispatch. -/
def read (cursor : Fields.Cursor) : Except Fields.DecodeError (Word × Fields.Cursor) := do
  let (value, next) ← Fields.readLE 4 cursor
  pure (Word.fromNat value, next)

/-- Append the canonical four-byte little-endian representation of the retained word. -/
def append (out : ByteArray) (word : Word) : ByteArray :=
  Fields.appendLE out 4 word.original.toNat

/-- Select the only body grammar supplied by this package.  Unsupported formats
retain their parsed header, so they cannot be mistaken for malformed fields. -/
def dispatch (word : Word) : Dispatch :=
  if selectsV1 word then .v1 word else .unsupported word

end Zcash.Transaction.VersionWord
