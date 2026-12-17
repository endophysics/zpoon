module

public import Zcash.Transaction.Legacy.Exec
public import Zcash.Validation.Historical.LegacyProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.LegacyProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : Zcash.Transaction.Legacy.Error)
  | outputOrdinalRange
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Derive a historical transaction and its source view from an exact legacy
slice. The returned record uses the explicit C++-compatible Sprout amount
projection; no native fields supply the result. -/
def decodeExact (digest : Digest) (cursor : Cursor) :
    Except Error (Transaction × Zcash.Transaction.Legacy.View) := do
  let view ← (Zcash.Transaction.Legacy.decodeExact cursor).mapError Error.wire
  if bounded : view.outputs.length ≤ UInt32.size then
    pure (fields digest cursor view bounded, view)
  else
    throw .outputOrdinalRange

/-- Compare the complete native record, including absent/default fields, and
return the record derived in Lean. -/
def check (digest : Digest) (cursor : Cursor) (native : Transaction) : Except Error Transaction := do
  let (tx, _) ← decodeExact digest cursor
  if native = tx then pure tx else throw .nativeMismatch

end Zcash.Validation.Historical.LegacyProjection
