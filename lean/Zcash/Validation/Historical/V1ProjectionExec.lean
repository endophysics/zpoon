module

public import Zcash.Transaction.V1.Exec
public import Zcash.Validation.Historical.V1ProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V1Projection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : V1.Error)
  | outputOrdinalRange
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Derive a historical transaction and its source view from an exact V1 slice.
No native fields are used; the digest receives the original consumed bytes. -/
def decode (digest : Digest) (cursor : Cursor) : Except Error (Transaction × V1.View) := do
  let view ← (V1.decodeExact cursor).mapError Error.wire
  if bounded : view.outputs.length ≤ UInt32.size then
    pure (fields digest cursor view bounded, view)
  else
    throw .outputOrdinalRange

/-- Compare the complete native record, including absent/default fields, and
return the record derived in Lean. Native fields never supply the result. -/
def check (digest : Digest) (cursor : Cursor) (native : Transaction) : Except Error Transaction := do
  let (tx, _) ← decode digest cursor
  if native = tx then pure tx else throw .nativeMismatch

end Zcash.Validation.Historical.V1Projection
