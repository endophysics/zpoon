import Zcash.Transaction.Supported.Exec
import Zcash.Validation.Historical.SupportedProjectionSpec

namespace Zcash.Validation.Historical.SupportedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : Zcash.Transaction.Supported.Error)
  | outputOrdinalRange
  | nativeMismatch
  deriving DecidableEq, Repr

/-- Derive a historical record and exact selected-format source view. The
record is constructed in Lean with the explicit C++-compatible Sprout amount
interpretation and V4's direct signed Sapling components. -/
def decodeExact (digest : Digest) (cursor : Cursor) :
    Except Error (Transaction × Zcash.Transaction.Supported.View) := do
  let view ← (Zcash.Transaction.Supported.decodeExact cursor).mapError Error.wire
  if bounded : view.outputs.length ≤ UInt32.size then
    pure (fields digest cursor view bounded, view)
  else
    throw .outputOrdinalRange

/-- Compare every retained native field against the independently derived
record, returning that derived record on agreement. -/
def check (digest : Digest) (cursor : Cursor) (native : Transaction) : Except Error Transaction := do
  let (tx, _) ← decodeExact digest cursor
  if native = tx then pure tx else throw .nativeMismatch

end Zcash.Validation.Historical.SupportedProjection
