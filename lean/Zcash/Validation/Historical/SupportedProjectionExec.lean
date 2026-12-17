module

public import Zcash.Transaction.Supported.Exec
public import Zcash.Validation.Historical.SupportedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.SupportedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : Zcash.Transaction.Supported.Error)
  | unsupportedIdentity
  | outputOrdinalRange
  | nativeMismatch

/-- Derive a historical record only for the pre-V5 identity domain, preserving
the explicit C++-compatible Sprout amount interpretation and V4's direct
signed Sapling components. -/
def decodeExact (digest : Digest) (cursor : Cursor) :
    Except Error (Transaction × Zcash.Transaction.Supported.View) := do
  let view ← (Zcash.Transaction.Supported.decodeExact cursor).mapError Error.wire
  if domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view then
    if bounded : view.outputs.length ≤ UInt32.size then
      pure (fields digest cursor view domain bounded, view)
    else
      throw .outputOrdinalRange
  else
    throw .unsupportedIdentity

/-- Compare every retained native field against the independently derived
record, returning that derived record on agreement. -/
def check (digest : Digest) (cursor : Cursor) (native : Transaction) : Except Error Transaction := do
  let (tx, _) ← decodeExact digest cursor
  if native = tx then pure tx else throw .nativeMismatch

end Zcash.Validation.Historical.SupportedProjection
