module

public import Zcash.Transaction.V5.Exec
public import Zcash.Validation.Historical.V5ProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5Projection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : V5.Error)
  deriving DecidableEq, Repr

def decodePrefix (cursor : Cursor) : Except Error (Body × Cursor) := do
  let (view, next) ← V5.decodePrefix cursor |>.mapError Error.wire
  pure (fields view, next)

def decodeExact (cursor : Cursor) : Except Error Body := do
  let view ← V5.decodeExact cursor |>.mapError Error.wire
  pure (fields view)

end Zcash.Validation.Historical.V5Projection
