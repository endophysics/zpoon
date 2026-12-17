module

public import Zcash.Transaction.V6.Exec
public import Zcash.Validation.Historical.V6ProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6Projection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction

inductive Error where
  | wire (error : V6.Error)
  deriving DecidableEq, Repr

/-- Decode an ID-free body directly from the source-preserving V6 codec. -/
def decodePrefix (cursor : Cursor) : Except Error (Body × Cursor) := do
  let (view, next) ← V6.decodePrefix cursor |>.mapError Error.wire
  pure (fields view, next)

def decodeExact (cursor : Cursor) : Except Error Body := do
  let view ← V6.decodeExact cursor |>.mapError Error.wire
  pure (fields view)

end Zcash.Validation.Historical.V6Projection
