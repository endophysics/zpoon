module

public import Zcash.Block.Supported.Exec
public import Zcash.Transaction.AuthorizationCommitment.V6.Exec
public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Transaction.V6.Exec
public import Zcash.Validation.Historical.V6ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V6ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Transaction
open Zcash.Validation.Historical.V6Projection

inductive Error where
  | wire (error : V6.Error)
  | block (error : Zcash.Block.Supported.Error)
  | guard (error : GuardError)
  | notV6Occurrence
  deriving DecidableEq, Repr

/-- Install the two separately computed source roles without re-extracting the
transaction interval to feed a callback. -/
def computed (hash : Interpretation) (view : V6.View) (admission : DTOAdmission (fields view)) : Transaction :=
  assembleDigests (fields view) admission (hash32 (Identity.V6.digest hash view).raw)
    (hash32 (AuthorizationCommitment.V6.digest hash view).raw)

def fromView (hash : Interpretation) (view : V6.View) : Except Error Transaction := do
  let admission ← (checkAdmission (fields view)).mapError Error.guard
  pure (computed hash view admission.down)

def decodeExact (hash : Interpretation) (cursor : Cursor) : Except Error (Transaction × V6.View) := do
  let view ← (V6.decodeExact cursor).mapError Error.wire
  pure (← fromView hash view, view)

/-- Select the original transaction, not a search for byte-equal contents. -/
def computedAt (hash : Interpretation) (block : Zcash.Block.Supported.View) (index : Nat) :
    Except Error (Transaction × V6.View) := do
  let some (_, body) := bodyAt block index | throw .notV6Occurrence
  pure (← fromView hash body.view, body.view)

def decodeBlockAt (hash : Interpretation) (raw : ByteArray) (index : Nat) :
    Except Error (Transaction × V6.View) := do
  let block ← (Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩).mapError Error.block
  computedAt hash block index

end Zcash.Validation.Historical.V6ComputedProjection
