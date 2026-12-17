module

public import Zcash.Transaction.Identity.PreV5.Spec
public import Zcash.Transaction.Supported.Exec

@[expose] public section

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- Failures at the identity capability boundary are distinct from malformed
or unsupported transaction wire input. -/
inductive Error where
  | wire (error : Supported.Error)
  | unsupportedIdentity
  deriving DecidableEq, Repr

/-- Calculate a pre-V5 identity only after the caller has established the
representation-based capability boundary. -/
def fromView (sha : Interpretation) (view : Supported.View)
    (_ : IdentityDomain view) : Hash32 :=
  identify sha (view.span.extract view.cursor.bytes)

/-- Decode one exact selected transaction, then reject representations outside
the historical SHA-256d identity domain before exposing an identity. -/
def decodeExact (sha : Interpretation) (cursor : Cursor) :
    Except Error (Hash32 × Supported.View) :=
  match Supported.decodeExact cursor with
  | .error error => .error (.wire error)
  | .ok view =>
      if domain : IdentityDomain view then
        .ok (fromView sha view domain, view)
      else
        .error .unsupportedIdentity

end Zcash.Transaction.Identity.PreV5
