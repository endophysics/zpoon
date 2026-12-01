import Zcash.Primitives.Sha256.Spec
import Zcash.Transaction.Supported.Spec

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Digest Interpretation)
open Zcash.Types (Hash32)

/-- Two single-SHA applications. The second input is the first digest's raw
bytes; the final bytes are interpreted as a `uint256` in wire order. -/
def Identity (sha : Interpretation) (bytes : ByteArray) (id : Hash32) : Prop :=
  ∃ first second : Digest,
    first = sha bytes ∧ second = sha first.val ∧ Hash32.ofWireBytes second.val = some id

/-- Exactly the supplied bounded source interval, including original version
and group words and every selected representation's authorization fields. -/
def originalBytes (cursor : Cursor) : ByteArray :=
  cursor.bytes.extract cursor.position cursor.limit

/-- Admission to the identity domain is by original representation, not a
height, interpreted numeric version cutoff, or admission validation. -/
def ExactIdentity (sha : Interpretation) (cursor : Cursor) (id : Hash32)
    (view : Supported.View) : Prop :=
  Supported.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    Identity sha (originalBytes cursor) id

end Zcash.Transaction.Identity.PreV5
