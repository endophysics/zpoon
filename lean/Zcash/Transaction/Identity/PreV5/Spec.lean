import Zcash.Primitives.Sha256.Spec
import Zcash.Transaction.Supported.Spec

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Digest Interpretation)
open Zcash.Types (Hash32)

/-- Neither a reversal nor a text encoding sits between the two hash calls. -/
def doubleDigest (sha : Interpretation) (bytes : ByteArray) : Digest :=
  sha (sha bytes).val

def identify (sha : Interpretation) (bytes : ByteArray) : Hash32 :=
  (doubleDigest sha bytes).toHash32

/-- Two single-SHA applications. The second input is the first digest's raw
bytes; the final bytes are interpreted as a `uint256` in wire order. -/
def Identity (sha : Interpretation) (bytes : ByteArray) (id : Hash32) : Prop :=
  ∃ first second : Digest,
    first = sha bytes ∧ second = sha first.val ∧ Hash32.ofWireBytes second.val = some id

/-- Exactly the original bounded transaction interval, including its original
version and group words. -/
def originalBytes (cursor : Cursor) : ByteArray :=
  cursor.bytes.extract cursor.position cursor.limit

/-- The representations whose transaction identifier is the historical
double-SHA construction. This is intentionally a representation predicate:
an unflagged raw version 5 remains in the legacy/effective-V2 branch. Flagged
V5 has its separate ZIP 244 identity construction. -/
def IdentityDomain : Supported.View → Prop
  | .legacy _ => True
  | .v3 _ => True
  | .v4 _ => True
  | .v5 _ => False

instance (view : Supported.View) : Decidable (IdentityDomain view) := by
  cases view with
  | legacy _ => exact .isTrue True.intro
  | v3 _ => exact .isTrue True.intro
  | v4 _ => exact .isTrue True.intro
  | v5 _ => exact .isFalse False.elim

/-- Every selected representation except a flagged V5 body has the pre-V5 identity role. -/
theorem identityDomain_iff_not_v5 (view : Supported.View) :
    IdentityDomain view ↔ ∀ body, view ≠ Supported.View.v5 body := by
  cases view with
  | legacy body => simp [IdentityDomain]
  | v3 body => simp [IdentityDomain]
  | v4 body => simp [IdentityDomain]
  | v5 body => exact ⟨False.elim, fun excluded => excluded body rfl⟩

@[simp] theorem identityDomain_withCursor (view : Supported.View) (replacement : Cursor) :
    IdentityDomain (view.withCursor replacement) ↔ IdentityDomain view := by
  cases view <;> simp [IdentityDomain, Supported.View.withCursor]

/-- Exactly the supplied bounded source interval, including original version
and group words and every selected representation's authorization fields. -/
def ExactIdentity (sha : Interpretation) (cursor : Cursor) (id : Hash32)
    (view : Supported.View) : Prop :=
  IdentityDomain view ∧
    Supported.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    Identity sha (originalBytes cursor) id

end Zcash.Transaction.Identity.PreV5
