module

public import Zcash.Primitives.Sha256.Spec
public import Zcash.Transaction.Supported.Spec

@[expose] public section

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
V5 and V6 have separate identity constructions and are excluded here. -/
def IdentityDomain : Supported.View → Prop
  | .legacy _ => True
  | .v3 _ => True
  | .v4 _ => True
  | .v5 _ => False
  | .v6 _ => False

instance (view : Supported.View) : Decidable (IdentityDomain view) := by
  cases view with
  | legacy _ => exact .isTrue True.intro
  | v3 _ => exact .isTrue True.intro
  | v4 _ => exact .isTrue True.intro
  | v5 _ => exact .isFalse False.elim
  | v6 _ => exact .isFalse False.elim

/-- The historical SHA-256d identity domain is exactly the positive set of
legacy, V3, and V4 selected representations. -/
theorem identityDomain_iff (view : Supported.View) :
    IdentityDomain view ↔
      (∃ body, view = Supported.View.legacy body) ∨
        (∃ body, view = Supported.View.v3 body) ∨
          ∃ body, view = Supported.View.v4 body := by
  cases view <;> simp [IdentityDomain]

theorem identityDomain_v6 (body : Zcash.Transaction.V6.View) :
    ¬ IdentityDomain (.v6 body : Supported.View) := by
  simp [IdentityDomain]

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
