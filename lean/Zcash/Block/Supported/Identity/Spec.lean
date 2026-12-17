module

public import Zcash.Block.Supported.Spec
public import Zcash.Commitments.TransactionMerkle.Spec
public import Zcash.Transaction.Identity.PreV5.Spec

@[expose] public section

namespace Zcash.Block.Supported.Identity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- The complete source extent of one framed transaction, bounded at its
independently parsed endpoint. -/
def transactionCursor (view : Zcash.Transaction.Supported.View) : Cursor :=
  { view.cursor with limit := view.span.stop }

/-- Restrict a transaction view to its exact original frame without
reserializing any field. -/
def transactionView (view : Zcash.Transaction.Supported.View) :
    Zcash.Transaction.Supported.View :=
  view.withCursor (transactionCursor view)

/-- Every transaction occurrence must remain in the historical SHA-256d
identity capability domain. -/
def IdentityDomain : List Zcash.Transaction.Supported.View → Prop
  | [] => True
  | view :: views =>
      Zcash.Transaction.Identity.PreV5.IdentityDomain view ∧ IdentityDomain views

def identityDomainDecidable :
    (views : List Zcash.Transaction.Supported.View) → Decidable (IdentityDomain views)
  | [] => .isTrue True.intro
  | view :: views =>
      match (inferInstance :
          Decidable (Zcash.Transaction.Identity.PreV5.IdentityDomain view)),
        identityDomainDecidable views with
      | .isTrue head, .isTrue tail => .isTrue ⟨head, tail⟩
      | .isFalse head, _ => .isFalse fun domain => head domain.1
      | _, .isFalse tail => .isFalse fun domain => tail domain.2

instance (views : List Zcash.Transaction.Supported.View) : Decidable (IdentityDomain views) :=
  identityDomainDecidable views

/-- Block identity errors distinguish malformed framing from a fully framed
representation outside the historical transaction-identity domain. -/
inductive Error where
  | wire (error : Zcash.Block.Supported.Error)
  | unsupportedIdentity
  deriving DecidableEq, Repr

/-- One identity witness per source transaction, in the original framed order.
Each leaf is tied to the full original span of that occurrence and remains
inside the historical identity domain. -/
inductive Leaves (sha : Interpretation) : List Zcash.Transaction.Supported.View → List Hash32 → Prop where
  | nil : Leaves sha [] []
  | cons {view views id ids} :
      Zcash.Transaction.Identity.PreV5.IdentityDomain view →
      Zcash.Transaction.Identity.PreV5.Identity sha (view.span.extract view.cursor.bytes) id →
      Leaves sha views ids →
      Leaves sha (view :: views) (id :: ids)

/-- The public, separately observable result of supported transaction identity
and transaction-tree construction. Duplicate IDs are intentionally separate
from the pinned historical tail-mutation observation. -/
structure Result where
  ids : List Hash32
  root : Hash32
  mutated : Bool
  matchesHeader : Bool
  duplicateIds : Bool

/-- Independent source meaning of the complete supported-byte path. The tree
relation receives the leaves in source order; no caller supplies a span, leaf,
or tree result to the executable path. -/
def Source (sha : Interpretation) (cursor : Cursor) (result : Result)
    (view : Zcash.Block.Supported.View) : Prop :=
  Zcash.Block.Supported.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
    Leaves sha view.transactions result.ids ∧
    Zcash.Commitments.TransactionMerkle.TreeSpec sha result.ids ⟨result.root, result.mutated⟩ ∧
    result.matchesHeader = decide (result.root = view.header.merkleRoot) ∧
    (result.duplicateIds = true ↔ ¬ result.ids.Nodup)

end Zcash.Block.Supported.Identity
