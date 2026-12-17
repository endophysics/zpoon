module

public import Zcash.Encoding.Fields.CompositionSpec

@[expose] public section

namespace Zcash.Transaction.JoinSplitAuthorization

open Zcash.Encoding.Fields

/-- The single transaction-level authorization tail following nonempty Sprout
JoinSplits.  Both fields remain exact source ranges until materialized. -/
structure AuthorizationView where
  publicKey : Span
  signature : Span
deriving DecidableEq

/-- Materialized JoinSplit authorization bytes. -/
structure AuthorizationValue where
  publicKey : ByteArray
  signature : ByteArray
deriving DecidableEq

/-- A transaction-level authorization is wire-representable exactly at its two
fixed protocol widths. -/
def AuthorizationValue.WellFormed (authorization : AuthorizationValue) : Prop :=
  authorization.publicKey.size = 32 ∧ authorization.signature.size = 64

instance (authorization : AuthorizationValue) : Decidable authorization.WellFormed :=
  inferInstanceAs (Decidable (authorization.publicKey.size = 32 ∧
    authorization.signature.size = 64))

namespace AuthorizationView

def materialize (bytes : ByteArray) (authorization : AuthorizationView) : AuthorizationValue :=
  { publicKey := authorization.publicKey.extract bytes
    signature := authorization.signature.extract bytes }

end AuthorizationView

/-- Independent fixed-width source grammar for the conditional authorization. -/
def AuthorizationWireSpec (cursor : Cursor) (authorization : AuthorizationView)
    (next : Cursor) : Prop :=
  ∃ afterPublicKey,
    BytesSpec 32 cursor authorization.publicKey afterPublicKey ∧
    BytesSpec 64 afterPublicKey authorization.signature next

/-- The authorization is present exactly when the JoinSplit vector is nonempty.
The zero-JoinSplit alternative consumes no bytes at all. -/
def AuthorizationOptionWireSpec (cursor : Cursor) (joinSplits : List α)
    (authorization : Option AuthorizationView) (next : Cursor) : Prop :=
  match joinSplits, authorization with
  | [], none => next = cursor
  | _ :: _, some tail => AuthorizationWireSpec cursor tail next
  | _, _ => False

/-- One transaction-level authorization is required exactly for nonempty
JoinSplit lists; when present, both opaque fields must have their fixed widths. -/
def AuthorizationWellFormed {α : Type} (joinSplits : List α)
    (authorization : Option AuthorizationValue) : Prop :=
  match joinSplits, authorization with
  | [], none => True
  | _ :: _, some tail => tail.WellFormed
  | _, _ => False

instance {α : Type} (joinSplits : List α) (authorization : Option AuthorizationValue) :
    Decidable (AuthorizationWellFormed joinSplits authorization) := by
  cases joinSplits <;> cases authorization <;> unfold AuthorizationWellFormed <;> infer_instance

end Zcash.Transaction.JoinSplitAuthorization
