import Zcash.Encoding.Fields.CompositionSpec
import Zcash.Encoding.Words.Spec
import Zcash.Pools.Sprout.Wire.Spec
import Zcash.Transaction.Transparent.Wire.Spec
import Zcash.Transaction.VersionWord.Spec

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding.Fields

/-- The legacy effective-V2 body is selected by every unflagged raw word from
2 through the full lower-31-bit range.  The retained word is never normalized. -/
def SelectsEffectiveV2 (word : VersionWord.Word) : Prop :=
  word.overwintered = false ∧ 2 ≤ word.raw

instance (word : VersionWord.Word) : Decidable (SelectsEffectiveV2 word) :=
  inferInstanceAs (Decidable (word.overwintered = false ∧ 2 ≤ word.raw))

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

/-- The complete value-level effective-V2 transaction representation. -/
structure Value where
  version : VersionWord.Word
  inputs : List Transparent.Wire.Input
  outputs : List Transparent.Wire.Output
  lockTime : UInt32
  joinSplits : List Pools.Sprout.Wire.Value
  authorization : Option AuthorizationValue
deriving DecidableEq

/-- A lossless source view of a complete effective-V2 transaction. -/
structure View where
  cursor : Cursor
  span : Span
  version : VersionWord.Word
  inputs : List Transparent.Wire.InputView
  outputs : List Transparent.Wire.OutputView
  lockTime : UInt32
  joinSplits : List Pools.Sprout.Wire.View
  authorization : Option AuthorizationView
deriving DecidableEq

namespace View

def bytes (view : View) : ByteArray := view.cursor.bytes

def next (view : View) : Cursor :=
  { view.cursor with position := view.span.stop }

def replaceSource (view : View) (replacement : Cursor) : View :=
  { view with cursor := replacement }

/-- Materialize only opaque ranges, retaining the exact parsed scalar fields. -/
def materialize (view : View) : Value :=
  { version := view.version
    inputs := view.inputs.map (Transparent.Wire.InputView.materialize view.bytes)
    outputs := view.outputs.map (Transparent.Wire.OutputView.materialize view.bytes)
    lockTime := view.lockTime
    joinSplits := view.joinSplits.map (Pools.Sprout.Wire.View.materialize view.bytes)
    authorization := view.authorization.map (AuthorizationView.materialize view.bytes) }

end View

/-- Operational allocation/traversal bounds, derived from positive minima by
default.  They are not source-language or consensus count limits. -/
structure Budget where
  inputs : Nat
  outputs : Nat
  joinSplits : Nat
deriving DecidableEq

namespace Budget

def forCursor (cursor : Cursor) : Budget :=
  { inputs := cursor.remaining / 41
    outputs := cursor.remaining / 9
    joinSplits := cursor.remaining / 1802 }

end Budget

/-- Public decode outcomes distinguish malformed bytes, unsupported body words,
and explicit local resource refusal. -/
inductive Error where
  | malformed (error : DecodeError)
  | unsupportedVersion (word : VersionWord.Word)
  | resourceRefused
deriving Repr, DecidableEq

/-- Independent fixed-width source grammar for the conditional authorization. -/
def AuthorizationWireSpec (cursor : Cursor) (authorization : AuthorizationView)
    (next : Cursor) : Prop :=
  ∃ afterPublicKey,
    BytesSpec 32 cursor authorization.publicKey afterPublicKey ∧
    BytesSpec 64 afterPublicKey authorization.signature next

/-- The authorization is present exactly when the JoinSplit vector is nonempty.
The zero-JoinSplit alternative consumes no bytes at all. -/
def AuthorizationOptionWireSpec (cursor : Cursor) (joinSplits : List Pools.Sprout.Wire.View)
    (authorization : Option AuthorizationView) (next : Cursor) : Prop :=
  match joinSplits, authorization with
  | [], none => next = cursor
  | _ :: _, some tail => AuthorizationWireSpec cursor tail next
  | _, _ => False

/-- The independently stated ordered effective-V2 source grammar.  It is
separate from executable parser success and retains the original version word. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterVersion afterInputs afterOutputs afterLockTime afterJoinSplits,
    VersionWord.WireSpec cursor view.version afterVersion ∧
    SelectsEffectiveV2 view.version ∧
    CountedSpec Transparent.Wire.InputWireSpec afterVersion view.inputs afterInputs ∧
    CountedSpec Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
    Zcash.Encoding.Words.UInt32WireSpec afterOutputs view.lockTime afterLockTime ∧
    CountedSpec Pools.Sprout.Wire.ViewWireSpec afterLockTime view.joinSplits afterJoinSplits ∧
    AuthorizationOptionWireSpec afterJoinSplits view.joinSplits view.authorization next

/-- A value is represented by a source view precisely when materializing that
view yields the value. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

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

/-- Value-domain conditions for checked canonical encoding.  In particular the
encoder neither invents nor drops the conditional authorization tail. -/
def Value.WellFormed (value : Value) : Prop :=
  SelectsEffectiveV2 value.version ∧
  value.inputs.length ≤ maxCompactSize64 ∧
  value.outputs.length ≤ maxCompactSize64 ∧
  value.joinSplits.length ≤ maxCompactSize64 ∧
  (∀ input, input ∈ value.inputs → input.WellFormed) ∧
  (∀ output, output ∈ value.outputs → output.WellFormed) ∧
  (∀ joinSplit, joinSplit ∈ value.joinSplits → joinSplit.WellFormed) ∧
  AuthorizationWellFormed value.joinSplits value.authorization

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

end Zcash.Transaction.EffectiveV2
