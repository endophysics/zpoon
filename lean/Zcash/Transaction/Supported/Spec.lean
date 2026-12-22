module

public import Zcash.Transaction.Envelope.Spec
public import Zcash.Transaction.EffectiveV2.Spec
public import Zcash.Transaction.Legacy.Spec
public import Zcash.Transaction.V1.Spec
public import Zcash.Transaction.V3.Spec
public import Zcash.Transaction.V4.Spec
public import Zcash.Transaction.V5.Spec
public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields (Cursor Span DecodeError)

/-- The selected body layouts that this package represents. -/
inductive BodyFormat where
  | v1
  | effectiveV2
  | v3
  | v4
  | v5
  | v6
  deriving DecidableEq, Repr

/-- A complete envelope selects a supported body only with its retained original
version word and, when present, its retained version-group identifier. -/
def BodyFormat.Source (format : BodyFormat) (envelope : Envelope.Value) : Prop :=
  match format with
  | .v1 => envelope.groupId = none ∧ V1.SelectsV1 envelope.version
  | .effectiveV2 => envelope.groupId = none ∧ EffectiveV2.SelectsEffectiveV2 envelope.version
  | .v3 => ∃ groupId, envelope.groupId = some groupId ∧ V3.SelectsV3 envelope.version groupId
  | .v4 => ∃ groupId, envelope.groupId = some groupId ∧ V4.SelectsV4 envelope.version groupId
  | .v5 => ∃ groupId, envelope.groupId = some groupId ∧ V5.SelectsV5 envelope.version groupId
  | .v6 => ∃ groupId, envelope.groupId = some groupId ∧ V6.SelectsV6 envelope.version groupId

instance (format : BodyFormat) (envelope : Envelope.Value) : Decidable (format.Source envelope) := by
  -- The only possible witness is the retained group ID. Finite-type search
  -- over UInt32 makes even a missing group impractical to decide.
  cases format <;> unfold BodyFormat.Source
  · infer_instance
  · infer_instance
  · exact Option.decidableExistsMem (p := V3.SelectsV3 envelope.version) envelope.groupId
  · exact Option.decidableExistsMem (p := V4.SelectsV4 envelope.version) envelope.groupId
  · exact Option.decidableExistsMem (p := V5.SelectsV5 envelope.version) envelope.groupId
  · exact Option.decidableExistsMem (p := V6.SelectsV6 envelope.version) envelope.groupId

/-- The lossless union of each supported transaction body. -/
inductive View where
  | legacy (body : Legacy.View)
  | v3 (body : V3.View)
  | v4 (body : V4.View)
  | v5 (body : V5.View)
  | v6 (body : V6.View)
  deriving DecidableEq

inductive Value where
  | legacy (body : Legacy.Value)
  | v3 (body : V3.Value)
  | v4 (body : V4.Value)
  | v5 (body : V5.Value)
  | v6 (body : V6.Value)
  deriving DecidableEq

/-- Envelope parsing, unsupported complete envelopes, and selected body failures
remain distinct.  An unsupported body has no claimed endpoint. -/
inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | v1 (error : V1.Error)
  | effectiveV2 (error : EffectiveV2.Error)
  | v3 (error : V3.Error)
  | v4 (error : V4.Error)
  | v5 (error : V5.Error)
  | v6 (error : V6.Error)
  | trailingBytes
  deriving DecidableEq, Repr

namespace View

def cursor : View → Cursor
  | .legacy body => body.cursor
  | .v3 body => body.cursor
  | .v4 body => body.cursor
  | .v5 body => body.cursor
  | .v6 body => body.cursor

def span : View → Span
  | .legacy body => body.span
  | .v3 body => body.span
  | .v4 body => body.span
  | .v5 body => body.span
  | .v6 body => body.span

def version : View → VersionWord.Word
  | .legacy body => body.version
  | .v3 body => body.version
  | .v4 body => body.version
  | .v5 body => body.version
  | .v6 body => body.version

def groupId : View → Option UInt32
  | .legacy _ => none
  | .v3 body => some body.groupId
  | .v4 body => some body.groupId
  | .v5 body => some body.groupId
  | .v6 body => some body.groupId

def expiryHeight : View → Option UInt32
  | .legacy _ => none
  | .v3 body => some body.expiryHeight
  | .v4 body => some body.expiryHeight
  | .v5 body => some body.expiryHeight
  | .v6 body => some body.expiryHeight

def inputs : View → List Transparent.Wire.InputView
  | .legacy body => body.inputs
  | .v3 body => body.inputs
  | .v4 body => body.inputs
  | .v5 body => body.inputs
  | .v6 body => body.inputs

def outputs : View → List Transparent.Wire.OutputView
  | .legacy body => body.outputs
  | .v3 body => body.outputs
  | .v4 body => body.outputs
  | .v5 body => body.outputs
  | .v6 body => body.outputs

def lockTime : View → UInt32
  | .legacy body => body.lockTime
  | .v3 body => body.lockTime
  | .v4 body => body.lockTime
  | .v5 body => body.lockTime
  | .v6 body => body.lockTime

def next (view : View) : Cursor := { view.cursor with position := view.span.stop }

def withCursor (view : View) (replacement : Cursor) : View :=
  match view with
  | .legacy body => .legacy (body.withCursor replacement)
  | .v3 body => .v3 (body.replaceSource replacement)
  | .v4 body => .v4 (body.replaceSource replacement)
  | .v5 body => .v5 (body.replaceSource replacement)
  | .v6 body => .v6 (body.replaceSource replacement)

def replaceSource (view : View) (bytes : ByteArray) (limit : Nat) : View :=
  view.withCursor { view.cursor with bytes, limit }

def materialize : View → Value
  | .legacy body => .legacy body.materialize
  | .v3 body => .v3 body.materialize
  | .v4 body => .v4 body.materialize
  | .v5 body => .v5 body.materialize
  | .v6 body => .v6 body.materialize

@[simp] theorem withCursor_cursor (view : View) (replacement : Cursor) :
    (view.withCursor replacement).cursor = replacement := by
  cases view with
  | legacy body => exact Legacy.View.withCursor_cursor body replacement
  | v3 body => rfl
  | v4 body => rfl
  | v5 body => rfl
  | v6 body => rfl

@[simp] theorem withCursor_span (view : View) (replacement : Cursor) :
    (view.withCursor replacement).span = view.span := by
  cases view with
  | legacy body => exact Legacy.View.withCursor_span body replacement
  | v3 body => rfl
  | v4 body => rfl
  | v5 body => rfl
  | v6 body => rfl

end View

def View.fromV1 (view : V1.View) : View := .legacy (.v1 view)

def View.fromEffectiveV2 (view : EffectiveV2.View) : View := .legacy (.effectiveV2 view)

def View.fromV3 (view : V3.View) : View := .v3 view

def View.fromV4 (view : V4.View) : View := .v4 view

def View.fromV5 (view : V5.View) : View := .v5 view

/-- Embed a selected ZIP 229 representation without changing its source
coordinates or physical fields. -/
def View.fromV6 (view : V6.View) : View := .v6 view

def Value.fromV1 (value : V1.Value) : Value := .legacy (.v1 value)

def Value.fromEffectiveV2 (value : EffectiveV2.Value) : Value := .legacy (.effectiveV2 value)

def Value.fromV3 (value : V3.Value) : Value := .v3 value

def Value.fromV4 (value : V4.Value) : Value := .v4 value

def Value.fromV5 (value : V5.Value) : Value := .v5 value

def Value.fromV6 (value : V6.Value) : Value := .v6 value

/-- This union has no independent native parser relation: it is exactly the
source relation of the selected body. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  match view with
  | .legacy body => Legacy.ViewWireSpec cursor body next
  | .v3 body => V3.ViewWireSpec cursor body next
  | .v4 body => V4.ViewWireSpec cursor body next
  | .v5 body => V5.ViewWireSpec cursor body next
  | .v6 body => V6.ViewWireSpec cursor body next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

def Value.WellFormed : Value → Prop
  | .legacy body => body.WellFormed
  | .v3 body => body.WellFormed
  | .v4 body => body.WellFormed
  | .v5 body => body.WellFormed
  | .v6 body => body.WellFormed

instance (value : Value) : Decidable value.WellFormed := by
  cases value <;> unfold Value.WellFormed <;> infer_instance

end Zcash.Transaction.Supported
