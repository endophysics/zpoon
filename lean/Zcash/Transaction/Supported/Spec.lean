import Zcash.Transaction.Envelope.Spec
import Zcash.Transaction.EffectiveV2.Spec
import Zcash.Transaction.Legacy.Spec
import Zcash.Transaction.V1.Spec
import Zcash.Transaction.V3.Spec

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields (Cursor Span DecodeError)

/-- The selected body layouts that this package represents. -/
inductive BodyFormat where
  | v1
  | effectiveV2
  | v3
  deriving DecidableEq, Repr

/-- A complete envelope selects a supported body only with its retained original
version word and, when present, its retained version-group identifier. -/
def BodyFormat.Source (format : BodyFormat) (envelope : Envelope.Value) : Prop :=
  match format with
  | .v1 => envelope.groupId = none ∧ V1.SelectsV1 envelope.version
  | .effectiveV2 => envelope.groupId = none ∧ EffectiveV2.SelectsEffectiveV2 envelope.version
  | .v3 => ∃ groupId, envelope.groupId = some groupId ∧ V3.SelectsV3 envelope.version groupId

instance (format : BodyFormat) (envelope : Envelope.Value) : Decidable (format.Source envelope) := by
  cases format <;> unfold BodyFormat.Source <;> infer_instance

/-- The lossless union of each supported transaction body. -/
inductive View where
  | legacy (body : Legacy.View)
  | v3 (body : V3.View)
  deriving DecidableEq

inductive Value where
  | legacy (body : Legacy.Value)
  | v3 (body : V3.Value)
  deriving DecidableEq

/-- Envelope parsing, unsupported complete envelopes, and selected body failures
remain distinct.  An unsupported body has no claimed endpoint. -/
inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | v1 (error : V1.Error)
  | effectiveV2 (error : EffectiveV2.Error)
  | v3 (error : V3.Error)
  | trailingBytes
  deriving DecidableEq, Repr

namespace View

def cursor : View → Cursor
  | .legacy body => body.cursor
  | .v3 body => body.cursor

def span : View → Span
  | .legacy body => body.span
  | .v3 body => body.span

def version : View → VersionWord.Word
  | .legacy body => body.version
  | .v3 body => body.version

def groupId : View → Option UInt32
  | .legacy _ => none
  | .v3 body => some body.groupId

def expiryHeight : View → Option UInt32
  | .legacy _ => none
  | .v3 body => some body.expiryHeight

def inputs : View → List Transparent.Wire.InputView
  | .legacy body => body.inputs
  | .v3 body => body.inputs

def outputs : View → List Transparent.Wire.OutputView
  | .legacy body => body.outputs
  | .v3 body => body.outputs

def lockTime : View → UInt32
  | .legacy body => body.lockTime
  | .v3 body => body.lockTime

def next (view : View) : Cursor := { view.cursor with position := view.span.stop }

def withCursor (view : View) (replacement : Cursor) : View :=
  match view with
  | .legacy body => .legacy (body.withCursor replacement)
  | .v3 body => .v3 (body.replaceSource replacement)

def replaceSource (view : View) (bytes : ByteArray) (limit : Nat) : View :=
  view.withCursor { view.cursor with bytes, limit }

def materialize : View → Value
  | .legacy body => .legacy body.materialize
  | .v3 body => .v3 body.materialize

@[simp] theorem withCursor_cursor (view : View) (replacement : Cursor) :
    (view.withCursor replacement).cursor = replacement := by
  cases view with
  | legacy body => exact Legacy.View.withCursor_cursor body replacement
  | v3 body => rfl

@[simp] theorem withCursor_span (view : View) (replacement : Cursor) :
    (view.withCursor replacement).span = view.span := by
  cases view with
  | legacy body => exact Legacy.View.withCursor_span body replacement
  | v3 body => rfl

end View

/-- This union has no independent native parser relation: it is exactly the
source relation of the selected body. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  match view with
  | .legacy body => Legacy.ViewWireSpec cursor body next
  | .v3 body => V3.ViewWireSpec cursor body next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

def Value.WellFormed : Value → Prop
  | .legacy body => body.WellFormed
  | .v3 body => body.WellFormed

instance (value : Value) : Decidable value.WellFormed := by
  cases value <;> unfold Value.WellFormed <;> infer_instance

end Zcash.Transaction.Supported
