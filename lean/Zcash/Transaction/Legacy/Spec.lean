module

public import Zcash.Transaction.EffectiveV2.Spec
public import Zcash.Transaction.V1.Spec

@[expose] public section

namespace Zcash.Transaction.Legacy

open Zcash.Encoding.Fields (Cursor Span DecodeError)

/-- The supported legacy body layouts. The children retain the actual word. -/
inductive View where
  | v1 (body : V1.View)
  | effectiveV2 (body : EffectiveV2.View)
  deriving DecidableEq

inductive Value where
  | v1 (body : V1.Value)
  | effectiveV2 (body : EffectiveV2.Value)
  deriving DecidableEq

inductive Error where
  | malformed (error : DecodeError)
  | unsupportedVersion (word : VersionWord.Word)
  | v1 (error : V1.Error)
  | effectiveV2 (error : EffectiveV2.Error)
  deriving DecidableEq, Repr

namespace View

def cursor : View → Cursor
  | .v1 body => body.cursor
  | .effectiveV2 body => body.cursor

def span : View → Span
  | .v1 body => body.span
  | .effectiveV2 body => body.span

def version : View → VersionWord.Word
  | .v1 body => body.version
  | .effectiveV2 body => body.version

def inputs : View → List Transparent.Wire.InputView
  | .v1 body => body.inputs
  | .effectiveV2 body => body.inputs

def outputs : View → List Transparent.Wire.OutputView
  | .v1 body => body.outputs
  | .effectiveV2 body => body.outputs

def lockTime : View → UInt32
  | .v1 body => body.lockTime
  | .effectiveV2 body => body.lockTime

def next (view : View) : Cursor := { view.cursor with position := view.span.stop }

def withCursor (view : View) (replacement : Cursor) : View :=
  match view with
  | .v1 body => .v1 { body with cursor := replacement }
  | .effectiveV2 body => .effectiveV2 { body with cursor := replacement }

def replaceSource (bytes : ByteArray) (limit : Nat) (view : View) : View :=
  view.withCursor { view.cursor with bytes, limit }

def materialize : View → Value
  | .v1 body => .v1 body.materialize
  | .effectiveV2 body => .effectiveV2 body.materialize

@[simp] theorem withCursor_cursor (view : View) (replacement : Cursor) :
    (view.withCursor replacement).cursor = replacement := by cases view <;> rfl

@[simp] theorem withCursor_span (view : View) (replacement : Cursor) :
    (view.withCursor replacement).span = view.span := by cases view <;> rfl

end View

/-- The union grammar is the independent relation of the selected body, not a
native parse and not an assumption about transaction-version admission. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  match view with
  | .v1 body => V1.ViewWireSpec cursor body next
  | .effectiveV2 body => EffectiveV2.ViewWireSpec cursor body next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

def Value.WellFormed : Value → Prop
  | .v1 body => body.WellFormed
  | .effectiveV2 body => body.WellFormed

instance (value : Value) : Decidable value.WellFormed := by
  cases value <;> unfold Value.WellFormed <;> infer_instance

end Zcash.Transaction.Legacy
