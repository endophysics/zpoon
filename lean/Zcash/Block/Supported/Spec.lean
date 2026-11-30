import Zcash.Block.Framing.Spec
import Zcash.Block.Legacy.Spec
import Zcash.Transaction.Supported.Spec

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields (Cursor Span)

abbrev View := Framing.View Transaction.Supported.View
abbrev Value := Framing.Value Transaction.Supported.Value
abbrev Error := Framing.Error Transaction.Supported.Error
abbrev ViewWireSpec := Framing.WireSpec Transaction.Supported.ViewWireSpec

def View.materialize (view : View) : Value :=
  Framing.View.materialize Transaction.Supported.View.materialize view

def Value.WellFormed (value : Value) : Prop :=
  Framing.Value.WellFormed Transaction.Supported.Value.WellFormed value

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed Framing.Value.WellFormed
  infer_instance

/-- The original occurrence is derived from the exact complete supported block
frame, rather than from a caller-supplied transaction extent. -/
def Occurs (raw : ByteArray) (index : Nat) (span : Span) : Prop :=
  Framing.Occurs Transaction.Supported.ViewWireSpec Transaction.Supported.View.span raw index span

/-- Embed the old unflagged union without moving its frame or fields. -/
def View.fromLegacy (view : Legacy.View) : View :=
  view.mapElements Transaction.Supported.View.legacy

def Value.fromLegacy (value : Legacy.Value) : Value :=
  value.mapElements Transaction.Supported.Value.legacy

/-- Both legacy bodies remain semantic subsets of the supported union. -/
def View.fromV1 (view : V1.View) : View :=
  View.fromLegacy (Legacy.View.fromV1 view)

def Value.fromV1 (value : V1.Value) : Value :=
  Value.fromLegacy (Legacy.Value.fromV1 value)


end Zcash.Block.Supported
