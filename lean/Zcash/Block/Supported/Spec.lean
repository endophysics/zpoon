module

public import Zcash.Block.Framing.Spec
public import Zcash.Block.Legacy.Spec
public import Zcash.Transaction.Supported.Spec

@[expose] public section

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

/-- A current-union transaction that belongs to the pre-V4 component.  The
witness preserves whether it came from the legacy grammar or the V3 grammar. -/
def OldComponent : Transaction.Supported.View → Prop
  | .legacy _ => True
  | .v3 _ => True
  | .v4 _ => False
  | .v5 _ => False
  | .v6 _ => False

/-- The exact source relation for one old component.  It deliberately reuses
the retained legacy and V3 grammars instead of recreating an archived union. -/
def OldComponentWireSpec (cursor : Cursor) (view : Transaction.Supported.View)
    (next : Cursor) : Prop :=
  match view with
  | .legacy body => Transaction.Legacy.ViewWireSpec cursor body next
  | .v3 body => Transaction.V3.ViewWireSpec cursor body next
  | .v4 _ => False
  | .v5 _ => False
  | .v6 _ => False

/-- A generic Framing block made exclusively from retained pre-V4 components. -/
abbrev OldViewWireSpec : Cursor → View → Cursor → Prop :=
  Framing.WireSpec OldComponentWireSpec

/-- Embed the old unflagged union without moving its frame or fields. -/
def View.fromLegacy (view : Legacy.View) : View :=
  view.mapElements Transaction.Supported.View.legacy

def Value.fromLegacy (value : Legacy.Value) : Value :=
  value.mapElements Transaction.Supported.Value.legacy

/-- Each selected transaction grammar embeds without moving any block frame. -/
def View.fromV1 (view : V1.View) : View :=
  view.mapElements Transaction.Supported.View.fromV1

def Value.fromV1 (value : V1.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromV1

def View.fromEffectiveV2
    (view : Framing.View Zcash.Transaction.EffectiveV2.View) : View :=
  view.mapElements Transaction.Supported.View.fromEffectiveV2

def Value.fromEffectiveV2
    (value : Framing.Value Zcash.Transaction.EffectiveV2.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromEffectiveV2

def View.fromV3 (view : Framing.View Zcash.Transaction.V3.View) : View :=
  view.mapElements Transaction.Supported.View.fromV3

def Value.fromV3 (value : Framing.Value Zcash.Transaction.V3.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromV3

def View.fromV4 (view : Framing.View Zcash.Transaction.V4.View) : View :=
  view.mapElements Transaction.Supported.View.fromV4

def Value.fromV4 (value : Framing.Value Zcash.Transaction.V4.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromV4

def View.fromV5 (view : Framing.View Zcash.Transaction.V5.View) : View :=
  view.mapElements Transaction.Supported.View.fromV5

def Value.fromV5 (value : Framing.Value Zcash.Transaction.V5.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromV5

def View.fromV6 (view : Framing.View Zcash.Transaction.V6.View) : View :=
  view.mapElements Transaction.Supported.View.fromV6

def Value.fromV6 (value : Framing.Value Zcash.Transaction.V6.Value) : Value :=
  value.mapElements Transaction.Supported.Value.fromV6


end Zcash.Block.Supported
