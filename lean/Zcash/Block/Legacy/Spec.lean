module

public import Zcash.Block.Framing.Spec
public import Zcash.Block.V1.Spec
public import Zcash.Transaction.Legacy.Spec

@[expose] public section

namespace Zcash.Block.Legacy

open Zcash.Encoding.Fields (Cursor Span)

abbrev View := Framing.View Transaction.Legacy.View
abbrev Value := Framing.Value Transaction.Legacy.Value
abbrev Error := Framing.Error Transaction.Legacy.Error
abbrev ViewWireSpec := Framing.WireSpec Transaction.Legacy.ViewWireSpec

def View.materialize (view : View) : Value :=
  Framing.View.materialize Transaction.Legacy.View.materialize view

def Value.WellFormed (value : Value) : Prop :=
  Framing.Value.WellFormed Transaction.Legacy.Value.WellFormed value

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed Framing.Value.WellFormed
  infer_instance

/-- The original occurrence is derived from the whole mixed block grammar. -/
def Occurs (raw : ByteArray) (index : Nat) (span : Span) : Prop :=
  Framing.Occurs Transaction.Legacy.ViewWireSpec Transaction.Legacy.View.span raw index span

/-- Inclusion of an all-V1 source view, retaining all original coordinates. -/
def View.fromV1 (view : V1.View) : View := view.mapElements Transaction.Legacy.View.v1

def Value.fromV1 (value : V1.Value) : Value := value.mapElements Transaction.Legacy.Value.v1

end Zcash.Block.Legacy
