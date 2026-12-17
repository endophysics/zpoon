module

public import Zcash.Block.Framing.Spec
public import Zcash.Transaction.V1.Spec

@[expose] public section

namespace Zcash.Block.V1

open Zcash.Encoding.Fields

abbrev View := Framing.View Transaction.V1.View
abbrev Value := Framing.Value Transaction.V1.Value
abbrev ViewWireSpec := Framing.WireSpec Transaction.V1.ViewWireSpec
abbrev Error := Framing.Error Transaction.V1.Error

def View.materialize (view : View) : Value :=
  Framing.View.materialize Transaction.V1.View.materialize view

def Value.WellFormed (value : Value) : Prop :=
  Framing.Value.WellFormed Transaction.V1.Value.WellFormed value

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed Framing.Value.WellFormed
  infer_instance

/-- A supported transaction's exact occurrence in one complete original block
payload. The span comes from the indexed grammar entry, not the caller. -/
def Occurs (raw : ByteArray) (index : Nat) (span : Span) : Prop :=
  Framing.Occurs Transaction.V1.ViewWireSpec Transaction.V1.View.span raw index span

end Zcash.Block.V1
