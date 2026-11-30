import Zcash.Block.Framing.Spec
import Zcash.Transaction.V1.Spec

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
  ∃ (view : View) (tx : Transaction.V1.View),
    ViewWireSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩ ∧
    view.transactions[index]? = some tx ∧ tx.span = span

end Zcash.Block.V1
