module

public import Zcash.Block.V1.Proofs
public import Zcash.Block.Framing.ValueProofs
public import Zcash.Transaction.V1.ValueReadbackProofs

@[expose] public section

namespace Zcash.Block.V1

open Zcash.Encoding.Fields

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ Value.WellFormed value ∧
      Framing.append Transaction.V1.append ByteArray.empty value = bytes := by
  by_cases available : Value.WellFormed value <;> simp [encode, available]

/-- Canonically re-encoding materialized V1 blocks recovers the exact original
header, count, and transaction bytes, not any surrounding serialization. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode (View.materialize view) = some (view.span.extract cursor.bytes) := by
  apply (encode_eq_some_iff _ _).2
  refine ⟨Framing.WireSpec.materialized_wellFormed wire Transaction.V1.View.materialize
    Transaction.V1.Value.WellFormed (fun h => h.materialize_wellFormed), ?_⟩
  apply Framing.WireSpec.append_original wire Transaction.V1.elementMinimum
    Transaction.V1.View.materialize Transaction.V1.append Transaction.V1.append_prefix
  intro c tx n w
  have extract := ((Transaction.V1.encode_eq_some_iff _ _).1 w.encode_original).2
  simpa [Span.extract, Transaction.V1.View.bytes, w.1, w.2.1, w.2.2.1] using extract.symm

/-- Successful checked encoding recovers the complete materialized block. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ View.materialize view = value := by
  obtain ⟨wellFormed, eq⟩ := (encode_eq_some_iff value bytes).1 encoded
  cases eq
  obtain ⟨header, count, entries⟩ := wellFormed
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Transaction.V1.ViewWireSpec) Transaction.V1.View.materialize Transaction.V1.append
    Transaction.V1.append_prefix ByteArray.empty ByteArray.empty value header count
    (fun before after tx member => Transaction.V1.wireSpec_append_with_suffix before after tx
      (entries tx member))
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa using wire

end Zcash.Block.V1
