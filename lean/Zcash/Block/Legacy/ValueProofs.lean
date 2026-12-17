module

public import Zcash.Block.Legacy.Proofs
public import Zcash.Block.Framing.ValueProofs
public import Zcash.Transaction.Legacy.ValueReadbackProofs
public import Zcash.Block.V1.ValueProofs

@[expose] public section

namespace Zcash.Block.Legacy

open Zcash.Encoding.Fields

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ Value.WellFormed value ∧
      Framing.append Transaction.Legacy.append ByteArray.empty value = bytes := by
  by_cases available : Value.WellFormed value <;> simp [encode, available]

/-- Canonically re-encoding materialized mixed legacy blocks recovers the exact original
header, count, and transaction bytes, not any surrounding serialization. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode (View.materialize view) = some (view.span.extract cursor.bytes) := by
  apply (encode_eq_some_iff _ _).2
  refine ⟨Framing.WireSpec.materialized_wellFormed wire Transaction.Legacy.View.materialize
    Transaction.Legacy.Value.WellFormed (fun h => h.materialize_wellFormed), ?_⟩
  apply Framing.WireSpec.append_original wire Transaction.Legacy.elementMinimum
    Transaction.Legacy.View.materialize Transaction.Legacy.append Transaction.Legacy.append_prefix
  exact fun h => Transaction.Legacy.ViewWireSpec.append_reconstruct h

/-- Successful checked encoding recovers the complete materialized block. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ View.materialize view = value := by
  obtain ⟨wellFormed, eq⟩ := (encode_eq_some_iff value bytes).1 encoded
  cases eq
  obtain ⟨header, count, entries⟩ := wellFormed
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Transaction.Legacy.ViewWireSpec) Transaction.Legacy.View.materialize Transaction.Legacy.append
    Transaction.Legacy.append_prefix ByteArray.empty ByteArray.empty value header count
    (fun before after tx member => Transaction.Legacy.wireSpec_append_with_suffix before after tx
      (entries tx member))
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa using wire

/-- An encoded all-V1 value is byte-identical in the wider mixed encoder. -/
theorem encode_includesV1 (value : V1.Value) (bytes : ByteArray) (encoded : V1.encode value = some bytes) :
    encode (Value.fromV1 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V1.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV1 parsed)
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromV1, same] at original
  simpa [Span.extract, included.2.1, included.2.2.1, ByteArray.extract_zero_size] using original

end Zcash.Block.Legacy
