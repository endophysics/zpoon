import Zcash.Block.Framing.ValueProofs
import Zcash.Block.Legacy.ValueProofs
import Zcash.Block.Supported.Proofs
import Zcash.Transaction.Supported.ValueReadbackProofs

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ Value.WellFormed value ∧
      Framing.append Transaction.Supported.append ByteArray.empty value = bytes := by
  by_cases available : Value.WellFormed value <;> simp [encode, available]

/-- Checked encoding of a materialized supported frame recovers its exact
header, count, and selected transaction bytes. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode (View.materialize view) = some (view.span.extract cursor.bytes) := by
  apply (encode_eq_some_iff _ _).2
  refine ⟨Framing.WireSpec.materialized_wellFormed wire Transaction.Supported.View.materialize
    Transaction.Supported.Value.WellFormed (fun source => source.materialize_wellFormed), ?_⟩
  apply Framing.WireSpec.append_original wire Transaction.Supported.elementMinimum
    Transaction.Supported.View.materialize Transaction.Supported.append Transaction.Supported.append_prefix
  exact fun source => Transaction.Supported.ViewWireSpec.append_reconstruct source

/-- Successful checked encoding has an exact independently framed readback. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ View.materialize view = value := by
  obtain ⟨wellFormed, eq⟩ := (encode_eq_some_iff value bytes).1 encoded
  cases eq
  obtain ⟨header, count, entries⟩ := wellFormed
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Transaction.Supported.ViewWireSpec) Transaction.Supported.View.materialize
    Transaction.Supported.append Transaction.Supported.append_prefix ByteArray.empty ByteArray.empty value header count
    (fun before after tx member => Transaction.Supported.wireSpec_append_with_suffix before after tx
      (entries tx member))
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa using wire

/-- The expanded checked writer is byte-identical on every previously supported
legacy block value. -/
theorem encode_includesLegacy (value : Legacy.Value) (bytes : ByteArray)
    (encoded : Legacy.encode value = some bytes) :
    encode (Value.fromLegacy value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := Legacy.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesLegacy parsed)
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromLegacy, same] at original
  simpa [Span.extract, included.2.1, included.2.2.1, ByteArray.extract_zero_size] using original

/-- The V1 subset inherits byte-identical checked encoding through the legacy
subset proof. -/
theorem encode_includesV1 (value : V1.Value) (bytes : ByteArray)
    (encoded : V1.encode value = some bytes) :
    encode (Value.fromV1 value) = some bytes := by
  have legacyEncoded := Legacy.encode_includesV1 value bytes encoded
  simpa [Value.fromV1] using encode_includesLegacy (Legacy.Value.fromV1 value) bytes legacyEncoded

end Zcash.Block.Supported
