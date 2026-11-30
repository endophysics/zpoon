import Zcash.Transaction.Legacy.ValueReadbackProofs
import Zcash.Transaction.Supported.Proofs
import Zcash.Transaction.V3.ValueReadbackProofs

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed]

theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  cases value with
  | legacy body => exact Legacy.append_prefix out body
  | v3 body => exact V3.append_prefix out body

theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  cases view with
  | legacy body => exact Legacy.ViewWireSpec.materialize_wellFormed source
  | v3 body => exact V3.ViewWireSpec.materialize_wellFormed source

/-- The selected union writer reconstructs the exact complete transaction
interval, including the V3 envelope and expiry where present. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  cases view with
  | legacy body => exact Legacy.ViewWireSpec.append_reconstruct source
  | v3 body => exact V3.ViewWireSpec.append_reconstruct source

theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract cursor.bytes) :=
  (encode_eq_some_iff _ _).2 ⟨source.materialize_wellFormed,
    by simpa [Span.extract, source.start_eq, source.stop_eq] using source.append_reconstruct⟩

/-- A checked supported value has a source grammar at any appended location;
its suffix is not part of the transaction. -/
theorem wireSpec_append_with_suffix (out suffix : ByteArray) (value : Value) (valid : value.WellFormed) :
    let written := append out value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, out.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  cases value with
  | legacy body =>
    obtain ⟨view, source, same⟩ := Legacy.wireSpec_append_with_suffix out suffix body valid
    exact ⟨.legacy view, source, congrArg Value.legacy same⟩
  | v3 body =>
    obtain ⟨view, source, same⟩ := V3.wireSpec_append_with_suffix out suffix body valid
    exact ⟨.v3 view, source, congrArg Value.v3 same⟩

theorem decodeExact_of_encode (value : Value) (bytes : ByteArray) (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, eq⟩ := (encode_eq_some_iff _ _).1 encoded
  subst bytes
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  exact ⟨view, (decodeExact_view_iff _ _).2 (by simpa using source), same⟩

end Zcash.Transaction.Supported
