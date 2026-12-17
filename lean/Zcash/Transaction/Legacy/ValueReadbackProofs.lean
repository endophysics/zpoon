module

public import Zcash.Transaction.Legacy.Proofs
public import Zcash.Transaction.V1.ValueReadbackProofs
public import Zcash.Transaction.EffectiveV2.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.Legacy

open Zcash.Encoding.Fields

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases good : value.WellFormed <;> simp [encode, good]

theorem append_prefix (out : ByteArray) (value : Value) :
    append out value = out ++ append ByteArray.empty value := by
  cases value with
  | v1 body => exact V1.append_prefix out body
  | effectiveV2 body => exact EffectiveV2.append_prefix out body

theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  cases view with
  | v1 body => exact V1.ViewWireSpec.materialize_wellFormed source
  | effectiveV2 body => exact EffectiveV2.ViewWireSpec.materialize_wellFormed source

theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  cases view with
  | v1 body =>
      have wire : V1.ViewWireSpec cursor body next := source
      have bytes := ((V1.encode_eq_some_iff _ _).1 wire.encode_original).2
      simpa [append, View.materialize, Span.extract, V1.View.bytes, wire.1, wire.2.1, wire.2.2.1]
        using bytes.symm
  | effectiveV2 body => exact EffectiveV2.ViewWireSpec.append_reconstruct source

/-- The checked encoder reconstructs the consumed original transaction alone. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract cursor.bytes) :=
  (encode_eq_some_iff _ _).2 ⟨source.materialize_wellFormed,
    by simpa [Span.extract, source.start_eq, source.stop_eq] using source.append_reconstruct⟩

/-- A value inserted between any prefix and suffix satisfies the independent
child relation at exactly the inserted coordinates. -/
theorem wireSpec_append_with_suffix (out suffix : ByteArray) (value : Value) (valid : value.WellFormed) :
    let written := append out value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, out.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  cases value with
  | v1 body =>
      obtain ⟨view, source, same⟩ := V1.wireSpec_append_with_suffix out suffix body valid
      exact ⟨.v1 view, source, congrArg Value.v1 same⟩
  | effectiveV2 body =>
      obtain ⟨view, source, same⟩ := EffectiveV2.wireSpec_append_with_suffix out suffix body valid
      exact ⟨.effectiveV2 view, source, congrArg Value.effectiveV2 same⟩

theorem decodeExact_of_encode (value : Value) (bytes : ByteArray) (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, eq⟩ := (encode_eq_some_iff _ _).1 encoded
  subst bytes
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  exact ⟨view, (decodeExact_view_iff _ _).2 (by simpa using source), same⟩

end Zcash.Transaction.Legacy
