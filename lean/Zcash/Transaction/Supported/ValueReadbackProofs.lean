module

public import Zcash.Transaction.Legacy.ValueReadbackProofs
public import Zcash.Transaction.Supported.Proofs
public import Zcash.Transaction.V3.ValueReadbackProofs
public import Zcash.Transaction.V4.ValueReadbackProofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Transaction.V6.ValueReadbackProofs

@[expose] public section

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
  | v4 body => exact V4.append_prefix out body
  | v5 body => exact V5.append_prefix out body
  | v6 body => exact V6.append_prefix out body

/-- Each branch writer is retained byte-for-byte by the selected union. -/
theorem append_fromV1 (out : ByteArray) (value : V1.Value) :
    append out (Value.fromV1 value) = V1.append out value := rfl

theorem append_fromEffectiveV2 (out : ByteArray) (value : EffectiveV2.Value) :
    append out (Value.fromEffectiveV2 value) = EffectiveV2.append out value := rfl

theorem append_fromV3 (out : ByteArray) (value : V3.Value) :
    append out (Value.fromV3 value) = V3.append out value := rfl

theorem append_fromV4 (out : ByteArray) (value : V4.Value) :
    append out (Value.fromV4 value) = V4.append out value := rfl

theorem append_fromV5 (out : ByteArray) (value : V5.Value) :
    append out (Value.fromV5 value) = V5.append out value := rfl

theorem append_fromV6 (out : ByteArray) (value : V6.Value) :
    append out (Value.fromV6 value) = V6.append out value := rfl

theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  cases view with
  | legacy body => exact Legacy.ViewWireSpec.materialize_wellFormed source
  | v3 body => exact V3.ViewWireSpec.materialize_wellFormed source
  | v4 body => exact V4.ViewWireSpec.materialize_wellFormed source
  | v5 body => exact V5.ViewWireSpec.materialize_wellFormed source
  | v6 body => exact V6.ViewWireSpec.materialize_wellFormed source

/-- The selected union writer reconstructs the exact complete transaction
interval, including the V3 envelope and expiry where present. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  cases view with
  | legacy body => exact Legacy.ViewWireSpec.append_reconstruct source
  | v3 body => exact V3.ViewWireSpec.append_reconstruct source
  | v4 body => exact V4.ViewWireSpec.append_reconstruct source
  | v5 body => exact V5.ViewWireSpec.append_reconstruct source
  | v6 body => exact V6.ViewWireSpec.append_reconstruct source

theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract cursor.bytes) :=
  (encode_eq_some_iff _ _).2 ⟨source.materialize_wellFormed,
    by simpa [Span.extract, source.start_eq, source.stop_eq] using source.append_reconstruct⟩

/-- Every historical checked writer remains byte-identical through its precise
branch embedding in the expanded union. -/
theorem encode_includesV1 (value : V1.Value) (bytes : ByteArray)
    (encoded : V1.encode value = some bytes) :
    encode (Value.fromV1 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V1.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV1 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromV1, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesEffectiveV2 (value : EffectiveV2.Value) (bytes : ByteArray)
    (encoded : EffectiveV2.encode value = some bytes) :
    encode (Value.fromEffectiveV2 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := EffectiveV2.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesEffectiveV2 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromEffectiveV2, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesV3 (value : V3.Value) (bytes : ByteArray)
    (encoded : V3.encode value = some bytes) :
    encode (Value.fromV3 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V3.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV3 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromV3, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesV4 (value : V4.Value) (bytes : ByteArray)
    (encoded : V4.encode value = some bytes) :
    encode (Value.fromV4 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V4.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV4 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromV4, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesV5 (value : V5.Value) (bytes : ByteArray)
    (encoded : V5.encode value = some bytes) :
    encode (Value.fromV5 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V5.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV5 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromV5, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesV6 (value : V6.Value) (bytes : ByteArray)
    (encoded : V6.encode value = some bytes) :
    encode (Value.fromV6 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V6.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV6 parsed)
  have original := ViewWireSpec.encode_original included
  rw [View.materialize_fromV6, same] at original
  have start := included.start_eq
  have stop := included.stop_eq
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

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
  | v4 body =>
    obtain ⟨view, source, same⟩ := V4.wireSpec_append_with_suffix out suffix body valid
    exact ⟨.v4 view, source, congrArg Value.v4 same⟩
  | v5 body =>
    obtain ⟨view, source, same⟩ := V5.wireSpec_append_with_suffix out suffix body valid
    exact ⟨.v5 view, source, congrArg Value.v5 same⟩
  | v6 body =>
    obtain ⟨view, source, same⟩ := V6.wireSpec_append_with_suffix out suffix body valid
    exact ⟨.v6 view, source, congrArg Value.v6 same⟩

theorem decodeExact_of_encode (value : Value) (bytes : ByteArray) (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, eq⟩ := (encode_eq_some_iff _ _).1 encoded
  subst bytes
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  exact ⟨view, (decodeExact_view_iff _ _).2 (by simpa using source), same⟩

end Zcash.Transaction.Supported
