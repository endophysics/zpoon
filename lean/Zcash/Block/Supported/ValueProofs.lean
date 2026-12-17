module

public import Zcash.Block.Framing.ValueProofs
public import Zcash.Block.Legacy.ValueProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.Supported.ValueReadbackProofs
public import Zcash.Transaction.V5.ValueReadbackProofs

@[expose] public section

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

/-- Exact re-encoding of a mixed Legacy/V3 Framing derivation retains its
original block bytes without introducing a second V3 union representation. -/
theorem OldViewWireSpec.encode_original {old : View}
    (wire : OldViewWireSpec cursor old next) :
    encode (View.materialize old) = some (old.span.extract cursor.bytes) :=
  ViewWireSpec.encode_original (ViewWireSpec.fromOldComponents wire).1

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

/-- The V1 block writer remains byte-identical through its direct branch
embedding, including the original header/count frame. -/
theorem encode_includesV1 (value : V1.Value) (bytes : ByteArray)
    (encoded : V1.encode value = some bytes) :
    encode (Value.fromV1 value) = some bytes := by
  obtain ⟨view, parsed, same⟩ := V1.decodeExact_of_encode value bytes encoded
  have included := (decodeExact_view_iff _ _).1 (decodeExact_includesV1 parsed)
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromV1, same] at original
  have start := included.2.1
  have stop := included.2.2.1
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size] using original

theorem encode_includesEffectiveV2
    (value : Framing.Value Zcash.Transaction.EffectiveV2.Value) (bytes : ByteArray)
    (valid : Framing.Value.WellFormed Zcash.Transaction.EffectiveV2.Value.WellFormed value)
    (written : Framing.append Zcash.Transaction.EffectiveV2.append ByteArray.empty value = bytes) :
    encode (Value.fromEffectiveV2 value) = some bytes := by
  obtain ⟨header, count, entries⟩ := valid
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Zcash.Transaction.EffectiveV2.ViewWireSpec)
    Zcash.Transaction.EffectiveV2.View.materialize Zcash.Transaction.EffectiveV2.append
    Zcash.Transaction.EffectiveV2.append_prefix ByteArray.empty ByteArray.empty value header count
    (fun before after tx member =>
      Zcash.Transaction.EffectiveV2.wireSpec_append_with_suffix before after tx (entries tx member))
  have included := ViewWireSpec.fromEffectiveV2 wire
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromEffectiveV2, same] at original
  have start := included.2.1
  have stop := included.2.2.1
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size, written] using original

/-- The prior V3 transaction grammar contributes its own Framing steps directly;
no archived V3 block union is required to preserve exact output bytes. -/
theorem encode_includesV3 (value : Framing.Value Zcash.Transaction.V3.Value) (bytes : ByteArray)
    (valid : Framing.Value.WellFormed Zcash.Transaction.V3.Value.WellFormed value)
    (written : Framing.append Zcash.Transaction.V3.append ByteArray.empty value = bytes) :
    encode (Value.fromV3 value) = some bytes := by
  obtain ⟨header, count, entries⟩ := valid
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Zcash.Transaction.V3.ViewWireSpec) Zcash.Transaction.V3.View.materialize
    Zcash.Transaction.V3.append Zcash.Transaction.V3.append_prefix ByteArray.empty ByteArray.empty
    value header count
    (fun before after tx member => Zcash.Transaction.V3.wireSpec_append_with_suffix before after tx
      (entries tx member))
  have included := ViewWireSpec.fromV3 wire
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromV3, same] at original
  have start := included.2.1
  have stop := included.2.2.1
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size, written] using original

theorem encode_includesV4 (value : Framing.Value Zcash.Transaction.V4.Value) (bytes : ByteArray)
    (valid : Framing.Value.WellFormed Zcash.Transaction.V4.Value.WellFormed value)
    (written : Framing.append Zcash.Transaction.V4.append ByteArray.empty value = bytes) :
    encode (Value.fromV4 value) = some bytes := by
  obtain ⟨header, count, entries⟩ := valid
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Zcash.Transaction.V4.ViewWireSpec) Zcash.Transaction.V4.View.materialize
    Zcash.Transaction.V4.append Zcash.Transaction.V4.append_prefix ByteArray.empty ByteArray.empty
    value header count
    (fun before after tx member => Zcash.Transaction.V4.wireSpec_append_with_suffix before after tx
      (entries tx member))
  have included := ViewWireSpec.fromV4 wire
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromV4, same] at original
  have start := included.2.1
  have stop := included.2.2.1
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size, written] using original

theorem encode_includesV5 (value : Framing.Value Zcash.Transaction.V5.Value) (bytes : ByteArray)
    (valid : Framing.Value.WellFormed Zcash.Transaction.V5.Value.WellFormed value)
    (written : Framing.append Zcash.Transaction.V5.append ByteArray.empty value = bytes) :
    encode (Value.fromV5 value) = some bytes := by
  obtain ⟨header, count, entries⟩ := valid
  obtain ⟨view, wire, same⟩ := Framing.wireSpec_append_with_suffix
    (elementSpec := Zcash.Transaction.V5.ViewWireSpec) Zcash.Transaction.V5.View.materialize
    Zcash.Transaction.V5.append Zcash.Transaction.V5.append_prefix ByteArray.empty ByteArray.empty
    value header count
    (fun before after tx member => Zcash.Transaction.V5.wireSpec_append_with_suffix before after tx
      (entries tx member))
  have included := ViewWireSpec.fromV5 wire
  have original := ViewWireSpec.encode_original included
  rw [materialize_fromV5, same] at original
  have start := included.2.1
  have stop := included.2.2.1
  simpa [Span.extract, start, stop, ByteArray.extract_zero_size, written] using original

end Zcash.Block.Supported
