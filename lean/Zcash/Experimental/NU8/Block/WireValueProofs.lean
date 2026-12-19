module

public import Zcash.Experimental.NU8.Block.WireProofs
import Zcash.Block.Framing.ValueProofs
import Zcash.Transaction.Supported.ValueReadbackProofs
import Zcash.Transaction.V7.Envelope.WriterProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Wire

open Zcash.Encoding.Fields
open Zcash.Transaction

private theorem appendTx_prefix (out : ByteArray) (value : TxValue) :
    appendTx out value = out ++ appendTx ByteArray.empty value := by
  cases value with
  | old v => exact Supported.append_prefix out v
  | v7 v => exact V7.Envelope.append_prefix out v

private theorem tx_valid {c n : Cursor} {tx : Tx} (source : TxSpec c tx n) :
    (tx.materialize).valid = true := by
  cases tx with
  | old v => simp [Tx.materialize, TxValue.valid, source.materialize_wellFormed]
  | v7 v => exact (V7.Envelope.validValue_iff _).2 source.materialize_wellFormed

private theorem tx_reconstruct {c n : Cursor} {tx : Tx} (source : TxSpec c tx n) :
    appendTx ByteArray.empty tx.materialize = c.bytes.extract c.position n.position := by
  cases tx with
  | old v => exact source.append_reconstruct
  | v7 v => exact source.append_reconstruct

private theorem tx_forward (before after : ByteArray) (value : TxValue) (valid : value.valid = true) :
    let encoded := appendTx before value
    let bytes := encoded ++ after
    ∃ tx, TxSpec ⟨bytes, before.size, bytes.size⟩ tx ⟨bytes, encoded.size, bytes.size⟩ ∧
      tx.materialize = value := by
  cases value with
  | old v =>
      have wf : v.WellFormed := by simpa [TxValue.valid] using valid
      obtain ⟨body, source, eq⟩ := Supported.wireSpec_append_with_suffix before after v wf
      exact ⟨.old body, source, congrArg TxValue.old eq⟩
  | v7 v =>
      have wf : v.WellFormed := (V7.Envelope.validValue_iff v).1 valid
      obtain ⟨body, source, eq⟩ := V7.Envelope.wireSpec_append_with_suffix before after v wf
      exact ⟨.v7 body, source, congrArg TxValue.v7 eq⟩

theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode (View.materialize view) = some (view.span.extract cursor.bytes) := by
  have domain := Zcash.Block.Framing.WireSpec.materialized_wellFormed wire Tx.materialize
    (fun value => value.valid = true) (fun source => tx_valid source)
  have bytes := Zcash.Block.Framing.WireSpec.append_original wire txMinimum
    Tx.materialize appendTx appendTx_prefix (fun source => tx_reconstruct source)
  obtain ⟨header, count, entries⟩ := domain
  simp [encode, header, count, View.materialize, bytes]
  exact entries

theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (header : value.header.WellFormed)
    (count : value.transactions.length ≤ maxCompactSize64)
    (entries : value.transactions.all TxValue.valid = true) :
    let encoded := Zcash.Block.Framing.append appendTx leading value
    let bytes := encoded ++ suffix
    ∃ view, ViewWireSpec ⟨bytes, leading.size, bytes.size⟩ view
      ⟨bytes, encoded.size, bytes.size⟩ ∧ View.materialize view = value :=
  Zcash.Block.Framing.wireSpec_append_with_suffix Tx.materialize appendTx appendTx_prefix
    leading suffix value header count (fun before after tx member =>
      tx_forward before after tx ((List.all_eq_true.mp entries) tx member))

theorem decodePrefix_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (header : value.header.WellFormed)
    (count : value.transactions.length ≤ maxCompactSize64)
    (entries : value.transactions.all TxValue.valid = true) :
    let encoded := Zcash.Block.Framing.append appendTx leading value
    let bytes := encoded ++ suffix
    ∃ view, decodePrefix ⟨bytes, leading.size, bytes.size⟩ =
      .ok (view, ⟨bytes, encoded.size, bytes.size⟩) ∧ View.materialize view = value := by
  obtain ⟨view, wire, same⟩ := wireSpec_append_with_suffix leading suffix value header count entries
  exact ⟨view, (decodePrefix_view_iff _ _ _).2 wire, same⟩

theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ View.materialize view = value := by
  have valid : value.header.WellFormed ∧ value.transactions.length ≤ maxCompactSize64 ∧
      value.transactions.all TxValue.valid = true := by
    by_cases h : value.header.WellFormed ∧ value.transactions.length ≤ maxCompactSize64 ∧
        value.transactions.all TxValue.valid = true
    · exact h
    · simp [encode] at encoded
      exact False.elim (h ⟨encoded.1.1, encoded.1.2.1, List.all_eq_true.mpr encoded.1.2.2⟩)
  have eq : Zcash.Block.Framing.append appendTx ByteArray.empty value = bytes := by
    simpa [encode, valid] using encoded
  subst bytes
  obtain ⟨header, count, entries⟩ := valid
  obtain ⟨view, wire, same⟩ := Zcash.Block.Framing.wireSpec_append_with_suffix
    (elementSpec := TxSpec) Tx.materialize appendTx appendTx_prefix ByteArray.empty ByteArray.empty
    value header count (fun before after tx member => tx_forward before after tx
      ((List.all_eq_true.mp entries) tx member))
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa using wire

end Zcash.Experimental.NU8.Block.Wire
