module

public import Zcash.Transaction.V7.Envelope.Proofs
public import Zcash.Transaction.V7.Envelope.WriterProofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

theorem decodePrefixWithBudget_original {b : Budget} {c n : Cursor} {v : View}
    (read : decodePrefixWithBudget b c = .ok (v,n)) :
    encode v.materialize = .ok (c.bytes.extract c.position n.position) := by
  have wire := ((decodePrefixWithBudget_iff _ _ _ _).mp read).1
  simpa only [View.span, Span.extract, wire.1, wire.2.1] using wire.encode_original

theorem encode_readback {bytes : ByteArray} {v : Value} (encoded : encode v = .ok bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok (view, ⟨bytes, bytes.size, bytes.size⟩) ∧
      view.materialize = v := by
  obtain ⟨view, wire, same⟩ := wireSpec_of_encode encoded
  exact ⟨view, (decodeExact_iff _ _ _).mpr ⟨wire, rfl⟩, same⟩

theorem decodeExact_of_wellFormed (v : Value) (valid : v.WellFormed) :
    ∃ view, decodeExact ⟨append ByteArray.empty v, 0, (append ByteArray.empty v).size⟩ =
      .ok (view, ⟨append ByteArray.empty v, (append ByteArray.empty v).size,
        (append ByteArray.empty v).size⟩) ∧ view.materialize = v :=
  encode_readback (encode_of_wellFormed v valid)

/-- Read back precisely the appended transaction even between arbitrary guard bytes. -/
theorem encodeWithBudget_readback {cap : Nat} {out bytes : ByteArray} {v : Value}
    (encoded : encodeWithBudget cap out v = .ok bytes) (suffix : ByteArray) :
    ∃ view, decodePrefix ⟨bytes ++ suffix, out.size, (bytes ++ suffix).size⟩ =
      .ok (view, ⟨bytes ++ suffix, bytes.size, (bytes ++ suffix).size⟩) ∧ view.materialize = v := by
  obtain ⟨view, wire, same⟩ := wireSpec_of_encodeWithBudget encoded suffix
  exact ⟨view, (decodePrefix_iff _ _ _).mpr wire, same⟩

theorem encode_injective {bytes : ByteArray} {v w : Value}
    (first : encode v = .ok bytes) (second : encode w = .ok bytes) : v = w := by
  obtain ⟨x, read, rfl⟩ := encode_readback first
  obtain ⟨y, read', rfl⟩ := encode_readback second
  exact congrArg View.materialize (Prod.mk.inj (Except.ok.inj (read.symm.trans read'))).1

end Zcash.Transaction.V7.Envelope
