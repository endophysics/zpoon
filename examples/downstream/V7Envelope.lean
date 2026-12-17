module

public import Zcash.Experimental.NU8
meta import Zcash.Experimental.NU8

public section

namespace Downstream.V7Envelope
open Zcash.Encoding.Fields Zcash.Transaction.V7.Envelope

/-- The caller supplies only the actual decoder and auth lookup results. -/
theorem matchedScope {c n : Cursor} {v : View} {t i : Nat} {a : Located Span}
    (decoded : decodeExact c = .ok (v, n)) (auth : lookup v.auths t = some (i, a)) :
    ∃ j e, lookup v.effects t = some (j, e) ∧ e.item.key = a.item.key ∧
      (payloadCursor v e).Valid ∧ (payloadCursor v e).bytes = c.bytes ∧
      (payloadCursor v e).position = e.item.body.start ∧
      (payloadCursor v e).limit = e.item.body.stop ∧
      encode v.materialize = .ok (c.bytes.extract c.position c.limit) := by
  obtain ⟨wire, last⟩ := (decodeExact_iff _ _ _).mp decoded
  obtain ⟨j, e, effect, same⟩ := wire.auth_effect auth
  obtain ⟨valid, _, _, bytes, start, stop⟩ := wire.payload_scope (.inl (lookup_mem effect).1)
  exact ⟨j, e, effect, same, valid, bytes, start, stop, by
    simpa only [View.span, Span.extract, wire.1, wire.2.1, last] using wire.encode_original⟩

-- Two distinct effects. Auth ordinal 0 matches effect ordinal 1 (unknown type
-- 42, variant 9); the two guard bytes on each side are not transaction data.
private def input : Cursor :=
  ⟨⟨#[0xaa,0xbb, 7,0,0,128, 32,163,135,135, 1,0,0,0, 0,0,0,0,
      0, 2, 1,0,1,0x33, 42,9,2,0xde,0xad, 1, 42,9,1,0x44, 0xcc,0xdd]⟩, 2, 34⟩

private def inspect : Bool := Id.run do
  let .ok (v, n) := decodeExact input | return false
  let some (0, a) := lookup v.auths 42 | return false
  let some (1, e) := lookup v.effects a.item.key.typeId | return false
  let .ok word := runPayload v e (readLE 2) | return false
  let .ok original := encode v.materialize | return false
  return decide (e.item.key = a.item.key ∧ n.position = 34 ∧ word = 0xadde ∧
    payloadCursor v e = ⟨input.bytes, 27, 29⟩ ∧ original = input.bytes.extract 2 34)

#guard inspect
end Downstream.V7Envelope
