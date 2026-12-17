module

public import Zcash.Transaction.V1.Proofs
public import Zcash.Validation.Historical.V1ProjectionExec

@[expose] public section

namespace Zcash.Validation.Historical.V1Projection

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- Exact parsing derives the independent V1 view and historical record in both
directions, subject only to the historical output-ordinal capacity. -/
theorem decode_iff (digest : Digest) (cursor : Cursor) (tx : Transaction) (view : V1.View) :
    decode digest cursor = .ok (tx, view) ↔ DerivedFrom digest cursor tx view := by
  unfold decode DerivedFrom
  rw [← V1.decodeExact_view_iff]
  cases parsed : V1.decodeExact cursor with
  | error error => simp
  | ok actual =>
      by_cases bounded : actual.outputs.length ≤ UInt32.size
      · constructor
        · intro h
          have equal : fields digest cursor actual bounded = tx ∧ actual = view := by
            simpa [bounded] using h
          rcases equal with ⟨rfl, rfl⟩
          exact ⟨rfl, bounded, rfl⟩
        · rintro ⟨equal, _, rfl⟩
          cases equal
          simp [bounded]
      · constructor
        · simp [bounded]
        · rintro ⟨equal, found, _⟩
          cases equal
          exact (bounded found).elim

/-- Successful native checks are exactly full agreement with an independently
specified transaction. The result is the record derived from the actual bytes. -/
theorem check_iff (digest : Digest) (cursor : Cursor) (native tx : Transaction) :
    check digest cursor native = .ok tx ↔ SourceFields digest cursor tx ∧ native = tx := by
  constructor
  · intro accepted
    unfold check at accepted
    cases decoded : decode digest cursor with
    | error error => simp [decoded] at accepted
    | ok pair =>
        rcases pair with ⟨actual, view⟩
        by_cases same : native = actual
        · have equal : actual = tx := by simpa [decoded, same] using accepted
          subst tx
          exact ⟨⟨view, (decode_iff digest cursor actual view).1 decoded⟩, same⟩
        · simp [decoded, same] at accepted
  · rintro ⟨⟨view, source⟩, same⟩
    have decoded := (decode_iff digest cursor tx view).2 source
    simp [check, decoded, same]

/-- The returned source view, digest preimage and recorded size all refer to
exactly the supplied original slice. No cryptographic implementation is proved. -/
theorem original_binding {digest : Digest} {cursor : Cursor} {tx : Transaction} {view : V1.View}
    (source : DerivedFrom digest cursor tx view) :
    view.span.extract view.bytes = originalBytes cursor ∧
      tx.hash = digest (originalBytes cursor) ∧ tx.rawSize = (originalBytes cursor).size := by
  rcases source with ⟨wire, bounded, rfl⟩
  rcases wire with ⟨sourceCursor, start, stop, _, _, _, version, _⟩
  have limit := version.1.1.1.2
  refine ⟨?_, rfl, ?_⟩
  · simp [V1.View.bytes, Span.extract, originalBytes, sourceCursor, start, stop]
  · simp [fields, originalBytes, Nat.min_eq_left limit]

/-- Replacing a supplied exact slice by its occurrence in a block requires an
explicit framing/index hypothesis. This does not prove block decoding. -/
theorem check_atBlockIndex_iff (framing : BlockFraming) (digest : Digest) (raw : ByteArray)
    (index : Nat) (span : Span) (native tx : Transaction) (framed : framing raw index span) :
    check digest ⟨raw, span.start, span.stop⟩ native = .ok tx ↔
      AtBlockIndex framing digest raw index span tx ∧ native = tx := by
  rw [check_iff]
  simp [AtBlockIndex, framed]

end Zcash.Validation.Historical.V1Projection
