module

public import Zcash.Transaction.Identity.PreV5.Exec
public import Zcash.Transaction.Supported.LocalityProofs
public import Zcash.Transaction.Supported.ValueReadbackProofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Transaction.Identity.PreV5

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

@[simp] theorem identify_wire (sha : Interpretation) (bytes : ByteArray) :
    (identify sha bytes).toWireBytes = (sha (sha bytes).val).val :=
  Hash32.toWireBytes_ofWireBytes32 _ (doubleDigest sha bytes).property

theorem identify_iff (sha : Interpretation) (bytes : ByteArray) (id : Hash32) :
    identify sha bytes = id ↔ Identity sha bytes id := by
  constructor
  · rintro rfl
    exact ⟨sha bytes, sha (sha bytes).val, rfl, rfl,
      by simp [Hash32.ofWireBytes, identify, doubleDigest,
        Zcash.Primitives.Sha256.Digest.toHash32, (sha (sha bytes).val).property]⟩
  · rintro ⟨_, _, rfl, rfl, converted⟩
    exact Option.some.inj (by simpa [Hash32.ofWireBytes, identify, doubleDigest,
      Zcash.Primitives.Sha256.Digest.toHash32, (sha (sha bytes).val).property] using converted)

theorem decodeExact_iff (sha : Interpretation) (cursor : Cursor) (id : Hash32)
    (view : Supported.View) :
    decodeExact sha cursor = .ok (id, view) ↔ ExactIdentity sha cursor id view := by
  constructor
  · intro decoded
    cases parsed : Supported.decodeExact cursor with
    | error error => simp [decodeExact, parsed] at decoded
    | ok actualView =>
        by_cases domain : IdentityDomain actualView
        · have equal : (fromView sha actualView domain, actualView) = (id, view) := by
            simpa [decodeExact, parsed, domain] using decoded
          obtain ⟨idEq, viewEq⟩ := Prod.mk.inj equal
          subst view
          subst id
          let wire : Supported.ViewWireSpec cursor actualView
              { cursor with position := cursor.limit } :=
            (Supported.decodeExact_view_iff _ _).mp parsed
          refine ⟨domain, wire, ?_⟩
          apply (identify_iff sha _ _).mp
          simp only [fromView]
          simp only [originalBytes, Span.extract, wire.cursor_eq, wire.start_eq, wire.stop_eq]
        · simp [decodeExact, parsed, domain] at decoded
  · rintro ⟨domain, wire, identity⟩
    have parsed : Supported.decodeExact cursor = .ok view :=
      (Supported.decodeExact_view_iff _ _).mpr wire
    have sourceIdentity : Identity sha (view.span.extract view.cursor.bytes) id := by
      simpa only [originalBytes, Span.extract, wire.cursor_eq, wire.start_eq, wire.stop_eq] using identity
    have identified : identify sha (view.span.extract view.cursor.bytes) = id :=
      (identify_iff sha _ _).mpr sourceIdentity
    simp [decodeExact, parsed, domain, fromView, identified]

/-- The grammar's checked writer reconstructs the exact bytes that were
hashed. Re-encoding is not a precondition for calculating the original ID. -/
theorem ExactIdentity.encoding {sha : Interpretation} {cursor : Cursor}
    {id : Hash32} {view : Supported.View} (source : ExactIdentity sha cursor id view) :
    ∃ bytes, Supported.encode view.materialize = some bytes ∧ Identity sha bytes id := by
  refine ⟨originalBytes cursor, ?_, source.2.2⟩
  simpa only [originalBytes, Span.extract, source.2.1.start_eq, source.2.1.stop_eq] using
    source.2.1.encode_original

/-- Identity is local to the selected bytes, independent of backing array,
position, and any surrounding bytes or enclosing limit, within the same
pre-V5 identity capability domain. -/
theorem ExactIdentity.locality {sha : Interpretation} {left right : Cursor}
    {id : Hash32} {leftView rightView : Supported.View}
    (source : ExactIdentity sha left id leftView)
    (domain : IdentityDomain rightView)
    (wire : Supported.ViewWireSpec right rightView { right with position := right.limit })
    (same : originalBytes left = originalBytes right) :
    ExactIdentity sha right id rightView :=
  ⟨domain, wire, same ▸ source.2.2⟩

end Zcash.Transaction.Identity.PreV5
