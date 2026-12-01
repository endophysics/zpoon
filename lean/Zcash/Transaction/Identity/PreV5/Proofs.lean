import Zcash.Transaction.Identity.PreV5.Exec
import Zcash.Transaction.Supported.LocalityProofs
import Zcash.Transaction.Supported.ValueReadbackProofs
import Zcash.Encoding.Words.Proofs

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
  unfold decodeExact ExactIdentity
  rw [← Supported.decodeExact_view_iff, ← identify_iff]
  cases Supported.decodeExact cursor <;> simp [bind, pure, Except.bind, Except.pure, and_comm]

/-- The grammar's checked writer reconstructs the exact bytes that were
hashed. Re-encoding is not a precondition for calculating the original ID. -/
theorem ExactIdentity.encoding {sha : Interpretation} {cursor : Cursor}
    {id : Hash32} {view : Supported.View} (source : ExactIdentity sha cursor id view) :
    ∃ bytes, Supported.encode view.materialize = some bytes ∧ Identity sha bytes id := by
  refine ⟨originalBytes cursor, ?_, source.2⟩
  simpa only [originalBytes, Span.extract, source.1.start_eq, source.1.stop_eq] using
    source.1.encode_original

/-- Identity is local to the selected bytes, independent of backing array,
position, and any surrounding bytes or enclosing limit. -/
theorem ExactIdentity.locality {sha : Interpretation} {left right : Cursor}
    {id : Hash32} {leftView rightView : Supported.View}
    (source : ExactIdentity sha left id leftView)
    (wire : Supported.ViewWireSpec right rightView { right with position := right.limit })
    (same : originalBytes left = originalBytes right) :
    ExactIdentity sha right id rightView :=
  ⟨wire, same ▸ source.2⟩

end Zcash.Transaction.Identity.PreV5
