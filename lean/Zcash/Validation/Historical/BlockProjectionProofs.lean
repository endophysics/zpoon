module

public import Zcash.Validation.Historical.BlockProjectionSpec
public import Init.Data.ByteArray.Lemmas

@[expose] public section

namespace Zcash.Validation.Historical.BlockProjection

open Zcash.Encoding.Fields (Cursor Span)

variable {α : Type} {elementSpec : Cursor → α → Cursor → Prop}

/-- The selected preimage is exactly the original interval consumed by the independent grammar. -/
theorem originalBlockBytes_eq {cursor next : Cursor} {view : Zcash.Block.Framing.View α}
    (wire : Zcash.Block.Framing.WireSpec elementSpec cursor view next) :
    originalBlockBytes view = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨cursorEq, startEq, stopEq, _⟩ := wire
  unfold originalBlockBytes Span.extract
  rw [cursorEq, startEq, stopEq]
  by_cases whole : cursor.position = 0 ∧ next.position = cursor.bytes.size
  · simp [whole.1, whole.2, ByteArray.extract_zero_size]
  · simp [whole]

/-- The complete header preimage ends at the count-field start, never at the
end of the block payload. -/
theorem header_preimage_binding {cursor next : Cursor} {view : Zcash.Block.Framing.View α}
    (wire : Zcash.Block.Framing.WireSpec elementSpec cursor view next) :
    originalHeaderBytes view.header =
      cursor.bytes.extract cursor.position view.countSpan.start := by
  obtain ⟨viewCursor, blockStart, blockStop, afterHeader, header, count, countSpan⟩ := wire
  obtain ⟨headerCursor, headerStart, headerStop, body⟩ := header
  unfold originalHeaderBytes Span.extract
  rw [headerCursor, headerStart, headerStop, countSpan]

end Zcash.Validation.Historical.BlockProjection
