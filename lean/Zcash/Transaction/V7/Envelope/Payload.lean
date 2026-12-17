module

public import Zcash.Transaction.V7.Envelope.Layout

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

/-- The body decoder receives precisely the original payload interval. -/
def payloadCursor (v : View) (l : Located Span) : Cursor :=
  ⟨v.cursor.bytes, l.item.body.start, l.item.body.stop⟩

/-- Reject any callback that changes the backing source or bound, or fails to
consume the entire payload. Callback errors are preserved. -/
def runPayload {α} (v : View) (l : Located Span)
    (read : Cursor → Except DecodeError (α × Cursor)) : Except DecodeError α :=
  match read (payloadCursor v l) with
  | .error e => .error e
  | .ok (value, next) =>
    if next.bytes = v.cursor.bytes ∧ next.limit = l.item.body.stop ∧
        next.position = l.item.body.stop then .ok value
    else .error .trailingBytes

end Zcash.Transaction.V7.Envelope
