module

public import Zcash.Spec
public import Zcash.Transaction.V1.SourceBytesProofs
public import Zcash.Transaction.V1.LocalityProofs
public import Zcash.Validation.Historical.V1ProjectionProofs
meta import Zcash.Spec
meta import Zcash.Transaction.V1.SourceBytesProofs
meta import Zcash.Transaction.V1.LocalityProofs
meta import Zcash.Validation.Historical.V1ProjectionProofs

public section

namespace Downstream.LegacyV1

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction Zcash.Types
open Zcash.Validation.Historical (Transaction)
open Zcash.Validation.Historical.V1Projection

-- A representation example: empty inputs, one
-- negative signed output, opaque script bytes, and a nonzero lock time.
private def raw : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 1, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    2, 0x00, 0x51, 0x78, 0x56, 0x34, 0x12]⟩

private def exact : Cursor := ⟨raw, 0, 21⟩
private def enclosing : Cursor := ⟨raw.push 0xa5, 0, 22⟩

-- The hash primitive is a parameter of the library and theorems. This example
-- does not implement SHA256d; it distinguishes the selected preimage from all others.
private def digest (bytes : ByteArray) : Hash32 := if bytes = raw then 123 else 0

example (cursor : Cursor) (view : V1.View) : V1.decodeExact cursor = .ok view ↔
    V1.ViewWireSpec cursor view { cursor with position := cursor.limit } :=
  V1.decodeExact_view_iff cursor view

example (cursor next : Cursor) (view : V1.View)
    (parsed : V1.decodePrefix cursor = .ok (view, next)) :
    V1.encode view.materialize = some (view.span.extract view.bytes) :=
  V1.encode_original_of_decodePrefix cursor view next parsed

example {cursor next replacement : Cursor} {view : V1.View}
    (parsed : V1.decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    V1.decodeExact exactCursor = .ok { view with cursor := exactCursor } ∧
      ({ view with cursor := exactCursor } : V1.View).materialize = view.materialize :=
  V1.decodeExact_restrict_to_prefix parsed frame

example (hash : Digest) (cursor : Cursor) (tx : Transaction) (view : V1.View)
    (parsed : decode hash cursor = .ok (tx, view)) :
    view.span.extract view.bytes = originalBytes cursor ∧
      tx.hash = hash (originalBytes cursor) ∧ tx.rawSize = (originalBytes cursor).size :=
  original_binding ((decode_iff hash cursor tx view).1 parsed)

#guard match decode digest exact with
  | .ok (tx, view) => tx.version == 1 && tx.hash == 123 && tx.lockTime == 0x12345678 &&
      tx.rawSize == 21 && V1.encode view.materialize == some raw &&
      tx.outputs == [{value := -2, scriptPubKey := ⟨#[0x00, 0x51]⟩}]
  | .error _ => false

#guard match V1.decodePrefix enclosing, V1.decodeExact enclosing with
  | .ok (view, next), .error (.malformed .trailingBytes) =>
    view.span.extract view.bytes == raw && next.remaining == 1 && next.bytes[21]? == some 0xa5
  | _, _ => false

#guard match V1.decodeExact ⟨⟨#[0x05, 0x00, 0x00, 0x00]⟩, 0, 4⟩ with
  | .error (.unsupportedVersion word) => word.raw == 5 && !word.overwintered
  | _ => false

end Downstream.LegacyV1
