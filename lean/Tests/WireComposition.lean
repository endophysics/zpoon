module

import Zcash.Encoding.Fields.CompositionProofs
meta import Zcash.Encoding.Fields.CompositionProofs

namespace Tests.WireComposition

open Zcash.Encoding.Fields

private def fixedBytes : ByteArray := ByteArray.mk #[0x90, 0xaa, 0xbb, 0xcc, 0xdd]
private def fixedCursor : Cursor := ⟨fixedBytes, 1, 4⟩

#guard match readBytes 2 fixedCursor with
  | .ok (span, next) =>
      span.start == 1 && span.stop == 3 && span.extract fixedBytes == ByteArray.mk #[0xaa, 0xbb] &&
        next.position == 3 && next.limit == 4
  | .error _ => false

private def varBytes : ByteArray := ByteArray.mk #[0x00, 0x02, 0xca, 0xfe, 0x99]
private def varCursor : Cursor := ⟨varBytes, 1, 4⟩

#guard match readVarBytes varCursor with
  | .ok (span, next) =>
      span.start == 2 && span.stop == 4 && span.extract varBytes == ByteArray.mk #[0xca, 0xfe] &&
        next.position == 4
  | .error _ => false

private def encodedOpaque : ByteArray :=
  appendVarBytes (ByteArray.mk #[0x99]) (ByteArray.mk #[0xca, 0xfe])

#guard encodedOpaque == ByteArray.mk #[0x99, 0x02, 0xca, 0xfe]
#guard match encodeVarBytes (ByteArray.mk #[0x99]) (ByteArray.mk #[0xca, 0xfe]) with
  | .ok result => result == encodedOpaque
  | .error _ => false

#guard match readVarBytes ⟨encodedOpaque, 1, encodedOpaque.size⟩ with
  | .ok (span, next) =>
      span.start == 2 && span.stop == 4 && span.extract encodedOpaque == ByteArray.mk #[0xca, 0xfe] &&
        next.position == encodedOpaque.size
  | .error _ => false

private def appendByte (out : ByteArray) (value : Nat) : ByteArray :=
  out.push (UInt8.ofNat value)

#guard appendCounted (ByteArray.mk #[0x99]) appendByte [0x11, 0x22] ==
  ByteArray.mk #[0x99, 0x02, 0x11, 0x22]

private def encodedCounted : ByteArray :=
  appendCounted (ByteArray.mk #[0x99]) appendByte [0x11, 0x22]

#guard match encodeCounted (ByteArray.mk #[0x99]) appendByte [0x11, 0x22] with
  | .ok result => result == encodedCounted
  | .error _ => false

private def rawNegativeBytes : ByteArray :=
  ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 0x51]
private def rawNegativeCursor : Cursor := ⟨rawNegativeBytes, 0, 10⟩

-- Raw framing preserves a negative i64; the checked standalone helper rejects it first.
#guard match readRawOutput rawNegativeCursor with
  | .ok output =>
      output.value == -1 && output.script.extract rawNegativeBytes == ByteArray.mk #[0x51] &&
        output.next.position == 10
  | .error _ => false

#guard match readOutput rawNegativeCursor with
  | .error .outOfRange => true
  | _ => false

private def readByte (cursor : Cursor) : Except DecodeError (Nat × Cursor) := readLE 1 cursor
private def countedBytes : ByteArray := ByteArray.mk #[0x02, 0x11, 0x22]
private def countedCursor : Cursor := ⟨countedBytes, 0, 3⟩

#guard match readCounted 1 2 readByte ⟨encodedCounted, 1, encodedCounted.size⟩ with
  | .ok (values, next) => values == [0x11, 0x22] && next.position == encodedCounted.size
  | .error _ => false

#guard match readCounted 1 2 readByte countedCursor with
  | .ok (values, next) => values == [0x11, 0x22] && next.position == 3
  | .error _ => false

-- A feasible count over the operational budget is distinguished from truncation.
#guard match readCounted 1 1 readByte countedCursor with
  | .error .resourceRefused => true
  | _ => false

-- A count whose positive minimum width cannot fit is rejected before element traversal.
#guard match readCounted 1 3 readByte ⟨ByteArray.mk #[0x03, 0x11, 0x22], 0, 3⟩ with
  | .error .truncated => true
  | _ => false

-- Zero is not an admissible minimum-width proof for a counted reader.
#guard match readCounted 0 3 readByte countedCursor with
  | .error .resourceRefused => true
  | _ => false

end Tests.WireComposition
