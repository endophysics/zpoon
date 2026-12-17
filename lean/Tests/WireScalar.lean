module

import Zcash.Encoding.Fields.Proofs
meta import Zcash.Encoding.Fields.Proofs

namespace Tests.WireScalar

open Zcash.Encoding.Fields

private def cursor (bytes : ByteArray) : Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def asymmetricLE : ByteArray := ByteArray.mk #[0x34, 0x12, 0xaa]

#guard match readLE 2 ⟨asymmetricLE, 0, 2⟩ with
  | .ok (value, next) => value == 0x1234 && next.position == 2 && next.limit == 2
  | .error _ => false

-- A backing suffix outside the view is never available to the field reader.
#guard match readLE 2 ⟨asymmetricLE, 0, 1⟩ with
  | .error .truncated => true
  | _ => false

private def compact252 : ByteArray := ByteArray.mk #[252]
private def compact253 : ByteArray := ByteArray.mk #[253, 253, 0]
private def compactU16Max : ByteArray := ByteArray.mk #[253, 0xff, 0xff]
private def compactU16Next : ByteArray := ByteArray.mk #[254, 0x00, 0x00, 0x01, 0x00]
private def compactU32Max : ByteArray := ByteArray.mk #[254, 0xff, 0xff, 0xff, 0xff]
private def compactU32Next : ByteArray := ByteArray.mk #[255, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]
private def compactU64Max : ByteArray :=
  ByteArray.mk #[255, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

#guard match readCompactSize64 (cursor compact252) with
  | .ok (value, next) => value == 252 && next.position == 1
  | .error _ => false

#guard match readCompactSize64 (cursor compact253) with
  | .ok (value, next) => value == 253 && next.position == 3
  | .error _ => false

#guard match readCompactSize64 (cursor compactU16Max) with
  | .ok (value, next) => value == 65_535 && next.position == 3
  | .error _ => false

#guard match readCompactSize64 (cursor compactU16Next) with
  | .ok (value, next) => value == 65_536 && next.position == 5
  | .error _ => false

#guard match readCompactSize64 (cursor compactU32Max) with
  | .ok (value, next) => value == 4_294_967_295 && next.position == 5
  | .error _ => false

#guard match readCompactSize64 (cursor compactU32Next) with
  | .ok (value, next) => value == 4_294_967_296 && next.position == 9
  | .error _ => false

#guard match readCompactSize64 (cursor compactU64Max) with
  | .ok (value, next) => value == maxCompactSize64 && next.position == 9
  | .error _ => false

#guard match readCompactSize64 (cursor (ByteArray.mk #[253])) with
  | .error .truncated => true
  | _ => false

#guard match readCompactSize64 ⟨ByteArray.mk #[253, 253, 0, 0xaa], 0, 1⟩ with
  | .error .truncated => true
  | _ => false

#guard match readCompactSize64 (cursor (ByteArray.mk #[253, 252, 0])) with
  | .error .nonCanonical => true
  | _ => false

private def i64MaxBytes : ByteArray :=
  ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]
private def i64MinBytes : ByteArray :=
  ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80]

#guard match readI64 (cursor i64MaxBytes) with
  | .ok (value, next) => value == 9_223_372_036_854_775_807 && next.position == 8
  | .error _ => false

#guard match readI64 (cursor i64MinBytes) with
  | .ok (value, next) => value == -9_223_372_036_854_775_808 && next.position == 8
  | .error _ => false

#guard match encodeLE ByteArray.empty 4 4_294_967_295 with
  | .ok bytes => bytes == compactU32Max.extract 1 5
  | .error _ => false

#guard match encodeLE ByteArray.empty 4 4_294_967_296 with
  | .error .outOfRange => true
  | _ => false

#guard match encodeI64 ByteArray.empty 9_223_372_036_854_775_807 with
  | .ok bytes => bytes == i64MaxBytes
  | .error _ => false

#guard match encodeI64 ByteArray.empty 9_223_372_036_854_775_808 with
  | .error .outOfRange => true
  | _ => false

#guard match encodeCompactSize64 ByteArray.empty maxCompactSize64 with
  | .ok bytes => bytes == compactU64Max
  | .error _ => false

#guard match encodeCompactSize64 ByteArray.empty (maxCompactSize64 + 1) with
  | .error .outOfRange => true
  | _ => false

end Tests.WireScalar
