module

import Zcash.Transaction.VersionWord.Proofs
meta import Zcash.Transaction.VersionWord.Proofs

namespace Tests.WireVersionWord

open Zcash.Encoding Zcash.Transaction.VersionWord

private def cursor (bytes : ByteArray) : Fields.Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def hasSource (bytes : ByteArray) (raw : Nat) (overwintered : Bool) : Bool :=
  match read (cursor bytes) with
  | .ok (word, next) =>
      word.raw == raw && word.overwintered == overwintered && next.position == 4 &&
        next.limit == bytes.size
  | .error _ => false

-- Independently written little-endian witnesses cover raw values and both
-- states of the source high bit.
#guard hasSource ⟨#[0x00, 0x00, 0x00, 0x00]⟩ 0 false
#guard hasSource ⟨#[0x01, 0x00, 0x00, 0x00]⟩ 1 false
#guard hasSource ⟨#[0x02, 0x00, 0x00, 0x00]⟩ 2 false
#guard hasSource ⟨#[0x04, 0x00, 0x00, 0x00]⟩ 4 false
#guard hasSource ⟨#[0x05, 0x00, 0x00, 0x00]⟩ 5 false
#guard hasSource ⟨#[0x06, 0x00, 0x00, 0x00]⟩ 6 false
#guard hasSource ⟨#[0x01, 0x00, 0x00, 0x80]⟩ 1 true
#guard hasSource ⟨#[0xfe, 0xff, 0xff, 0x7f]⟩ 2_147_483_646 false
#guard hasSource ⟨#[0xff, 0xff, 0xff, 0x7f]⟩ 2_147_483_647 false
#guard hasSource ⟨#[0xff, 0xff, 0xff, 0xff]⟩ 2_147_483_647 true

private def isV1 (bytes : ByteArray) : Bool :=
  match read (cursor bytes) with
  | .ok (word, _) =>
      match dispatchV1 word with
      | .v1 _ => true
      | .unsupported _ => false
  | .error _ => false

private def isUnsupported (bytes : ByteArray) : Bool :=
  match read (cursor bytes) with
  | .ok (word, _) =>
      match dispatchV1 word with
      | .v1 _ => false
      | .unsupported retained => retained == word
  | .error _ => false

-- Only the exact original word one selects the V1 body grammar.
#guard isV1 ⟨#[0x01, 0x00, 0x00, 0x00]⟩
#guard isUnsupported ⟨#[0x00, 0x00, 0x00, 0x00]⟩
#guard isUnsupported ⟨#[0x02, 0x00, 0x00, 0x00]⟩
#guard isUnsupported ⟨#[0x01, 0x00, 0x00, 0x80]⟩
#guard isUnsupported ⟨#[0xff, 0xff, 0xff, 0xff]⟩

private def isTruncated (bytes : ByteArray) : Bool :=
  match read (cursor bytes) with
  | .error .truncated => true
  | _ => false

-- Short source fields are structural failures, not unsupported body formats.
#guard isTruncated ByteArray.empty
#guard isTruncated ⟨#[0x01, 0x00, 0x00]⟩
#guard (match read ⟨⟨#[0x01, 0x00, 0x00, 0x00]⟩, 0, 3⟩ with
  | .error .truncated => true | _ => false)

private def invalidCursor : Fields.Cursor :=
  { bytes := ⟨#[0x01, 0x00, 0x00, 0x00]⟩, position := 3, limit := 2 }

#guard (match read invalidCursor with | .error .invalidCursor => true | _ => false)

-- Canonical append retains the original little-endian four-byte representation.
#guard append ByteArray.empty ⟨UInt32.ofNat 1⟩ == ⟨#[0x01, 0x00, 0x00, 0x00]⟩
#guard append ⟨#[0xaa]⟩ ⟨UInt32.ofNat 0x80000001⟩ == ⟨#[0xaa, 0x01, 0x00, 0x00, 0x80]⟩

#guard isV1 (append ByteArray.empty ⟨UInt32.ofNat 1⟩)
#guard hasSource (append ByteArray.empty ⟨UInt32.ofNat 0x80000001⟩) 1 true

private def hasLayout (bytes : ByteArray) (layout : Int) : Bool :=
  match read (cursor bytes) with
  | .ok (word, _) => effectiveVersion word == layout
  | .error _ => false

#guard hasLayout ⟨#[0x00, 0x00, 0x00, 0x00]⟩ 0
#guard hasLayout ⟨#[0x04, 0x00, 0x00, 0x00]⟩ 2
#guard hasLayout ⟨#[0x05, 0x00, 0x00, 0x00]⟩ 2
#guard hasLayout ⟨#[0x06, 0x00, 0x00, 0x00]⟩ 2
#guard hasLayout ⟨#[0x05, 0x00, 0x00, 0x80]⟩ 5

#guard match read ⟨⟨#[0xa5, 0xfe, 0xff, 0xff, 0x7f, 0x5a]⟩, 1, 6⟩ with
  | .ok (word, next) =>
    append ByteArray.empty word == ⟨#[0xfe, 0xff, 0xff, 0x7f]⟩ &&
      next.position == 5 && next.remaining == 1 && next.bytes[5]? == some 0x5a
  | .error _ => false

end Tests.WireVersionWord
