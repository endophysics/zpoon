module

import Zcash.Pools.Sprout.Groth16Wire.Proofs
meta import Zcash.Pools.Sprout.Groth16Wire.Proofs

namespace Tests.WireGroth16Sprout

open Zcash.Encoding.Fields
open Zcash.Pools.Sprout.Groth16Wire

private def cursor (bytes : ByteArray) : Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def allZeroJoinSplit : ByteArray :=
  ByteArray.mk (Array.replicate wireBytes 0)

-- Groth16 is a distinct 1,698-byte record; a zero proof has no BCTV14 prefix requirement.
#guard match read (cursor allZeroJoinSplit) with
  | .ok (view, next) =>
      next.position == 1698 &&
      view.span.start == 0 && view.span.stop == 1698 &&
      view.proofSpan.start == 304 && view.proofSpan.stop == 496 &&
      view.firstCiphertextSpan.start == 496 && view.firstCiphertextSpan.stop == 1097 &&
      view.secondCiphertextSpan.start == 1097 && view.secondCiphertextSpan.stop == 1698
  | .error _ => false

private def opaqueBoundaryJoinSplit : ByteArray :=
  let bytes := allZeroJoinSplit.set! 304 (UInt8.ofNat 0xa1)
  let bytes := bytes.set! 495 (UInt8.ofNat 0xa2)
  let bytes := bytes.set! 496 (UInt8.ofNat 0xb1)
  let bytes := bytes.set! 1096 (UInt8.ofNat 0xb2)
  let bytes := bytes.set! 1097 (UInt8.ofNat 0xc1)
  bytes.set! 1697 (UInt8.ofNat 0xc2)

-- Independent sentinels on both sides of every opaque boundary catch proof or
-- ciphertext size shifts without deriving expected data from the writer.
#guard match read (cursor opaqueBoundaryJoinSplit) with
  | .ok (view, next) =>
      let value := View.materialize opaqueBoundaryJoinSplit view
      next.position == wireBytes &&
      byteAt value.proof 0 == some (UInt8.ofNat 0xa1) &&
      byteAt value.proof 191 == some (UInt8.ofNat 0xa2) &&
      byteAt value.ciphertexts.1 0 == some (UInt8.ofNat 0xb1) &&
      byteAt value.ciphertexts.1 600 == some (UInt8.ofNat 0xb2) &&
      byteAt value.ciphertexts.2 0 == some (UInt8.ofNat 0xc1) &&
      byteAt value.ciphertexts.2 600 == some (UInt8.ofNat 0xc2) &&
      encode value == some opaqueBoundaryJoinSplit
  | .error _ => false

-- Source public values are unsigned while the native bridge is signed at bit 63.
private def highVpubOld : ByteArray :=
  allZeroJoinSplit.set! 7 (UInt8.ofNat 0x80)

#guard match read (cursor highVpubOld) with
  | .ok (view, next) =>
      next.position == wireBytes &&
      (sourceFields view).vpubOld == 9_223_372_036_854_775_808 &&
      (nativeFields view).vpubOld == -9_223_372_036_854_775_808 &&
      sourceMonetary 2_100_000_000_000_000 view.vpubOld == false &&
      nativeMonetary 2_100_000_000_000_000 view.vpubOld == false
  | .error _ => false

#guard match readExact (cursor (allZeroJoinSplit ++ ByteArray.mk #[0xff])) with
  | .error .trailingBytes => true
  | _ => false

end Tests.WireGroth16Sprout
