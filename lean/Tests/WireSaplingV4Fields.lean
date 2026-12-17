module

import Zcash.Pools.Sapling.WireV4.Proofs
meta import Zcash.Pools.Sapling.WireV4.Proofs

namespace Tests.WireSaplingV4Fields

open Zcash.Encoding.Fields
open Zcash.Pools.Sapling.WireV4

private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

/-- Each byte is independently chosen so scalar order and opaque boundaries cannot
pass through a symmetric all-zero fixture. -/
private def spendBytes : ByteArray :=
  let bytes := ByteArray.mk (Array.replicate 384 0)
  let b1 := bytes.set! 0 0x11
  let b2 := b1.set! 32 0x22
  let b3 := b2.set! 64 0x33
  let b4 := b3.set! 96 0x44
  let b5 := b4.set! 128 0xa5
  let b6 := b5.set! 319 0xa6
  let b7 := b6.set! 320 0xb7
  b7.set! 383 0xb8

private def outputBytes : ByteArray :=
  let bytes := ByteArray.mk (Array.replicate 948 0)
  let b1 := bytes.set! 0 0x13
  let b2 := b1.set! 32 0x27
  let b3 := b2.set! 64 0x39
  let b4 := b3.set! 96 0xc1
  let b5 := b4.set! 675 0xc2
  let b6 := b5.set! 676 0xd3
  let b7 := b6.set! 755 0xd4
  let b8 := b7.set! 756 0xe5
  b8.set! 947 0xe6

#guard match Spend.readExact (exact spendBytes) with
  | .ok view =>
    view.span == ⟨0, 384⟩ && view.cv.toNat == 0x11 && view.anchor.toNat == 0x22 &&
      view.nullifier.toNat == 0x33 && view.rk.toNat == 0x44 &&
      view.proofSpan == ⟨128, 320⟩ && view.spendAuthSigSpan == ⟨320, 384⟩ &&
      (Spend.View.materialize spendBytes view).proof == spendBytes.extract 128 320 &&
      (Spend.View.materialize spendBytes view).spendAuthSig == spendBytes.extract 320 384 &&
      Spend.encode (Spend.View.materialize spendBytes view) == some spendBytes
  | .error _ => false

#guard match Output.readExact (exact outputBytes) with
  | .ok view =>
    view.span == ⟨0, 948⟩ && view.cv.toNat == 0x13 && view.cmu.toNat == 0x27 &&
      view.ephemeralKey.toNat == 0x39 && view.encCiphertextSpan == ⟨96, 676⟩ &&
      view.outCiphertextSpan == ⟨676, 756⟩ && view.proofSpan == ⟨756, 948⟩ &&
      (Output.View.materialize outputBytes view).encCiphertext == outputBytes.extract 96 676 &&
      (Output.View.materialize outputBytes view).outCiphertext == outputBytes.extract 676 756 &&
      (Output.View.materialize outputBytes view).proof == outputBytes.extract 756 948 &&
      Output.encode (Output.View.materialize outputBytes view) == some outputBytes
  | .error _ => false

#guard match Spend.readExact (exact (spendBytes.extract 0 383)),
    Output.readExact (exact (outputBytes.extract 0 947)) with
  | .error .truncated, .error .truncated => true
  | _, _ => false

#guard match Spend.readExact (exact (spendBytes ++ ByteArray.mk #[0])),
    Output.readExact (exact (outputBytes ++ ByteArray.mk #[0])) with
  | .error .trailingBytes, .error .trailingBytes => true
  | _, _ => false

-- Source offsets are absolute rather than relative to zero, and a following byte
-- remains outside a successful prefix parse.
#guard (
  let left := ByteArray.mk #[0x91, 0x92] ++ spendBytes
  let right := ByteArray.mk #[0x41, 0x42] ++ spendBytes ++ ByteArray.mk #[0x7e]
  let replacement : Cursor := ⟨right, 2, right.size⟩
  match Spend.readExact ⟨left, 2, left.size⟩, Spend.read replacement, Spend.readExact replacement with
  | .ok first, .ok (second, next), .error .trailingBytes =>
    first.span == ⟨2, 386⟩ && second == first &&
      Spend.View.materialize right second == Spend.View.materialize left first &&
        next.position == 386
  | _, _, _ => false)

#guard (
  let left := ByteArray.mk #[0x81, 0x82, 0x83] ++ outputBytes
  let right := ByteArray.mk #[0x51, 0x52, 0x53] ++ outputBytes ++ ByteArray.mk #[0x6e]
  let replacement : Cursor := ⟨right, 3, right.size⟩
  match Output.readExact ⟨left, 3, left.size⟩, Output.read replacement, Output.readExact replacement with
  | .ok first, .ok (second, next), .error .trailingBytes =>
    first.span == ⟨3, 951⟩ && second == first &&
      Output.View.materialize right second == Output.View.materialize left first &&
        next.position == 951
  | _, _, _ => false)

end Tests.WireSaplingV4Fields
