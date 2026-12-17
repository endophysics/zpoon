module

import Zcash.Pools.Sprout.Wire.Proofs
meta import Zcash.Pools.Sprout.Wire.Proofs

namespace Tests.WireSproutAmountAndProofPrefix

open Zcash.Encoding.Fields
open Zcash.Pools.Sprout.Wire

private def cursor (bytes : ByteArray) : Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def allZeroJoinSplit : ByteArray :=
  ByteArray.mk (Array.replicate wireBytes 0)

-- Raw framing retains both the unsigned source and the native signed meaning
-- at the sign bit; the monetary checks are separate from reading the bytes.
private def signBitVpubOld : ByteArray :=
  allZeroJoinSplit.set! 7 (UInt8.ofNat 0x80)

#guard match read (cursor signBitVpubOld) with
  | .ok (view, next) =>
      next.position == wireBytes &&
        (sourceFields view).vpubOld == 9_223_372_036_854_775_808 &&
          (nativeFields view).vpubOld == -9_223_372_036_854_775_808 &&
            sourceMonetary 2_100_000_000_000_000 view.vpubOld == false &&
              nativeMonetary 2_100_000_000_000_000 view.vpubOld == false
  | .error _ => false

private def moneyLimit : Nat := 2_100_000_000_000_000

private def nativeMoney (old new : Nat) : Bool :=
  let wire := ⟨(appendLE (appendLE ByteArray.empty 8 old) 8 new) ++
    ByteArray.mk (Array.replicate 1786 0), 0, 1802⟩
  match read wire with
  | .ok (view, _) => nativeValidJoinSplit (Int.ofNat moneyLimit) view
  | .error _ => false

#guard nativeMoney 0 0 && nativeMoney moneyLimit 0 && nativeMoney 0 moneyLimit
#guard !nativeMoney (moneyLimit + 1) 0 && !nativeMoney 1 1
#guard !nativeMoney 0 (2 ^ 63 - 1) && !nativeMoney 0 (2 ^ 64 - 1)

private def bctv14Proof : ByteArray :=
  let bytes := ByteArray.mk (Array.replicate proofBytes 0)
  let bytes := bytes.set! 0 (UInt8.ofNat 0x02)
  let bytes := bytes.set! 33 (UInt8.ofNat 0x03)
  let bytes := bytes.set! 66 (UInt8.ofNat 0x0a)
  let bytes := bytes.set! 131 (UInt8.ofNat 0x02)
  let bytes := bytes.set! 164 (UInt8.ofNat 0x03)
  let bytes := bytes.set! 197 (UInt8.ofNat 0x02)
  let bytes := bytes.set! 230 (UInt8.ofNat 0x03)
  bytes.set! 263 (UInt8.ofNat 0x02)

private def proofSpan : Span := { start := 0, stop := proofBytes }

#guard bctv14PrefixShape bctv14Proof proofSpan
#guard !bctv14PrefixShape (bctv14Proof.set! 66 0) proofSpan
#guard !bctv14PrefixShape (bctv14Proof.set! 66 0x02) proofSpan
#guard !bctv14PrefixShape (bctv14Proof.set! 131 0x0a) proofSpan
#guard bctv14PrefixShape (ByteArray.mk #[0xff] ++ bctv14Proof) ⟨1, 297⟩
#guard !bctv14PrefixShape bctv14Proof ⟨1, 297⟩

end Tests.WireSproutAmountAndProofPrefix
