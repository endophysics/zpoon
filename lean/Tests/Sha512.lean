module

import Zcash.Pools.Sprout.Statement.Ed25519.Sha512
import Zcash.Primitives.EthLib.Base.Hex

open Zcash.Primitives.Sha512
open Zcash.Pools.Sprout.Statement.Ed25519 (challenge challengeMessage concreteSha512)
open Zcash.Validation.Historical.JoinSplitPlan (SignatureInput)
open EthLib.Base (hexString)

namespace Tests.Sha512

private def ascending (size : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin size => UInt8.ofNat i.val⟩

private def check (label : String) (actual expected : String) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {expected}, got {actual}")
  IO.println s!"{label}: {actual}"

private def kat (label : String) (message : ByteArray) (expected : String) : IO Unit :=
  check label (hexString (digest message).data.toList) ("0x" ++ expected)

private def lengthKat (label : String) (size : Nat) (expected : String) : IO Unit :=
  check label (hexString (lengthField size).data.toList) ("0x" ++ expected)

public def run : IO Unit := do
  -- RFC 6234, §8.5, SHA-512 TEST1 and TEST2_2.
  kat "abc" "abc".toUTF8
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
  kat "RFC 6234 multi-block"
    ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
      "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8
    "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
  -- OpenSSL 4.1.1 SHA2-512 over the bytes 0 through n-1 (no text or newline).
  kat "empty" .empty
    "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
  kat "111 bytes" (ascending 111)
    "a1a111449b198d9b1f538bad7f3fc1022b3a5b1a5e90a0bc860de8512746cbc31599e6c834de3a3235327af0b51ff57bf7acf1974a73014d9c3953812edc7c8d"
  kat "112 bytes" (ascending 112)
    "c5fbd731d19d2ae1180f001be72c2c1aaba1d7b094b3748880e24593b8e117a750e11c1bd867cc2f96dace8c8b74abd2d5c4f236be444e77d30d1916174070b9"
  kat "127 bytes" (ascending 127)
    "eab89674feaa34e27aebeeff3c0a4d70070bb872d5e9f186cf1dbbdee517b6e35724d629ff025a5b07185e911ada7e3c8acf830aa0e4f71777bd2d44f504f7f0"
  kat "128 bytes" (ascending 128)
    "1dffd5e3adb71d45d2245939665521ae001a317a03720a45732ba1900ca3b8351fc5c9b4ca513eba6f80bc7b1d1fdad4abd13491cb824d61b08d8c0e1561b3f7"
  kat "129 bytes" (ascending 129)
    "1d9da57fbbdab09afb3506ab2d223d06109d65c1c8ad197f50138f714bc4c3f2fe5787922639c680acad1c651f955990425954ce2cba0c5cc83f2667d878eb0f"
  check "padding 111/112" (toString ((padded (ascending 111)).size, (padded (ascending 112)).size))
    "(128, 256)"
  -- Exercise the upper 64 bits and FIPS domain boundary without allocating those inputs.
  lengthKat "64-bit carry" (2 ^ 61) "00000000000000010000000000000000"
  lengthKat "largest FIPS byte length" (2 ^ 125 - 1) "fffffffffffffffffffffffffffffff8"
  lengthKat "outside FIPS domain (total extension)" (2 ^ 125) "00000000000000000000000000000000"
  let raw := ascending 96
  let input : SignatureInput := ⟨.canopy, raw.extract 32 64,
    (raw.extract 0 32).fastAppend ⟨Array.replicate 32 1⟩, raw.extract 64 96⟩
  kat "raw R/key/message" (challengeMessage input)
    "ad8ed48e056378b1afcdc0b3d5d3936ac825f96abe0953e9bb85b00ec16084a4f0bf12a2b0b73f0a29ecb9841a1dc7f003456016203e891aba1bee13ffd19bf0"
  check "little-endian challenge" (EthLib.Base.hexNat 128 (challenge concreteSha512 input))
    "0xf09bd1ff13ee1bba1a893e2016604503f0c71d1a84b9ec290a3fb7b0a212bff0a48460c10eb085bbe95309be6af925c86a93d3d5b3c0cdafb17863058ed48ead"

end Tests.Sha512

public def main : IO Unit := Tests.Sha512.run
