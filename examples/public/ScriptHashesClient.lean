module

import Zcash.Validation.Historical.ScriptHashesProofs
meta import Zcash.Validation.Historical.ScriptHashes

open Zcash.Pools.Transparent.Script Zcash.Primitives Zcash.Primitives.ScriptHash
open Zcash.Validation.Historical.ScriptHashes

theorem raw_hash160 (bytes : ByteArray) : (hash .hash160 bytes).val =
    ⟨(Ripemd160.Spec.hash (Sha256.Model.hash bytes).val).toArray⟩ :=
  hash160_eq_spec bytes

theorem used_hash (verify : ByteArray → ByteArray → ByteArray → Bool)
    (site : VM.Site) (a : VM.Algorithm) (bytes : ByteArray) :
    VM.Meaning (primitives verify) (.hash site a bytes (hash a bytes).val) :=
  hash_meaning verify site a bytes

public def main : IO Unit := do
  let bytes := "abc".toUTF8
  unless (ripemd160 bytes).val.data ==
      #[0x8e, 0xb2, 0x08, 0xf7, 0xe0, 0x5d, 0x98, 0x7a, 0x9b, 0x04,
        0x4a, 0x8e, 0x98, 0xc6, 0xb0, 0x87, 0xf1, 0x5a, 0x0b, 0xfc] do
    throw (IO.userError "RIPEMD-160 authors' abc vector")
  unless (sha1 bytes).val.data ==
      #[0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81, 0x6a, 0xba, 0x3e,
        0x25, 0x71, 0x78, 0x50, 0xc2, 0x6c, 0x9c, 0xd0, 0xd8, 0x9d] do
    throw (IO.userError "RFC 3174 SHA-1 abc vector")
  unless (hash .hash160 bytes).val.data ==
      #[0xbb, 0x1b, 0xe9, 0x8c, 0x14, 0x24, 0x44, 0xd7, 0xa5, 0x6a,
        0xa3, 0x98, 0x1c, 0x39, 0x42, 0xa9, 0x78, 0xe4, 0xdc, 0x33] do
    throw (IO.userError "HASH160 of raw abc")
  IO.println "RIPEMD-160, SHA-1 and HASH160 literal abc vectors: ok"
