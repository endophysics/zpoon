module

import Zcash.Primitives.Sha256.Proofs
import Zcash.Transaction.Identity.PreV5.Concrete
meta import Zcash.Transaction.Identity.PreV5.Concrete

open Zcash.Primitives.Sha256 Zcash.Transaction.Identity.PreV5

-- No Runtime, Tests, private import, validator or external primitive oracle.
theorem source_interval {cursor : Zcash.Encoding.Fields.Cursor} {id : Zcash.Types.Hash32}
    {view : Zcash.Transaction.Supported.View} (decoded : decodeLocal cursor = .ok (id, view)) :
    Identity Model.hash (originalBytes cursor) id :=
  ((decodeLocal_iff _ _ _).mp decoded).2.2

-- FIPS abc; SHA256d fixed independently with OpenSSL.
private def first : Array UInt8 := #[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
  0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
  0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
  0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
private def second : Array UInt8 := #[0x4f, 0x8b, 0x42, 0xc2, 0x2d, 0xd3, 0x72, 0x9b,
  0x51, 0x9b, 0xa6, 0xf6, 0x8d, 0x2d, 0xa7, 0xcc,
  0x5b, 0x2d, 0x60, 0x6d, 0x05, 0xda, 0xed, 0x5a,
  0xd5, 0x12, 0x8c, 0xc0, 0x3e, 0x6c, 0x63, 0x58]

public def main : IO Unit := do
  let message := "abc".toUTF8
  unless (Zcash.Primitives.Sha256.hash message).val.data == first && (double message).val.data == second do
    throw (IO.userError "SHA-256 or SHA256d mismatch")
  -- V1 wire-only example. Neither sentinel belongs to the identity preimage.
  let tx : ByteArray := ⟨#[1,0,0,0,0,0,0,0,0,0]⟩
  let backing := (ByteArray.mk #[0x80]) ++ tx ++ (ByteArray.mk #[0xff])
  let .ok (id, _) := decodeLocal ⟨backing, 1, 1 + tx.size⟩
    | throw (IO.userError "V1 interval not decoded")
  unless id.toWireBytes == (double tx).val do throw (IO.userError "original interval mismatch")
  IO.println "standalone SHA256, SHA256d and bounded V1 identity: ok"
