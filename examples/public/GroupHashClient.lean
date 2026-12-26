module

import Zcash.Primitives.Pallas.GroupHash.Bases
import Zcash.Primitives.Pallas.GroupHash.Ledger
meta import Zcash.Primitives.Pallas.GroupHash

open Zcash.Primitives.Pallas Zcash.Primitives.Pallas.GroupHash
open Zcash.Pools.Orchard.Statement (Primitives)
open Zcash.Primitives.RedPallas (Role ProtocolValid verify)

example (j : Fin 1024) :
    hash (Generators.bytes "z.cash:SinsemillaS") (Generators.le32 j) = some (Generators.S j) :=
  ledger.s j

example (p : Primitives) : FixedBaseAgreement (specialize p) := fixedBaseAgreement p

example (p : Primitives) (role : Role) (vk m sig : ByteArray) (ok : verify role vk m sig = true) :
    ProtocolValid (specialize p) role vk m sig := (verify_iff p role vk m sig).mp ok

public def main : IO Unit := do
  -- Published non-registry pasta_curves 0.6.1 test_hash_to_curve point.
  let some point := hash "z.cash:test".toUTF8.data.toList "Trans rights now!".toUTF8.data.toList
    | throw (IO.userError "valid byte input refused")
  unless point.representation == 0x1818cda31ffdc8c3ff23df3d88c26f952340257d0f187a0236695c9b640b6bd3 do
    throw (IO.userError "non-registry point mismatch")
  let binary := [0, 0xff, 0, 0x80]
  unless (hash (List.replicate 227 0) binary).isSome && (hash (List.replicate 228 0) binary).isNone do
    throw (IO.userError "domain boundary mismatch")
  IO.println "ok: published non-registry point and binary 227/228-byte domain boundary"
