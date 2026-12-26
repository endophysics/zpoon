module

import Zcash.Primitives.RedPallas
meta import Zcash.Primitives.RedPallas

open Zcash.Types Zcash.Primitives.RedPallas

example (role : Role) (key msg sig : ByteArray) (accepted : verify role key msg sig = true) :
    Valid role key msg sig := (verify_iff role key msg sig).mp accepted

-- Configured NU7 history H413, transaction 1. Hash32 numerals below are
-- integers; toWireBytes restores the original little-endian octets.
private def wire (n : Hash32) := n.toWireBytes

public def main : IO Unit := do
  let msg := wire 0xae931319adbb2ded44f86e33b9ab307a9fd428a91948541481d5aeb0203dbe68
  let changed := msg.set! 0 0x69
  let rk := wire 0x02d8000e691cbb04e7e3b1cf0e02d81f591154b5b7daac92ad3141aa220c1b51
  let spend := wire 0x88be45f7524d275808cf5e6e609afb47a60770fe47df7e6275ed6720cb0cd9ac ++
    wire 0x35c7469b58ce02252a66b96a1d3d41716b73f7c2fe265c4c150623e4a2ffc865
  let bvk := wire 0xa2139743b29962463c3fd431908f91630fdf1f4163f1f6c160cf661ebc1ca0f3
  let binding := wire 0x305dd319b05426976c2a6e1733ea27ca92d0646474b322dc7c4b3a96ae5a7f7d ++
    wire 0x314346b42faefb27c86682b3d30a060fdbf0eb67bd9331c719979cd8f0e180f6
  unless verify .spendAuth rk msg spend && verify .binding bvk msg binding do
    throw (IO.userError "original signature rejected")
  if verify .spendAuth rk changed spend || verify .binding bvk changed binding then
    throw (IO.userError "changed message accepted")
  if verify .binding rk msg spend || verify .spendAuth bvk msg binding then
    throw (IO.userError "opposite role accepted")
  IO.println "ok: H413 SpendAuth and Binding, changed messages and opposite roles"
