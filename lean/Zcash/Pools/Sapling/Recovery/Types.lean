module

public import Zcash.Types

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

structure Call where
  role : String
  input : ByteArray
  output : ByteArray
  deriving DecidableEq, BEq

structure Trace where
  rawSha256 : Zcash.Types.Hash32
  branchId : Nat
  format : Nat
  outputIndex : Nat
  start : Nat
  output : ByteArray
  calls : List Call
  sdkPlaintext : ByteArray
  deriving DecidableEq, BEq

end Zcash.Pools.Sapling.Recovery
