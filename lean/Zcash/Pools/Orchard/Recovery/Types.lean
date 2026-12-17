module

public import Zcash.Types

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- An ordered primitive observation. Inputs are exact byte strings, not digests
of requests. The outer receipt supplies the full prepared job identity. -/
structure Call where
  role : String
  input : ByteArray
  output : ByteArray
  deriving DecidableEq, BEq

/-- Per-Action observations scoped to an Ironwood coinbase receipt. The SDK
plaintext is reconstructed from its returned note and complete memo, not
from the auxiliary decryption transcript. -/
structure Trace where
  rawSha256 : Zcash.Types.Hash32
  branchId : Nat
  actionIndex : Nat
  action : ByteArray
  calls : List Call
  sdkPlaintext : ByteArray
  deriving DecidableEq, BEq

end Zcash.Pools.Orchard.Recovery
