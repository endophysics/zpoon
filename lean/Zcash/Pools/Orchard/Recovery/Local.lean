module

public import Zcash.Pools.Orchard.Recovery.Keys
public import Zcash.Pools.Orchard.Recovery.Aead
public import Zcash.Pools.Orchard.Recovery.Commitment

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The outer option denotes ownership. Authentication failure (`some none`)
    is final. No alternate decryption or commitment provider is consulted. -/
def localAnswer (op : Operation) : Option (Option ByteArray) :=
  (aeadAnswer op).orElse fun _ => commitmentAnswer op

/-- The remaining fields describe operations outside this plan's domains. -/
def localPrimitives (p : Primitives) : Primitives :=
  keyPrimitives (commitmentPrimitives (aeadPrimitives p))

end Zcash.Pools.Orchard.Recovery
