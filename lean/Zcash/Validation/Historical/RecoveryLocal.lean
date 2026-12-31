module

public import Zcash.Validation.Historical.RecoveryKeys
public import Zcash.Pools.Sapling.Recovery.Aead
public import Zcash.Pools.Orchard.Recovery.Local

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryLocal

/-- Each selection extends, and cannot override, the existing key checker. -/
def aeadOnly : RecoveryKeys.Profile :=
  ⟨Zcash.Pools.Sapling.Recovery.aeadAnswer, Zcash.Pools.Orchard.Recovery.aeadAnswer⟩

def commitmentOnly : RecoveryKeys.Profile := { ironwood := Zcash.Pools.Orchard.Recovery.commitmentAnswer }

def profile : RecoveryKeys.Profile :=
  ⟨Zcash.Pools.Sapling.Recovery.aeadAnswer, Zcash.Pools.Orchard.Recovery.localAnswer⟩

end Zcash.Validation.Historical.RecoveryLocal
