module

public import Zcash.Pools.Sprout.Circuit.Wire
public import Zcash.Pools.Sprout.Statement.Primitives

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

/-- `false` is the first slot and `true` the second, for both input MACs
    and output rho derivation. -/
def nonceSlot (nonce : Bool) : Statement.Slot := if nonce then 1 else 0

def prfDomainBits (domain : Fin 16) : Vector Bit 4 :=
  #v[.literal (domain.val.testBit 3), .literal (domain.val.testBit 2),
    .literal (domain.val.testBit 1), .literal (domain.val.testBit 0)]

/-- Four domain bits, then the 252 secret bits of the first wire container,
    then the 256 bits of the second container. There is no SHA padding. -/
def prfPreimage (domain : Fin 16) (secret : Vector Bit 252) (tail : Vector Bit 256) : Vector Bit 512 :=
  prfDomainBits domain ++ secret ++ tail

/-- The historical commitment discriminator is the byte `0xb0`, MSB first. -/
def commitmentPrefix : Vector Bit 8 :=
  #v[.literal true, .literal false, .literal true, .literal true,
    .literal false, .literal false, .literal false, .literal false]

/-- SHA message, excluding padding: `0xb0 || a_pk || value_LE || rho || r`.
    `value` arrives in little-endian *byte* order with each byte MSB first. -/
def commitmentPreimage (address : Vector Bit 256) (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) :
    Vector Bit 840 := commitmentPrefix ++ address ++ value ++ rho ++ trapdoor

end Zcash.Pools.Sprout.Circuit
