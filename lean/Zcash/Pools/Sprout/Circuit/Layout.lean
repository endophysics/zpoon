module

public import Zcash.Pools.Sprout.Circuit.Wire
public import Zcash.Pools.Sprout.Statement.Relation

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

/-- Allocation order of one authentication path. Position bit zero is the
    leaf-level selector; the independent final bit gates only membership. -/
structure PathPorts where
  siblings : Vector (Vector Bit 256) 29
  positions : Vector Bit 29
  enforce : Bit

/-- Old-note public digests, secret inputs, and the fields needed to recover
    the very same note used by the commitment and path computation. -/
structure OldPorts where
  value : Vector Bit 64
  secret : Vector Bit 252
  rho : Vector Bit 256
  trapdoor : Vector Bit 256
  address : Vector Bit 256
  nullifier : Vector Bit 256
  mac : Vector Bit 256
  path : PathPorts

structure NewPorts where
  value : Vector Bit 64
  address : Vector Bit 256
  rho : Vector Bit 256
  trapdoor : Vector Bit 256
  commitment : Vector Bit 256

/-- These are handles into the generated constraint system, not a second
    source of independently supplied semantic witness values. Amounts are
    stored least significant bit first; digest wires are in wire-byte order. -/
structure Layout where
  vpubOld : Vector Bit 64
  vpubNew : Vector Bit 64
  anchor : Vector Bit 256
  hSig : Vector Bit 256
  phi : Vector Bit 252
  old : Vector OldPorts 2
  total : Vector Bit 64
  new : Vector NewPorts 2

/-- The archived `witness_bits` loop allocates one raw Boolean row per bit. -/
def allocBitsWith (bits : Vector (Lookup → Bool) n) : Program (Vector Bit n) :=
  Vector.ofFnM fun i => Bit.alloc (bits.get i)

def allocBits (bits : Vector Bool n) : Program (Vector Bit n) :=
  allocBitsWith (bits.map fun b _ => b)

end Zcash.Pools.Sprout.Circuit
