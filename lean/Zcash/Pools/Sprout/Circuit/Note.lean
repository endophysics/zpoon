module

public import Zcash.Pools.Sprout.Circuit.Hash
public import Zcash.Pools.Sprout.Circuit.NotePreimage

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

def prfProgram (domain : Fin 16) (secret : Vector Bit 252) (tail : Vector Bit 256) :
    Program (Vector Bit 256) := sha256Block (prfPreimage domain secret tail)

def addressProgram (secret : Vector Bit 252) : Program (Vector Bit 256) :=
  prfProgram Statement.addrDomain secret (Vector.replicate 256 (.literal false))

def nullifierProgram (secret : Vector Bit 252) (rho : Vector Bit 256) : Program (Vector Bit 256) :=
  prfProgram Statement.nfDomain secret rho

def macProgram (nonce : Bool) (secret : Vector Bit 252) (hSig : Vector Bit 256) :
    Program (Vector Bit 256) := prfProgram (Statement.macDomain (nonceSlot nonce)) secret hSig

def rhoProgram (nonce : Bool) (phi : Vector Bit 252) (hSig : Vector Bit 256) :
    Program (Vector Bit 256) := prfProgram (Statement.rhoDomain (nonceSlot nonce)) phi hSig

def commitmentProgram (address : Vector Bit 256) (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) :
    Program (Vector Bit 256) := sha256Note (commitmentPreimage address value rho trapdoor)

end Zcash.Pools.Sprout.Circuit
