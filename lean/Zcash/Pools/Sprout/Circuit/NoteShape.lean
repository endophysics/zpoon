module

public import Zcash.Pools.Sprout.Circuit.Note
public import Zcash.Pools.Sprout.Circuit.Sha256Shape

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

private theorem prfProgram_primaryCount (s : Build) (domain : Fin 16) (secret : Vector Bit 252)
    (tail : Vector Bit 256) :
    ((prfProgram domain secret tail).run s).2.primaryCount = s.primaryCount :=
  sha256Block_primaryCount s (prfPreimage domain secret tail)

theorem addressProgram_primaryCount (s : Build) (secret : Vector Bit 252) :
    ((addressProgram secret).run s).2.primaryCount = s.primaryCount :=
  prfProgram_primaryCount s Statement.addrDomain secret (Vector.replicate 256 (.literal false))

theorem nullifierProgram_primaryCount (s : Build) (secret : Vector Bit 252) (rho : Vector Bit 256) :
    ((nullifierProgram secret rho).run s).2.primaryCount = s.primaryCount :=
  prfProgram_primaryCount s Statement.nfDomain secret rho

theorem macProgram_primaryCount (s : Build) (nonce : Bool) (secret : Vector Bit 252) (hSig : Vector Bit 256) :
    ((macProgram nonce secret hSig).run s).2.primaryCount = s.primaryCount :=
  prfProgram_primaryCount s (Statement.macDomain (nonceSlot nonce)) secret hSig

theorem rhoProgram_primaryCount (s : Build) (nonce : Bool) (phi : Vector Bit 252) (hSig : Vector Bit 256) :
    ((rhoProgram nonce phi hSig).run s).2.primaryCount = s.primaryCount :=
  prfProgram_primaryCount s (Statement.rhoDomain (nonceSlot nonce)) phi hSig

theorem commitmentProgram_primaryCount (s : Build) (address : Vector Bit 256) (value : Vector Bit 64)
    (rho trapdoor : Vector Bit 256) :
    ((commitmentProgram address value rho trapdoor).run s).2.primaryCount = s.primaryCount :=
  sha256Note_primaryCount s (commitmentPreimage address value rho trapdoor)

private theorem prfProgram_shape (domain : Fin 16) (secret : Vector Bit 252) (tail : Vector Bit 256) :
    Program.ShapeEq (prfProgram domain secret tail) (prfProgram domain secret tail) :=
  sha256Block_shape (prfPreimage domain secret tail)

theorem addressProgram_shape (secret : Vector Bit 252) :
    Program.ShapeEq (addressProgram secret) (addressProgram secret) :=
  prfProgram_shape Statement.addrDomain secret (Vector.replicate 256 (.literal false))

theorem nullifierProgram_shape (secret : Vector Bit 252) (rho : Vector Bit 256) :
    Program.ShapeEq (nullifierProgram secret rho) (nullifierProgram secret rho) :=
  prfProgram_shape Statement.nfDomain secret rho

theorem macProgram_shape (nonce : Bool) (secret : Vector Bit 252) (hSig : Vector Bit 256) :
    Program.ShapeEq (macProgram nonce secret hSig) (macProgram nonce secret hSig) :=
  prfProgram_shape (Statement.macDomain (nonceSlot nonce)) secret hSig

theorem rhoProgram_shape (nonce : Bool) (phi : Vector Bit 252) (hSig : Vector Bit 256) :
    Program.ShapeEq (rhoProgram nonce phi hSig) (rhoProgram nonce phi hSig) :=
  prfProgram_shape (Statement.rhoDomain (nonceSlot nonce)) phi hSig

theorem commitmentProgram_shape (address : Vector Bit 256) (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) :
    Program.ShapeEq (commitmentProgram address value rho trapdoor) (commitmentProgram address value rho trapdoor) :=
  sha256Note_shape (commitmentPreimage address value rho trapdoor)

end Zcash.Pools.Sprout.Circuit
