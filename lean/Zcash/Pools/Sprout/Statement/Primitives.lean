module

public import Zcash.Pools.Sprout.NoteTree.Compression
public import Zcash.Primitives.Sha256.Exec

@[expose] public section

namespace Zcash.Pools.Sprout.Statement

open Zcash.Types

/-- The first four bits of the original 256-bit container are not secret bits.
The low four bits of the first byte occupy bits 0–3 of this little-endian
container, followed by the remaining 31 bytes without a bit reversal. -/
abbrev SpendingSecret := BitVec 252
abbrev RhoSeed := BitVec 252

/-- Index zero represents protocol slot 1, index one protocol slot 2. -/
abbrev Slot := Fin 2

def indexBit (slot : Slot) : Fin 2 := slot

def addrDomain : Fin 16 := 0b1100
def nfDomain : Fin 16 := 0b1110
def macDomain (slot : Slot) : Fin 16 := if indexBit slot = 0 then 0b0000 else 0b0100
def rhoDomain (slot : Slot) : Fin 16 := if indexBit slot = 0 then 0b0010 else 0b0110

/-- Insert the high nibble of the first byte, not the high four bits at the
other end of the little-endian wire container. -/
def prfHead (domain : Fin 16) (secret : BitVec 252) : Hash32 :=
  BitVec.ofNat 256 (secret.toNat % 16 + 16 * domain.val + 256 * (secret.toNat / 16))

/-- SHA-256 compression with the FIPS IV over exactly one unpadded block.
This is the same compression primitive as a Sprout tree node. -/
def prfAddr (secret : SpendingSecret) (tag : UInt8) : Hash32 :=
  NoteTree.compress (prfHead addrDomain secret) (BitVec.ofNat 256 tag.toNat)

def prfNf (secret : SpendingSecret) (rho : Hash32) : Hash32 :=
  NoteTree.compress (prfHead nfDomain secret) rho

def prfMac (secret : SpendingSecret) (slot : Slot) (hSig : Hash32) : Hash32 :=
  NoteTree.compress (prfHead (macDomain slot) secret) hSig

def prfRho (phi : RhoSeed) (slot : Slot) (hSig : Hash32) : Hash32 :=
  NoteTree.compress (prfHead (rhoDomain slot) phi) hSig

/-- Sprout `ValueType` is an unsigned 64-bit integer, not a scalar-field
representative and not a contextual MAX_MONEY amount. -/
structure Note where
  addressKey : Hash32
  value : UInt64
  rho : Hash32
  trapdoor : Hash32

def Note.commitmentMessage (note : Note) : ByteArray :=
  let out := Hash32.appendWireBytes ((ByteArray.emptyWithCapacity 105).push 0xb0) note.addressKey
  let out := Zcash.Encoding.Fields.appendLE out 8 note.value.toNat
  Hash32.appendWireBytes (Hash32.appendWireBytes out note.rho) note.trapdoor

/-- Full, padded SHA-256, not one compression or SHA256d. -/
def Note.commitment (note : Note) : Hash32 :=
  (Zcash.Primitives.Sha256.hash note.commitmentMessage).toHash32

end Zcash.Pools.Sprout.Statement
