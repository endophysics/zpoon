module

public import Zcash.Primitives.SaplingPRF.Spec
public import Zcash.Primitives.Blake2s256.Exec

@[expose] public section

namespace Zcash.Primitives.SaplingPRF

open Zcash.Types
open Blake2s256 (Digest)

/-- Build the two concatenated wire words in a single buffer. -/
def message (first second : Hash32) : ByteArray :=
  second.appendWireBytes (first.appendWireBytes (ByteArray.emptyWithCapacity 64))

def prfNf (nk rho : Hash32) : Hash32 :=
  let digest := Blake2s256.hash nfPersonalization (message nk rho)
  Hash32.ofWireBytes32 digest.val digest.property

def ivkDigest (ak nk : Hash32) : Digest := Blake2s256.hash ivkPersonalization (message ak nk)

/-- Truncation does not reject zero or impose a scalar-field admission rule. -/
def truncateIvk (digest : Digest) : Ivk :=
  (BitVec.setWidth 251 (Hash32.ofWireBytes32 digest.val digest.property)).toFin

def crhIvk (ak nk : Hash32) : Ivk := truncateIvk (ivkDigest ak nk)

def ivkWord (ivk : Ivk) : Hash32 := (BitVec.ofFin ivk).setWidth 256

def encodeIvk (ivk : Ivk) : ByteArray := (ivkWord ivk).toWireBytes

/-- The byte APIs require an exact 32-byte width for each operand separately.
Neither arbitrary raw word needs to be a compressed point. -/
def prfNfBytes (nk rho : ByteArray) : Option ByteArray :=
  if nk.size = 32 ∧ rho.size = 32 then
    some (Blake2s256.hash nfPersonalization (nk ++ rho)).val
  else none

def crhIvkBytes (ak nk : ByteArray) : Option Ivk :=
  if ak.size = 32 ∧ nk.size = 32 then
    some (truncateIvk (Blake2s256.hash ivkPersonalization (ak ++ nk)))
  else none

end Zcash.Primitives.SaplingPRF
