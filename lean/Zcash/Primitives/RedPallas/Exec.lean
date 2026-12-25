module

public import Zcash.Primitives.RedPallas.Relation
public import Zcash.Primitives.Blake2b512.Exec

@[expose] public section

namespace Zcash.Primitives.RedPallas

open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Pools.Orchard.Statement (Point Scalar pallasR scalarOfInt)

structure DecodedInputs where
  key : Point
  nonce : Point
  scalar : Scalar
  nonceBytes : ByteArray

/-- Keep the source R bytes for hashing; read S directly from the source rather
than copying its slice. The Pallas decoder checks the key's exact width. -/
def decodeInputs (key signature : ByteArray) : Option DecodedInputs :=
  if signature.size = 64 then
    let s := littleEndianValue signature 32 32
    if bound : s < pallasR then do
      let vk ← Pallas.decodeBytes key
      let r := signature.extract 0 32
      let nonce ← Pallas.decodeBytes r
      return ⟨vk, nonce, ⟨s, bound⟩, r⟩
    else none
  else none

/-- `r` is the original R region, `key` the admitted canonical key bytes. -/
def challengeDigest (r key message : ByteArray) : Blake2b512.Digest :=
  Blake2b512.hash personalization (r ++ key ++ message)

def challenge (r key message : ByteArray) : Nat :=
  littleEndianValue (challengeDigest r key message).val 0 64 % pallasR

/-- Deterministic raw signature verification. The surrounding transaction logic
chooses the role, key, and signing message and checks any use-specific admission. -/
def verify (role : Role) (key message signature : ByteArray) : Bool :=
  match decodeInputs key signature with
  | none => false
  | some d =>
    let c : Scalar := ⟨challenge d.nonceBytes key message, Nat.mod_lt _ (by decide)⟩
    let g := Pallas.group
    decide (g.add (g.add (g.scale (scalarOfInt (-(d.scalar.val : Int))) role.base) d.nonce)
      (g.scale c d.key) = .identity)

end Zcash.Primitives.RedPallas
