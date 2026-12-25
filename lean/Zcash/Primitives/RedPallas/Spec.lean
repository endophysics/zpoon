module

public import Zcash.Primitives.Pallas.Concrete
public import Zcash.Primitives.Blake2b512.Model

@[expose] public section

namespace Zcash.Primitives.RedPallas

open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Pools.Orchard.Statement (Point Primitives pallasR)

inductive Role where
  | spendAuth
  | binding
  deriving DecidableEq, BEq, Repr

def Role.base : Role → Point
  | .spendAuth => Pallas.spendBase
  | .binding => Pallas.randomnessBase

def Role.protocolBase (p : Primitives) : Role → Point
  | .spendAuth => p.groupHash "z.cash:Orchard" "G"
  | .binding => p.groupHash "z.cash:Orchard-cv" "r"

/-- The selected role's GroupHash agreement. There is no value-base premise for
signature verification; deriving a binding key is a separate operation. -/
def RoleBaseAgreement (p : Primitives) (role : Role) : Prop :=
  (role.protocolBase p).representation = role.base.representation

def personalization : Blake2b512.Personalization := ⟨"Zcash_RedPallasH".toUTF8, by decide⟩

/-- The `concretereddsa` hash-to-scalar, with the original R slice and the
canonical key representation. The BLAKE parameter block selects 64 output
bytes, no key, no salt and sequential mode. -/
def challengeSpec (r key message : ByteArray) : Nat :=
  littleEndianValue (Blake2b512.Model.hash personalization (r ++ key ++ message)).val 0 64 % pallasR

/-- NU5-onward wire admission. Canonical encoding is a relation, rather than a
requirement that the executable decoder succeed. In particular S is not reduced. -/
structure Encoded (key signature : ByteArray) (vk nonce : Point) (s : Nat) : Prop where
  signatureWidth : signature.size = 64
  keyCanonical : Pallas.encode vk = key
  nonceCanonical : Pallas.encode nonce = signature.extract 0 32
  scalarValue : s = littleEndianValue signature 32 32
  scalarRange : s < pallasR

/-- `concretereddsa`, specialized to the cofactor-one Pallas group. Neither the
key nor R is required to be nonidentity here. The Action randomized-key rule is
separate. No signing-key knowledge or signature security is asserted. -/
def ValidAtBase (base : Point) (key message signature : ByteArray) : Prop :=
  ∃ (vk nonce : Point) (s : Nat), Encoded key signature vk nonce s ∧
    -(s • Pallas.toSW base) + Pallas.toSW nonce +
      challengeSpec (signature.extract 0 32) (Pallas.encode vk) message • Pallas.toSW vk = 0

def Valid (role : Role) (key message signature : ByteArray) : Prop :=
  ValidAtBase role.base key message signature

def ProtocolValid (p : Primitives) (role : Role) (key message signature : ByteArray) : Prop :=
  ValidAtBase (role.protocolBase p) key message signature

end Zcash.Primitives.RedPallas
