module

public import Zcash.Primitives.RedPallas.Spec
public import Zcash.Primitives.Pallas.Concrete

@[expose] public section

namespace Zcash.Primitives.RedPallas

open Zcash.Pools.Orchard.Statement (Point Primitives)

def Role.base : Role → Point
  | .spendAuth => Pallas.spendBase
  | .binding => Pallas.randomnessBase

/-- The selected role's GroupHash agreement. There is no value-base premise for
signature verification; deriving a binding key is a separate operation. -/
def RoleBaseAgreement (p : Primitives) (role : Role) : Prop :=
  (role.protocolBase p).representation = role.base.representation

/-- `concretereddsa`, specialized to the cofactor-one Pallas group. Neither the
key nor R is required to be nonidentity here. The Action randomized-key rule is
separate. No signing-key knowledge or signature security is asserted. -/
def ValidAtBase (base : Point) (key message signature : ByteArray) : Prop :=
  ∃ (vk nonce : Point) (s : Nat), Encoded key signature vk nonce s ∧
    -(s • Pallas.toSW base) + Pallas.toSW nonce +
      challengeSpec (signature.extract 0 32) vk.representation.toWireBytes message • Pallas.toSW vk = 0

def Valid (role : Role) (key message signature : ByteArray) : Prop :=
  ValidAtBase role.base key message signature

def ProtocolValid (p : Primitives) (role : Role) (key message signature : ByteArray) : Prop :=
  ValidAtBase (role.protocolBase p) key message signature

end Zcash.Primitives.RedPallas
