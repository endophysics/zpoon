module

public import Zcash.Pools.Orchard.Statement.Balance
public import Zcash.Primitives.Blake2b512.Model

@[expose] public section

namespace Zcash.Primitives.RedPallas

open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Pools.Orchard.Statement (Point Primitives pallasR)

inductive Role where
  | spendAuth
  | binding
  deriving DecidableEq, BEq, Repr

def Role.protocolBase (p : Primitives) : Role → Point
  | .spendAuth => p.groupHash "z.cash:Orchard" "G"
  | .binding => p.groupHash "z.cash:Orchard-cv" "r"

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
  keyCanonical : vk.representation.toWireBytes = key
  nonceCanonical : nonce.representation.toWireBytes = signature.extract 0 32
  scalarValue : s = littleEndianValue signature 32 32
  scalarRange : s < pallasR

end Zcash.Primitives.RedPallas
