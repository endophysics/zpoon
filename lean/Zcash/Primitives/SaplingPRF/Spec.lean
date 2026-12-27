module

public import Zcash.Primitives.Blake2s256.Model
public import Zcash.Types

@[expose] public section

namespace Zcash.Primitives.SaplingPRF

open Blake2s256

abbrev Ivk := Fin (2^251)

def nfPersonalization : Personalization := ⟨"Zcash_nf".toUTF8, by decide⟩
def ivkPersonalization : Personalization := ⟨"Zcashivk".toUTF8, by decide⟩

namespace Spec

/-- The selected protocol's diagram: first raw word followed by second raw
word. No padding, prefix or point admission is part of this relation. -/
def message (first second : Digest) : ByteArray := first.val ++ second.val

/-- `concreteprfs`: unkeyed, unsalted, sequential BLAKE2s-256. The conceptual
PRF key is a *message* component. All 32 digest bytes are the nullifier. -/
def prfNf (nk rho : Digest) : Digest := Model.hash nfPersonalization (message nk rho)

/-- `concretecrhivk`: take the low 251 bits of the full 32-byte digest. -/
def ivkDigest (ak nk : Digest) : Digest := Model.hash ivkPersonalization (message ak nk)

def crhIvk (ak nk : Digest) : Ivk :=
  Fin.ofNat _ (Zcash.Encoding.Fields.littleEndianValue (ivkDigest ak nk).val 0 32)

end Spec
end Zcash.Primitives.SaplingPRF
