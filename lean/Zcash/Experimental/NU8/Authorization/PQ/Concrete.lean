module

public import Zcash.Experimental.NU8.Authorization.PQ.Spec
public import Zcash.Primitives.Blake2b512.Exec
public import Zcash.Primitives.Blake2s256.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.Bonsai

def shortParameter : ShortDomain → Zcash.Primitives.Blake2s256.Personalization
  | .tree => ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, by decide⟩
  | .wot => ⟨"ZPQWOTv1".toUTF8, by decide⟩

def longParameter : LongDomain → Zcash.Primitives.Blake2b512.Personalization
  | .tree => ⟨⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, by decide⟩
  | .message => ⟨⟨#[90, 80, 81, 77, 83, 71, 118, 49, 0, 0, 0, 0, 0, 0, 0, 0]⟩, by decide⟩
  | .digest => ⟨⟨#[90, 80, 81, 68, 71, 83, 118, 49, 0, 0, 0, 0, 0, 0, 0, 0]⟩, by decide⟩

def full32 (d : Zcash.Primitives.Blake2s256.Digest) : Full32 :=
  ⟨bytes d.val, by
    change d.val.data.toList.length = 32
    rw [Array.length_toList]
    exact d.property⟩

def full64 (d : Zcash.Primitives.Blake2b512.Digest) : Full64 :=
  ⟨bytes d.val, by
    change d.val.data.toList.length = 64
    rw [Array.length_toList]
    exact d.property⟩

def buffer (b : Bytes) : ByteArray := ⟨b.toArray⟩

theorem shortParameter_exact (d : ShortDomain) :
    bytes (shortParameter d).val = shortPersonalization d := by
  cases d <;> decide

theorem longParameter_exact (d : LongDomain) :
    bytes (longParameter d).val = longPersonalization d := by
  cases d <;> decide

/-- The locally executed, full-output hash interpretations. -/
def concrete : Hashes where
  blake2s d m := full32 (Zcash.Primitives.Blake2s256.hash (shortParameter d) (buffer m))
  blake2b d m := full64 (Zcash.Primitives.Blake2b512.hash (longParameter d) (buffer m))

/-- A local verifier can be paired with an independently interpreted SHA provider.
This does not assert anything about a native Bonsai implementation. -/
def localAdapter (sha : Zcash.Primitives.Sha256.Interpretation) : PQ.Adapter where
  verify _ := verify concrete
  sha256 _ := sha

end Zcash.Experimental.NU8.Authorization.PQ.Bonsai
