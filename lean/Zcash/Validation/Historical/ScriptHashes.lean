module

public import Zcash.Primitives.ScriptHash.Ripemd160
public import Zcash.Primitives.ScriptHash.Sha1
public import Zcash.Validation.Historical.ScriptShaExec

@[expose] public section

namespace Zcash.Validation.Historical.ScriptHashes

open Zcash.Pools.Transparent.Script Zcash.Primitives.ScriptHash

/-- Raw RIPEMD-160 bytes; no precompile or display encoding. -/
def ripemd160 (input : ByteArray) : { bytes : ByteArray // bytes.size = 20 } :=
  ⟨⟨(Ripemd160.hash input).toArray⟩, (Ripemd160.hash input).size_toArray⟩

/-- Raw SHA-1 bytes, with RFC 3174 applicability on `Sha1.StandardLength`. -/
def sha1 (input : ByteArray) : { bytes : ByteArray // bytes.size = 20 } :=
  ⟨⟨(Sha1.hash input).toArray⟩, (Sha1.hash input).size_toArray⟩

/-- Install the two remaining hash interpretations of the existing ScriptSha
profile. Signature verification is supplied unchanged by the caller. -/
def primitives (verify : ByteArray → ByteArray → ByteArray → Bool) : VM.Primitives :=
  ScriptSha.primitives ⟨ripemd160, sha1, verify⟩

/-- All five Script hash operations, independent of the chosen verifier. -/
def hash (a : VM.Algorithm) (input : ByteArray) : { bytes : ByteArray // bytes.size = a.width } :=
  (primitives (fun _ _ _ => false)).hash a input

end Zcash.Validation.Historical.ScriptHashes
