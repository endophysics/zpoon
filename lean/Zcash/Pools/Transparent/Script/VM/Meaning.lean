module

public import Zcash.Pools.Transparent.Script.VM.Types

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- `verify` denotes strict DER parsing, secp256k1 point/scalar admission,
high-S normalization and ECDSA over the raw digest. It does not interpret a
script, a transaction, a hash type, a location or the result of a prior call. -/
structure Primitives where
  hash : (algorithm : Algorithm) → ByteArray → { bytes : ByteArray // bytes.size = algorithm.width }
  verify : (key der digest : ByteArray) → Bool

def Meaning (p : Primitives) : Event → Prop
  | .attempt _ => True
  | .hash _ algorithm input output => output = (p.hash algorithm input).val
  | .verify trial message result => result = p.verify trial.candidate.key trial.der message

end Zcash.Pools.Transparent.Script.VM
