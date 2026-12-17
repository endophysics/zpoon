module

public import Zcash.Transaction.SignatureDigest.Context
public import Zcash.Transaction.V4.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

/-- Failures before primitive hashing begins.  These classify V4 source decoding
separately from representability of the explicit signing context. -/
inductive Error where
  | wire (error : Zcash.Transaction.V4.Error)
  | inputIndex
  | scriptLength
  | amountRange
  | missingAuthorization
  deriving DecidableEq

end Zcash.Transaction.SignatureDigest.V4
