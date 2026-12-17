module

public import Zcash.Transaction.V3.Spec
public import Zcash.Transaction.SignatureDigest.Context

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

inductive Error where
  | wire (error : Zcash.Transaction.V3.Error)
  | inputIndex
  | scriptLength
  | amountRange
  | missingAuthorization
  deriving DecidableEq

end Zcash.Transaction.SignatureDigest.V3
