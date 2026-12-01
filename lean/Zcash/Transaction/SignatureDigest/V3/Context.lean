import Zcash.Transaction.V3.Spec

namespace Zcash.Transaction.SignatureDigest.V3

/-- The raw no-input variant exists even for a transaction without JoinSplits.
An absent target is not an alias for an invalid transparent input index. -/
inductive Target where
  | noTransparentInput
  | transparent (index : Nat) (scriptCode : ByteArray) (amount : Int)
  deriving DecidableEq

/-- The actual raw 32-bit type, not a normalized mode. The transparent
adapter widens a signature byte into this field; the raw helper also accepts
non-byte words and any branch. -/
structure Context where
  branchId : UInt32
  rawHashType : UInt32
  target : Target
  deriving DecidableEq

inductive Error where
  | wire (error : Zcash.Transaction.V3.Error)
  | inputIndex
  | scriptLength
  | amountRange
  | missingAuthorization
  deriving DecidableEq

end Zcash.Transaction.SignatureDigest.V3
