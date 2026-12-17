module

@[expose] public section

namespace Zcash.Transaction.SignatureDigest

/-- The no-input target is not an alias for an invalid transparent input
index; transactions with transparent inputs may still use it. -/
inductive Target where
  | noTransparentInput
  | transparent (index : Nat) (scriptCode : ByteArray) (amount : Int)
  deriving DecidableEq

/-- Raw pre-V5 signing data. Selection masks never normalize `rawHashType`.
The authorization-facing wrappers widen a signature byte into this field. -/
structure Context where
  branchId : UInt32
  rawHashType : UInt32
  target : Target
  deriving DecidableEq

/-- Describe request association independently of which transaction grammar
selected the signing bytes. The no-input target consistently uses zero. -/
def Context.targetIndex : Context → Nat
  | { target := .noTransparentInput, .. } => 0
  | { target := .transparent index _ _, .. } => index

end Zcash.Transaction.SignatureDigest
