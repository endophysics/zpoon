module

public import Zcash.Transaction.Legacy.Spec
public import Zcash.Transaction.SignatureDigest.V3.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

/-- `none` is the C++ NOT_AN_INPUT sentinel, not input zero. -/
def selectedIndex (ctx : Context) : Option Nat :=
  match ctx.target with
  | .noTransparentInput => none
  | .transparent i _ _ => some i

def selectedScript (ctx : Context) : ByteArray :=
  match ctx.target with
  | .noTransparentInput => ByteArray.empty
  | .transparent _ script _ => script

end Zcash.Transaction.SignatureDigest.Sprout
