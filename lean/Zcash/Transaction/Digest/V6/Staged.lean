module

public import Zcash.Transaction.Digest.V5.Staged

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Staged

/-- The stage can name an inherited ZIP 244 role, but the request identity is
unambiguously V6 at every layer. The signing request is not the input index. -/
def scope (job occurrence index : Nat) (signingRequest : Option Nat) :
    Zcash.Transaction.Digest.V5.Staged.Scope :=
  { job, occurrence, index, signingRequest, version := some 6 }

end Zcash.Transaction.Digest.V6.Staged
