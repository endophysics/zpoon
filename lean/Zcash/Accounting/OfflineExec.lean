module

public import Zcash.Accounting.Offline

@[expose] public section

namespace Zcash.Accounting.Offline

/-- Total, independently specified configured-profile subsidy and NSM check. -/
def checkSubsidy (height : Nat) (context : SubsidyContext) : Bool :=
  decide (SubsidyAccepted height context)

end Zcash.Accounting.Offline
