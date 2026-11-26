import Zcash.Accounting.Offline

namespace Zcash.Accounting.Offline

/-- Total, independently specified configured-profile subsidy and NSM check. -/
def checkSubsidy (height : Nat) (context : SubsidyContext) : Bool :=
  decide (SubsidyAccepted height context)

end Zcash.Accounting.Offline
