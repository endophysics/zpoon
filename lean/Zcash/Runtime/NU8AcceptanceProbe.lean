import Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8RedPallas
import Zcash.Validation.Historical.Ironwood.LocalDecision

open Lean Zcash.Runtime Zcash.Experimental.NU8

/-- Probe-only zero-fee projection. Use the same reserve and active funding
calculations as `Economics.plan` without synthesizing a parent or issuing a
block verdict. This command is not part of the shared selection backend. -/
private def rewards (path height reserve : String) : IO Unit := do
  let some h := height.toNat? | throw (IO.userError "expected candidate height")
  let some r := reserve.toNat? | throw (IO.userError "expected parent reserve")
  let profile ← IO.ofExcept (NU8Prefix.decodeProfile (← IO.FS.readBinFile path))
  let .ok (.modern _) := Acceptance.Deployment.select profile h
    | return ← NU8Acceptance.run ["--deployment",path,height]
  let co := profile.consensus
  let some basis := Fees.reserve co h r 0 0
    | return ← IO.println (Json.mkObj [("status",.str "unsupported"),("reason",.str "subsidyDomain")]).compress
  let deferred := Zcash.Validation.Historical.deferredContribution
    (Zcash.Upgrades.Historical.rewardsAt co h) co h basis.subsidy
  IO.println (Json.mkObj [("status",.str "parameters"),("profile",toJson profile.profileSha256),
    ("scheduled",toJson basis.scheduled),("additional",toJson basis.base.additionalSubsidy),
    ("subsidy",toJson basis.subsidy),("reserve",toJson basis.child),
    ("deferred",toJson deferred),("fdldf",toJson (Economics.future co h basis.subsidy))]).compress

private def withEconomics (run : List String → IO Unit) : List String → IO Unit
  | ["--economics",profile,height,reserve] => rewards profile height reserve
  | args => run args

def main : List String → IO Unit :=
  withEconomics fun args =>
    NU8Acceptance.run args (some NU8RedPallas.observed)
      (some Zcash.Validation.Historical.Ironwood.LocalDecision.check)
