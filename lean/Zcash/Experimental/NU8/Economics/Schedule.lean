module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Economics.Spec
public import Zcash.Experimental.NU8.Fees.ReserveExec
public import Zcash.Experimental.NU8.Zip219.RuleExec
public import Zcash.Accounting.Historical.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Accounting.Historical

def Plan.scope (p : Plan) : Fees.Scope := .feesAndFields p.funding

/-- The state embedding has no FDLDF history at the activation cut. A supplied
later snapshot is not initialized again, even if the H3 streams have ended. -/
def Opening (s : Acceptance.State) : Prop :=
  s.profile.consensus.activations.nu8 = some (s.height + 1) → s.fdldf = 0

instance (s) : Decidable (Opening s) := by unfold Opening; infer_instance

def Schedule (s : Acceptance.State) (p : Plan) : Prop :=
  FundingSchedule s.profile s.parent.economics p

def plan (s : Acceptance.State) : Except Acceptance.Failure Plan :=
  let co := s.profile.consensus
  let h := s.height + 1
  if (Zip219.resolve s.profile s.cut.candidate).toOption ≠ some true then .error (.unsupported "deployment")
  else if ¬ Opening s then .error (.rejected "fdldfOpening")
  else if scheduledLockboxDisbursements co h ≠ [] then .error (.unsupported "disbursement")
  else match Fees.reserve co h s.reserve 0 0 with
    | none => .error (.unsupported "subsidyDomain")
    | some basis =>
      .ok ⟨revision,decision,s.cut,basis.scheduled,basis.base.additionalSubsidy,
        deferredContribution (rewardsAt co h) co h basis.subsidy, future co h basis.subsidy,
        payments co h basis.subsidy⟩

end Zcash.Experimental.NU8.Economics
