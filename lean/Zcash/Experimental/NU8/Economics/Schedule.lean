module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Fees.ReserveProofs
public import Zcash.Experimental.NU8.Zip219.RuleProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Accounting.Historical

structure Plan where
  revision : String
  decision : String
  cut : Fees.Cut
  scheduled : Int
  additional : Int
  deferred : Int
  fdldf : Int
  required : List CoinbaseOutputObligation
  deriving DecidableEq

def Plan.subsidy (p : Plan) := p.scheduled + p.additional

def Plan.funding (p : Plan) : Fees.Funding :=
  ⟨p.cut,p.subsidy,deposits p.deferred p.fdldf⟩

def Plan.scope (p : Plan) : Fees.Scope := .feesAndFields p.funding

/-- The state embedding has no FDLDF history at the activation cut. A supplied
later snapshot is not initialized again, even if the H3 streams have ended. -/
def Opening (s : Acceptance.State) : Prop :=
  s.profile.consensus.activations.nu8 = some (s.height + 1) → s.fdldf = 0

instance (s) : Decidable (Opening s) := by unfold Opening; infer_instance

/-- A zero-contribution check only for the parent debit and parameter domain.
Actual fee and removal credits are checked separately over the resolved rows. -/
def Schedule (s : Acceptance.State) (p : Plan) : Prop :=
  let co := s.profile.consensus
  let h := s.height + 1
  let total := sourceTotalBlockSubsidy co h s.reserve
  Zip219.Context s.profile s.cut.candidate true ∧ Opening s ∧
  sourceScheduledLockboxDisbursements co h = [] ∧
  (∃ basis, Fees.ReserveSource co h s.reserve 0 0 basis) ∧
  p = ⟨revision,decision,s.cut,sourceBlockSubsidy co h,sourceAdditionalBlockSubsidy co h s.reserve,
    sourceDeferredContribution co h total,sourceFuture co h total,sourcePayments co h total⟩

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

theorem plan_iff (s p) : plan s = .ok p ↔ Schedule s p := by
  let co := s.profile.consensus
  let h := s.height + 1
  have valid : (∃ b, Fees.ReserveSource co h s.reserve 0 0 b) ↔
      ∃ b, Fees.reserve co h s.reserve 0 0 = some b := by simp only [Fees.reserve_iff]
  unfold Schedule plan
  dsimp only
  have ctx : Zip219.Context s.profile s.cut.candidate true ↔
      (Zip219.resolve s.profile s.cut.candidate).toOption = some true := by
    rw [← Zip219.resolve_iff]
    cases Zip219.resolve s.profile s.cut.candidate <;> simp [Except.toOption]
  rw [ctx, valid]
  change _ ↔ _ ∧ _ ∧ scheduledLockboxDisbursements co h = [] ∧ _ ∧ _
  split
  · rename_i bad; simp [bad]
  split
  · rename_i bad; simp [bad]
  split
  · rename_i bad; simp [show scheduledLockboxDisbursements co h ≠ [] from bad]
  rename_i selected' zero disb
  have selected := Decidable.not_not.mp selected'
  have opened := Decidable.not_not.mp zero
  have empty : scheduledLockboxDisbursements co h = [] := Decidable.not_not.mp disb
  cases basis : Fees.reserve co h s.reserve 0 0 with
  | none => simp
  | some b =>
    have checked := (Fees.reserve_iff ..).mp basis
    have scheduled := checked.2.2.1
    have subsidy := checked.subsidy_agreement
    have additional : b.base.additionalSubsidy = sourceAdditionalBlockSubsidy co h s.reserve := by
      have sum := checked.equations.1
      unfold sourceTotalBlockSubsidy at subsidy
      omega
    simp only [co,h] at additional scheduled subsidy empty ⊢
    simp [selected, opened, empty, additional, scheduled, subsidy, future_eq, payments_eq,
      source_deferred_contribution_matches, eq_comm]

theorem Schedule.unique {s p q} (a : Schedule s p) (b : Schedule s q) : p = q :=
  a.2.2.2.2.trans b.2.2.2.2.symm

theorem Schedule.subsidy {s p} (a : Schedule s p) :
    p.subsidy = sourceTotalBlockSubsidy s.profile.consensus (s.height + 1) s.reserve := by
  rw [a.2.2.2.2]; rfl

theorem Schedule.deposits_exact {s p} (a : Schedule s p) :
    p.funding.deposits = deposits
      (sourceDeferredContribution s.profile.consensus (s.height + 1) p.subsidy)
      (sourceFuture s.profile.consensus (s.height + 1) p.subsidy) ∧
    p.required = sourcePayments s.profile.consensus (s.height + 1) p.subsidy := by
  rw [a.2.2.2.2]; exact ⟨rfl,rfl⟩

theorem Schedule.no_reseed {s p} (a : Schedule s p) :
    s.reserve = s.nsmValueBalance ∧
    sourceNsmLogicalParentReserve s.profile.consensus (s.height + 1) s.reserve = s.reserve := by
  obtain ⟨b,checked⟩ := a.2.2.2.1
  refine ⟨?_,checked.no_reseed⟩
  have after := checked.1.2
  unfold Acceptance.State.reserve
  cases n : s.profile.consensus.nu7 <;> cases k : s.profile.consensus.activations.nu7 <;>
    simp [n,k] at after ⊢
  have valid := checked.1.1
  cases e : s.profile.consensus.activations.blossom <;> simp [validNu7Parameters,n,k,e] at valid
  unfold nsmLogicalReserve
  split <;> first | rfl | omega

/-- Even a different block, inventory and operational generation have no
selection power over the plan. The cut includes deployment and tip identity. -/
theorem independent {s t p q} (a : Schedule s p) (b : Schedule t q)
    (profile : s.profile = t.profile) (cut : s.cut = t.cut) (reserve : s.reserve = t.reserve) : p = q := by
  have height : s.height = t.height := congrArg Fees.Cut.parent cut
  rw [a.2.2.2.2,b.2.2.2.2,profile,cut,height,reserve]

theorem credits (d n : Int) : Fees.credit (deposits d n) 0 = d ∧ Fees.credit (deposits d n) 1 = n := by
  unfold deposits Fees.credit
  split <;> split <;> simp_all [List.lookup]

end Zcash.Experimental.NU8.Economics
