module

public import Zcash.Experimental.NU8.Economics.Proofs
public import Zcash.Chain.Historical.SeedProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Network.Historical
open Zcash.Primitives Zcash.Pools.Orchard

/-- The embedding has no argument for a second lockbox or a replacement
reserve. Spendability is intentionally not used to compute issuance. -/
def historical (old : State) : Fees.Balances :=
  ⟨⟨old.transparentValueBalance,old.sprout.valueBalance,old.sapling.valueBalance,
    old.orchard.valueBalance,old.ironwood.valueBalance⟩,old.deferredValueBalance,0⟩

def Activation (old : State) (before : Acceptance.State) : Prop :=
  before.asState = old ∧ old.profile.consensus.activations.nu8 = some (old.height + 1) ∧
  before.balances = historical old ∧ before.reserve = old.logicalNsmValueBalance

/-- An economic interpretation of a supplied snapshot gives no ancestry or
seed-backing evidence. Its two stored lockbox balances remain independent. -/
def Imported (s : Acceptance.State) : Prop :=
  Opening s ∧ Fees.IssuedRange s.profile.consensus s.balances ∧
    Zcash.Accounting.Historical.NsmMoneyRange s.profile.consensus.subsidy.maxMoney s.reserve

theorem Schedule.activation {old before p} (a : Schedule before p) (projection : before.asState = old)
    (cut : old.profile.consensus.activations.nu8 = some (old.height + 1)) :
    Activation old before ∧ before.fdldf = 0 ∧ before.nsmValueBalance = old.logicalNsmValueBalance ∧
    before.balances.issued = trackedLedgerValue old := by
  subst old
  have zero : before.fdldf = 0 := a.2.1 cut
  have same : before.balances = historical before.asState := by
    simp [Acceptance.State.balances,historical,Acceptance.State.asState,zero]
  refine ⟨⟨rfl,cut,same,before.reserve_eq⟩,zero,a.no_reseed.1.symm.trans before.reserve_eq,?_⟩
  rw [same]
  exact Int.add_zero (trackedLedgerValue before.asState)

/-- The exact signed difference is preserved even when the imported prefix
has no seed audit. `scheduledTotal` counts non-genesis heights exactly once. -/
def gap (s : Acceptance.State) : Int :=
  s.balances.issued + s.nsmValueBalance - scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height

theorem Source.gap_eq {sha prim s c r x child} (a : Source sha prim s c r x)
    (install : Acceptance.Installed child x.balances x.reserve)
    (profile : child.profile = s.before.profile) (height : child.height = s.before.height + 1) :
    gap child = gap s.before := by
  have step := a.combined install
  simp only [gap,profile,height,scheduledTotal,List.range_succ,List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton]
  omega

/-- A fold over *actual* final certificates and installations, not over a
list of amounts supplied independently of the resolved block occurrences. -/
inductive History (sha : Sha256.Interpretation) (prim : Recovery.Primitives) (start : Acceptance.State) :
    List Acceptance.Scope → Acceptance.State → Prop where
  | nil : History sha prim start [] start
  | step {xs s c r x child} : History sha prim start xs s.before → Source sha prim s c r x →
      Acceptance.Installed child x.balances x.reserve → child.profile = s.before.profile →
      child.height = s.before.height + 1 → History sha prim start (s :: xs) child

theorem History.conservation {sha prim start xs last} (steps : History sha prim start xs last) :
    gap last = gap start ∧ start.fdldf ≤ last.fdldf := by
  induction steps with
  | nil => exact ⟨rfl,Int.le_refl _⟩
  | step _ a install profile height ih =>
    have bound := a.no_withdrawal
    rw [← install.1] at bound
    exact ⟨(a.gap_eq install profile height).trans ih.1,Int.le_trans ih.2 bound⟩

theorem History.supply {sha prim start xs last old p g prefixEntries k}
    (steps : History sha prim start xs last) (scheduled : Schedule start p)
    (projection : start.asState = old) (cut : old.profile.consensus.activations.nu8 = some (old.height + 1))
    (audit : Seed.Certificate g prefixEntries old k) :
    last.balances.issued + last.nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy last.profile.consensus) last.height := by
  obtain ⟨_,_,reserve,issued⟩ := scheduled.activation projection cut
  have eq := steps.conservation.1
  have bound := audit.logical_supply
  subst old
  unfold gap at eq
  rw [issued,reserve] at eq
  change trackedLedgerValue start.asState + start.asState.logicalNsmValueBalance ≤
    scheduledTotal (sourceBlockSubsidy start.profile.consensus) start.height at bound
  omega

/-- The selected explicit NU7 schedule supplies all the hypotheses for the
independent first-halving/address-period semantics inherited from ZIP 207. -/
theorem Schedule.coherent {s p} (a : Schedule s p) : FundingScheduleCoherent s.profile.consensus := by
  have valid := a.1.1.1
  simp only [validDeployment,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨b,checked⟩ := a.2.2.2.1
  have rules := checked.1
  cases n : s.profile.consensus.nu7 <;> cases k : s.profile.consensus.activations.nu7 <;>
    cases e : s.profile.consensus.activations.blossom <;>
      simp only [Fees.ReserveDeployment,validNu7Parameters,n,k,e,Bool.and_eq_true] at rules <;>
      try simp at rules
  constructor
  · omega
  · omega
  · omega
  · omega
  · intro j eq; rw [e] at eq; cases eq; omega
  · intro _ _; exact ⟨_,_,e,k,by omega⟩

theorem Schedule.period {s p} (a : Schedule s p) (stream : FundingStream) :
    SourceFundingPeriodIndex s.profile.consensus stream (s.height + 1)
      (sourceFundingPeriodIndex s.profile.consensus stream (s.height + 1)) :=
  (sourceFundingPeriodIndex_iff _ a.coherent ..).mpr rfl

end Zcash.Experimental.NU8.Economics
