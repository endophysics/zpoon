module

public import Zcash.Experimental.NU8.Monetary.Transparent

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary
open Zcash.Accounting.Historical Zcash.Accounting.PoolEffects Zcash.Validation.Historical

/-- The measured loss compares the already selected entitlement against the
physical coinbase effects, both lockbox deposits, and value sent voluntarily
into the reserve. It is not inferred from the final installed supply. -/
def claimLoss (p : Coins.EconomicProposal) : Int :=
  p.change.subsidy + p.change.base.minerFees - p.funding.total -
    p.rows.head?.elim 0 (fun cb => cb.flows.deltas.total + cb.voluntary)

private theorem entitledClaim {co p x r d flows h f fees reserve parent voluntary}
    (src : Coins.Original p x r.frame) (read : Coins.EconomicReadback co r d flows)
    (claim : Fees.Entitled co h f fees reserve d)
    (reward : Fees.ReserveSource co h parent fees voluntary reserve) :
    flows.deltas.total + d.voluntary = reserve.subsidy + reserve.base.minerFees - f.total := by
  cases d with
  | old l =>
    cases body : r.frame.body <;> simp only [Coins.EconomicReadback,body] at read
    case old =>
      obtain ⟨_,_,_,_,_,_,flow,_⟩ := read
      have eq := Fees.LegacyTerms.claim claim
      rw [flow]; simp only [Fees.Detail.voluntary]; omega
  | modern v proj cb =>
    cases body : r.frame.body with
    | old => simp [Coins.EconomicReadback,body] at read
    | modern =>
      have sum := Coins.modern_balance src body read
      cases cb with
      | none => exact False.elim claim
      | some b =>
        obtain ⟨_,_,_,collected,subsidy,_⟩ := claim
        have splitFees := reward.equations.2.1
        simp only [Fees.Detail.voluntary]; omega

private theorem headClaim {co p h parent t xs rs u cb tail f fees reserve balance voluntary}
    (walked : Coins.Walk co h (Coins.Original p) parent 0 ∅ t xs rs u)
    (rows : Coins.EconomicRows co rs (cb :: tail))
    (claim : Fees.Entitled co h f fees reserve cb.detail)
    (reward : Fees.ReserveSource co h balance fees voluntary reserve) :
    cb.flows.deltas.total + cb.voluntary = reserve.subsidy + reserve.base.minerFees - f.total := by
  cases rows with
  | cons _ read _ _ _ =>
    cases walked with
    | cons _ src _ _ _ _ _ _ _ _ _ => exact entitledClaim src read claim reward

theorem source_exact_claim {sha prim q c r x} (a : Economics.Source sha prim q c r x) :
    claimLoss c.prepared.proposal.economics = 0 := by
  obtain ⟨cb,tail,eq,_,_,claim,_,_,_⟩ := a.coinbase
  obtain ⟨⟨_,_,_,_,_,_,_,walked,_,_⟩,parent,_⟩ := a.ready.component
  simp only [Authorization.normalize, parent, Acceptance.State.parent, Acceptance.State.cut] at walked
  have rows := a.ready.assessed.2.2.1
  rw [eq] at rows
  have exactClaim := headClaim walked rows claim a.accounting.1
  rw [← a.coordinates.1] at exactClaim
  unfold claimLoss
  rw [eq]
  change _ - (cb.flows.deltas.total + cb.voluntary) = 0
  omega

theorem transition_exact_claim {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) :
    claimLoss c.prepared.proposal.economics = 0 := source_exact_claim t.economic

/-- Signed resolved flows and installed lockbox and reserve changes give
exactly the scheduled issuance, with no second fee or seed credit. -/
theorem source_settlement_equation {sha prim q c r x after} (a : Economics.Source sha prim q c r x)
    (installed : Acceptance.Installed after x.balances x.reserve) :
    (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas.total).sum +
      (after.deferredValueBalance - q.before.deferredValueBalance) +
      (after.fdldf - q.before.fdldf) + (after.nsmValueBalance - q.before.nsmValueBalance) =
      sourceBlockSubsidy q.before.profile.consensus (q.before.height + 1) := by
  have total := Coins.poolSteps_total a.coordinates.2.2.1
  rw [← installed.1] at total
  have combined := a.combined installed
  change after.balances.physical.total + after.deferredValueBalance + after.fdldf + after.nsmValueBalance -
    (q.before.balances.physical.total + q.before.deferredValueBalance + q.before.fdldf + q.before.nsmValueBalance) = _
    at combined
  omega

theorem source_installed_lockboxes {sha prim q c r x after} (a : Economics.Source sha prim q c r x)
    (installed : Acceptance.Installed after x.balances x.reserve) :
    after.deferredValueBalance = q.before.deferredValueBalance +
      sourceDeferredContribution q.before.profile.consensus (q.before.height + 1) c.schedule.subsidy ∧
    after.fdldf = q.before.fdldf +
      Economics.sourceFuture q.before.profile.consensus (q.before.height + 1) c.schedule.subsidy := by
  obtain ⟨_,_,_,_,deferred,fdldf,_⟩ := a.coordinates
  rw [← installed.1] at deferred fdldf
  exact ⟨deferred,fdldf⟩

private theorem deferredContribution_nonneg {co h subsidy} (nonneg : 0 ≤ subsidy) :
    0 ≤ sourceDeferredContribution co h subsidy := by
  have amount (xs : List Zcash.Network.Historical.FundingStream) (obligations : List FundingObligation)
      (valid : ∀ o ∈ obligations, 0 ≤ o.value) :
      ∀ o ∈ xs.foldl (fun acc stream => match sourceFundingObligation co h subsidy stream with
        | none => acc
        | some obligation => obligation :: acc) obligations, 0 ≤ o.value := by
    induction xs generalizing obligations with
    | nil => exact valid
    | cons stream xs ih =>
      simp only [List.foldl_cons]
      split
      · exact ih _ valid
      · rename_i obligation found
        apply ih
        intro o hit
        rcases List.mem_cons.mp hit with rfl | earlier
        · unfold sourceFundingObligation at found
          split at found
          · contradiction
          · cases recipient : sourceFundingRecipientAt co stream h <;> simp [recipient] at found
            subst o
            exact fundingShare_nonnegative subsidy stream nonneg
        · exact valid _ earlier
  have addDeferred (xs : List FundingObligation) (valid : ∀ o ∈ xs, 0 ≤ o.value)
      (init : Int) (initNonneg : 0 ≤ init) :
      0 ≤ xs.foldl (fun total o => match o.recipient with
        | .direct _ => total
        | .deferred => total + o.value) init := by
    induction xs generalizing init with
    | nil => exact initNonneg
    | cons obligation xs ih =>
      simp only [List.foldl_cons]
      apply ih (fun o hit => valid o (List.mem_cons_of_mem _ hit))
      split
      · exact initNonneg
      · exact Int.add_nonneg initNonneg (valid _ (List.mem_cons_self ..))
  unfold sourceDeferredContribution
  split
  · decide
  · exact addDeferred _ (amount _ [] (by simp)) 0 (by decide)

/-- Neither lockbox has a withdrawal on this admitted suffix. -/
theorem source_no_withdrawal {sha prim q c r x after} (a : Economics.Source sha prim q c r x)
    (installed : Acceptance.Installed after x.balances x.reserve) :
    q.before.deferredValueBalance ≤ after.deferredValueBalance ∧ q.before.fdldf ≤ after.fdldf := by
  have same : c.prepared.proposal.economics.change.subsidy = c.schedule.subsidy := by
    rw [a.ready.schedule.subsidy, a.ready.schedule.no_reseed.1]
    exact a.accounting.1.subsidy_agreement
  have nonneg := a.accounting.1.2.2.2.2.2.1.1
  rw [same] at nonneg
  have positive := deferredContribution_nonneg (co := q.before.profile.consensus)
    (h := q.before.height + 1) nonneg
  have deferred := (source_installed_lockboxes a installed).1
  have fdldf := a.no_withdrawal
  rw [← installed.1] at fdldf
  exact ⟨by omega, fdldf⟩

/-- Keep each public pool and both lockboxes in the inherited monetary range;
the independently checked reserve range does not rely on any openings. -/
theorem source_ranges {sha prim q c r x after} (a : Economics.Source sha prim q c r x)
    (installed : Acceptance.Installed after x.balances x.reserve) :
    Fees.IssuedRange q.before.profile.consensus after.balances ∧
    NsmMoneyRange q.before.profile.consensus.subsidy.maxMoney after.nsmValueBalance := by
  rw [installed.1, installed.2, a.reserve]
  exact ⟨a.coordinates.2.2.2.2.2.2, a.accounting.1.2.2.2.2.2.2.2.2.2⟩

theorem transition_ranges {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) :
    Fees.IssuedRange q.before.profile.consensus s.balances ∧
    NsmMoneyRange q.before.profile.consensus.subsidy.maxMoney s.nsmValueBalance :=
  source_ranges t.economic t.writes.ledger

end Zcash.Experimental.NU8.Monetary
