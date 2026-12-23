module

public import Zcash.Experimental.NU8.Economics.PreparationProofs
public import Zcash.Experimental.NU8.Economics.RecoveryProofs
public import Zcash.Experimental.NU8.Coins.AccountingProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Primitives Zcash.Pools.Orchard Zcash.Accounting.PoolEffects Zcash.Validation.Historical

/-- The economic certificate is indexed by the same scope, prepared resolution
and primitive transcript as the other acceptance consumers. -/
structure Source (sha : Sha256.Interpretation) (prim : Recovery.Primitives) (s : Acceptance.Scope)
    (c : Candidate) (r : Replies) (x : Checked) : Prop where
  ready : PreparedFrom sha s c
  recovery : RecoverySource prim (recoveryJob c.prepared) r
  payouts : Payouts c.schedule.required c.prepared.proposal.rows
  candidate : x.candidate = c
  replies : x.replies = r
  balances : x.balances = c.prepared.proposal.economics.after
  reserve : x.reserve = c.prepared.proposal.economics.change.child

theorem finish_sound {sha prim s c r x} (ready : PreparedFrom sha s c) (truth : truthful prim r)
    (ok : finish c r = .ok x) : Source sha prim s c r x := by
  obtain ⟨received,paidOut,bound,replies⟩ := (finish_iff ..).mp ok
  rw [ready.job] at received
  exact ⟨ready,checkRecovery_sound truth received,paidOut,bound,replies,
    by rw [Checked.balances,bound],by rw [Checked.reserve,bound]⟩

/-- Completeness asks for the underlying operation conversations, not for a
successful replay verdict. Source readiness follows from policy preparation. -/
theorem complete {sha prim s c r} (ready : PreparedFrom sha s c) (same : r.job = c.job)
    (rows : CompleteRows prim c.job.source.bytes c.job.rawSha256 c.job.branchId 0 c.job.actions
      r.ironwoodRecovery r.recoveredOutputs)
    (paidOut : Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ x, finish c r = .ok x := by
  have found : c.job.ready = true := ready.job ▸ recoveryJob_prepared_ready ready.policy
  exact finish_complete (checkRecovery_complete same found rows) paidOut

variable {sha : Sha256.Interpretation} {prim : Recovery.Primitives} {s : Acceptance.Scope}
  {c : Candidate} {r : Replies} {x : Checked}

theorem PreparedFrom.component (a : PreparedFrom sha s c) :
    Coins.Component s.before.profile (Authorization.normalize c.prepared.request) c.prepared.proposal ∧
    c.prepared.request.parent = s.before.parent ∧
    c.prepared.request.funding = c.schedule.scope := by
  obtain ⟨_,_,_,parent,_,funding,_,_,done,_⟩ := a.policy.bindings
  have profile : c.prepared.flight.context.profile = s.before.profile :=
    (Policy.selected_bindings a.policy.flight.policy.selected).2.2.2.2.1
  rw [profile] at done
  exact ⟨done,parent,funding⟩

theorem PreparedFrom.assessed (a : PreparedFrom sha s c) :
    Coins.Assessed s.before.profile s.before.parent.economics c.schedule.funding
      c.prepared.proposal.rows c.prepared.proposal.economics := by
  obtain ⟨⟨_,_,funding,_,_,_,_,_,_,done⟩,parent,scope⟩ := a.component
  change c.prepared.request.funding = _ at funding
  rw [scope] at funding
  have eq := Fees.Scope.feesAndFields.inj funding
  rw [eq,← parent]
  exact done

theorem Source.settlement (a : Source sha prim s c r x) :
    Settlement s.before.profile s.before.parent.economics c.schedule
      c.prepared.proposal.rows c.prepared.proposal.economics :=
  ⟨a.ready.schedule, a.ready.assessed, a.payouts⟩

/-- The actual successful economic consumer establishes both original-action
recovery and funding settlement under the residual non-hash meanings only. -/
theorem finish_recovery_settlement (ready : PreparedFrom sha s c) (truth : truthful prim r)
    (ok : finish c r = .ok x) :
    RecoverySource prim (recoveryJob c.prepared) r ∧
      Settlement s.before.profile s.before.parent.economics c.schedule
        c.prepared.proposal.rows c.prepared.proposal.economics := by
  have source := finish_sound ready truth ok
  exact ⟨source.recovery, source.settlement⟩

/-- No dropped/repeated/reordered economic occurrences, even with repeated
transaction payloads. The transparent gross flow is the actual resolver flow. -/
theorem Source.ordered (a : Source sha prim s c r x) :
    c.prepared.proposal.economics.rows.map Coins.EconomicRow.resolved = c.prepared.proposal.rows ∧
    c.prepared.proposal.economics.rows.length = c.prepared.block.view.transactions.length := by
  have rows := a.ready.assessed.2.2.1
  have projected : ∀ {rs es}, Coins.EconomicRows s.before.profile.consensus rs es →
      es.map Coins.EconomicRow.resolved = rs := by
    intro rs es h
    induction h with
    | nil => rfl
    | cons same _ _ _ _ ih => simp [same,ih]
  have exactRows := projected rows
  refine ⟨exactRows,?_⟩
  have counts := congrArg List.length exactRows
  rw [List.length_map] at counts
  rw [counts,a.ready.policy.bindings.2.2.2.2.2.2.2.2.2,a.ready.policy.view]
  exact a.ready.policy.flight.policy.lengths

theorem Source.original (a : Source sha prim s c r x) {i : Nat} {raw}
    (hit : c.prepared.block.view.transactions[i]? = some raw) :
    ∃ e, c.prepared.proposal.economics.rows[i]? = some e ∧
      c.prepared.proposal.rows[i]? = some e.resolved ∧
      e.resolved.frame.request = ⟨i,raw.source,.all⟩ ∧
      Coins.Original c.prepared.request.parameters e.resolved.frame.request e.resolved.frame ∧
      Coins.Aligned e.resolved.frame.inputs e.resolved.spent ∧
      Coins.EconomicReadback s.before.profile.consensus e.resolved e.detail e.flows ∧
      e.flows.transparent = e.resolved.flow := by
  obtain ⟨_,_,_,row,_,_,_,_,_,found,_,_,req,_,original,_,matched⟩ := a.ready.policy.original hit
  obtain ⟨e,atE,same,read⟩ := a.ready.assessed.2.2.1.index found
  refine ⟨e,atE,?_⟩
  rw [same]
  exact ⟨found,req,by rw [original.request]; exact original,matched,read,read.transparent⟩

/-- The same first occurrence pays the direct obligations, supplies recovery
and claims the aggregate of the suffix. Voluntary removals include the head. -/
theorem Source.coinbase (a : Source sha prim s c r x) :
    let q := c.prepared.proposal.economics
    ∃ cb tail, q.rows = cb :: tail ∧ q.fees = (tail.map Coins.EconomicRow.paid).sum ∧
      q.removals = cb.voluntary + (tail.map Coins.EconomicRow.voluntary).sum ∧
      Fees.Entitled s.before.profile.consensus (s.before.height + 1) c.schedule.funding
        q.fees q.change cb.detail ∧
      c.prepared.proposal.rows.head? = some cb.resolved ∧
      r.job.source = cb.resolved.frame.request.source ∧
      SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch
        (eligible cb.resolved) c.schedule.required [] := by
  obtain ⟨_,_,_,cb,tail,eq,_,_,claim,_⟩ := a.ready.assessed
  have same := a.ordered.1
  rw [eq,List.map_cons] at same
  obtain ⟨first,rest,rows,payout⟩ := a.payouts
  rw [← same] at rows
  have firstEq := (List.cons.inj rows).1
  have fees : c.prepared.proposal.economics.fees = (tail.map Coins.EconomicRow.paid).sum := by
    rw [Coins.EconomicProposal.fees,eq]; rfl
  refine ⟨cb,tail,eq,fees,by simp [Coins.EconomicProposal.removals,eq],?_,?_,?_,?_⟩
  · rw [fees]; exact claim
  · rw [← same]; rfl
  · rw [a.recovery.association]; simp [recoveryJob,← same]
  · rw [firstEq]; exact payout

theorem Source.coordinates (a : Source sha prim s c r x) :
    let q := c.prepared.proposal.economics
    let b := s.before.balances
    let co := s.before.profile.consensus
    q.funding = c.schedule.funding ∧
    Fees.IssuedRange co b ∧ Coins.EconomicPoolSteps co b.physical q.rows x.balances.physical ∧
    x.balances.physical = b.physical.add (Deltas.sum (q.rows.map fun e => e.flows.deltas)) ∧
    x.balances.deferred = b.deferred + sourceDeferredContribution co (s.before.height + 1) c.schedule.subsidy ∧
    x.balances.fdldf = b.fdldf + sourceFuture co (s.before.height + 1) c.schedule.subsidy ∧
    Fees.IssuedRange co x.balances := by
  obtain ⟨_,funding,_,_,_,_,_,_,_,before,steps,d,n,_,ranges⟩ := a.ready.assessed
  dsimp only
  rw [a.balances]
  rw [a.ready.schedule.deposits_exact.1,(credits ..).1] at d
  rw [a.ready.schedule.deposits_exact.1,(credits ..).2] at n
  exact ⟨funding,before,steps,steps.sum,d,n,ranges⟩

theorem Source.accounting (a : Source sha prim s c r x) :
    let q := c.prepared.proposal.economics
    let co := s.before.profile.consensus
    let h := s.before.height + 1
    let b := s.before.balances
    let R := s.before.nsmValueBalance
    let S := sourceBlockSubsidy co h
    let E := sourceAdditionalBlockSubsidy co h R
    Fees.ReserveSource co h R q.fees q.removals q.change ∧
    q.change.scheduled = S ∧ q.change.base.additionalSubsidy = E ∧
    x.balances.issued - b.issued = S + E - q.change.base.feeContribution - q.removals ∧
    x.reserve - R = q.change.base.feeContribution + q.removals - E ∧
    x.balances.issued + x.reserve - (b.issued + R) = S := by
  obtain ⟨component,parent,_⟩ := a.ready.component
  have facts := Coins.public_accounting ((Coins.submit_iff ..).mpr component)
  simp only [Authorization.normalize,parent,Acceptance.State.parent,Acceptance.State.cut,
    a.ready.schedule.no_reseed.1] at facts
  obtain ⟨steps,_,issued,reserve,total⟩ := facts
  have scheduled := steps.2.2.1
  have amount := steps.subsidy_agreement
  have split := steps.equations.1
  unfold sourceTotalBlockSubsidy at amount
  dsimp only
  rw [a.balances,a.reserve]
  exact ⟨steps,scheduled,by omega,by omega,by omega,by omega⟩

theorem Source.aggregate (a : Source sha prim s c r x) :
    let q := c.prepared.proposal.economics
    q.change.base.feeContribution = (6 * q.fees) / 10 ∧
    q.change.child = q.change.base.childReserve + q.removals := by
  have check := a.accounting.1
  refine ⟨?_,check.2.2.2.2.2.2.2.1⟩
  rw [check.2.1.2]
  rfl

theorem Source.no_withdrawal (a : Source sha prim s c r x) :
    s.before.fdldf ≤ x.balances.fdldf := by
  have total := a.accounting.1.2.2.2.2.2.1.1
  have same := a.accounting.1.subsidy_agreement
  rw [← a.ready.schedule.no_reseed.1, ← a.ready.schedule.subsidy] at same
  rw [same] at total
  have nonneg : 0 ≤ sourceFuture s.before.profile.consensus (s.before.height + 1) c.schedule.subsidy := by
    unfold sourceFuture
    generalize s.before.profile.consensus.subsidy.fundingStreams.toList = xs
    induction xs with
    | nil => simp
    | cons stream xs ih =>
      by_cases active : Redirect s.before.profile.consensus (s.before.height + 1) stream
      · simp only [List.filter_cons,decide_eq_true active,ite_true,List.map_cons,List.sum_cons]
        apply Int.add_nonneg _ ih
        rw [sourceFundingShare,active.2.2.1,active.2.2.2.1]
        omega
      · simpa [active] using ih
  have exactCredit : x.balances.fdldf = s.before.fdldf +
      sourceFuture s.before.profile.consensus (s.before.height + 1) c.schedule.subsidy :=
    a.coordinates.2.2.2.2.2.1
  omega

theorem Source.combined (a : Source sha prim s c r x) {child : Acceptance.State}
    (installed : Acceptance.Installed child x.balances x.reserve) :
    child.balances.issued + child.nsmValueBalance -
      (s.before.balances.issued + s.before.nsmValueBalance) =
      sourceBlockSubsidy s.before.profile.consensus (s.before.height + 1) := by
  rw [installed.1,installed.2]
  exact a.accounting.2.2.2.2.2

theorem Source.fdldf (a : Source sha prim s c r x) {child : Acceptance.State}
    (installed : Acceptance.Installed child x.balances x.reserve) :
    child.fdldf = s.before.fdldf + sourceFuture s.before.profile.consensus (s.before.height + 1)
      (sourceTotalBlockSubsidy s.before.profile.consensus (s.before.height + 1) s.before.reserve) := by
  change child.balances.fdldf = _
  rw [installed.1,← a.ready.schedule.subsidy]
  exact a.coordinates.2.2.2.2.2.1

end Zcash.Experimental.NU8.Economics
