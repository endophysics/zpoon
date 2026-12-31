module

public import Zcash.Experimental.NU8.Monetary.Cut
public import Zcash.Experimental.NU8.Monetary.Economics
public import Zcash.Experimental.NU8.Monetary.Shielded

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain.Historical.Monetary (Inventory Batch)
open Zcash.Validation.Historical (sourceBlockSubsidy sourceScheduledLockboxDisbursements sourceDeferredContribution)
open Zcash.Network.Historical

/-- This conclusion names the same resolved rows, installed child and reserve
that passed the worker. Shielded agreement only needs the selected inventory
update and ordered value readback; it does not ask for independent signatures
in addition to whichever authority established the source transition. -/
theorem transition_agreement {m q s build c w r a trees mmr before batch}
    (t : Acceptance.Transition m q s build c w r a trees mmr)
    (shielded : ShieldedStep q s before batch) (valid : before.Valid) :
    Agreement q.before before s (before.advance batch) (skippedOutputValue c.prepared.proposal.rows) :=
  ⟨(transition_transparent t).1,shielded.agreement valid .sapling,shielded.agreement valid .orchard,
    shielded.agreement valid .ironwood,congrArg (·.valueBalance) t.writes.sprout⟩

/-- Exact source settlement on actual assets. The two lockbox transfers and
reserve reissuance cancel only in the total; each remains independently
readable in the installed coordinates. -/
theorem transition_conservation {m q s build c w r a trees mmr before batch}
    (t : Acceptance.Transition m q s build c w r a trees mmr)
    (shielded : ShieldedStep q s before batch) (valid : before.Valid) :
    assetValue s (before.advance batch) + skippedOutputValue c.prepared.proposal.rows +
      claimLoss c.prepared.proposal.economics =
      assetValue q.before before + sourceBlockSubsidy q.before.profile.consensus (q.before.height + 1) := by
  have discrepancy := (transition_agreement t shielded valid).deficit
  have publicStep := t.economic.combined t.writes.ledger
  rw [transition_exact_claim t, Int.add_zero]
  unfold ledgerDeficit ledgerValue at discrepancy
  omega

/-- Installed lockbox terms and the source restriction excluding historical
lockbox disbursements. NSM uses its distinct reserve transition. -/
theorem transition_lockboxes {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) :
    sourceScheduledLockboxDisbursements q.before.profile.consensus (q.before.height + 1) = [] ∧
    s.deferredValueBalance = q.before.deferredValueBalance +
      sourceDeferredContribution q.before.profile.consensus (q.before.height + 1) c.schedule.subsidy ∧
    s.fdldf = q.before.fdldf + Economics.sourceFuture q.before.profile.consensus (q.before.height + 1) c.schedule.subsidy ∧
    q.before.deferredValueBalance ≤ s.deferredValueBalance ∧ q.before.fdldf ≤ s.fdldf := by
  obtain ⟨d,f⟩ := source_installed_lockboxes t.economic t.writes.ledger
  exact ⟨t.economic.ready.schedule.2.2.1,d,f,source_no_withdrawal t.economic t.writes.ledger⟩

end Zcash.Experimental.NU8.Monetary
