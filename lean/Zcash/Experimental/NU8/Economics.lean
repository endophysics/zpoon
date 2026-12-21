module

public import Zcash.Experimental.NU8.Economics.History

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Primitives Zcash.Pools.Orchard

/-- Independent monetary meaning at the ordered resolution boundary. Neither
the authenticated ancestry of this cut nor the signing operations are monetary
premises. No policy, prepare, replay or finish verdict occurs here. -/
structure Transition (sha : Sha256.Interpretation) (prim : Recovery.Primitives)
    (s : Acceptance.Scope) (c : Candidate) (r : Replies) (x : Checked) : Prop where
  schedule : Schedule s.before c.schedule
  original : Block.Source sha Blake2b256.Model.hash s.input c.prepared.block
  parent : c.prepared.request.parent = s.before.parent
  manifest : (Authorization.normalize c.prepared.request).transactions = Block.Resolver.manifest c.prepared.block
  resolution : Coins.Component s.before.profile (Authorization.normalize c.prepared.request) c.prepared.proposal
  amounts : Coins.Assessed s.before.profile s.before.parent.economics c.schedule.funding
    c.prepared.proposal.rows c.prepared.proposal.economics
  outputs : Payouts c.schedule.required c.prepared.proposal.rows
  recovery : RecoverySource prim (recoveryJob c.prepared) r
  balances : x.balances = c.prepared.proposal.economics.after
  reserve : x.reserve = c.prepared.proposal.economics.change.child

theorem Source.transition {sha prim s c r x} (ok : Source sha prim s c r x) :
    Transition sha prim s c r x := by
  obtain ⟨original,_,_,parent,_,_,_,manifest,_⟩ := ok.ready.policy.bindings
  exact ⟨ok.ready.schedule,original,parent,manifest,ok.ready.component.1,ok.ready.assessed,
    ok.payouts,ok.recovery,ok.balances,ok.reserve⟩

theorem checked {sha prim s c r x} (prepared : prepare sha s = .ok c) (truth : truthful prim r)
    (ok : finish c r = .ok x) : Transition sha prim s c r x :=
  (finish_sound (prepare_sound prepared) truth ok).transition

theorem checked_staged {sha prim s c r x send}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel s.input.job send))
    (prepared : staged send s = .ok c) (truth : truthful prim r)
    (ok : finish c r = .ok x) : Transition sha prim s c r x :=
  (finish_sound (staged_sound hashes prepared) truth ok).transition

/-- Supported converse for every monetary check on an ordered resolution.
The assessment is the one run by `Coins.analyze`; unlike a constructor taking
`Prepared`, this theorem also covers the settlement and entitlement stages. -/
theorem assessment_iff (s : Acceptance.State) (plan' : Plan) (rows : List Coins.Resolved)
    (out : Coins.EconomicProposal) :
    (plan s = .ok plan' ∧ Coins.assess s.profile s.parent.economics plan'.funding rows = .ok out ∧
      paid plan'.required rows = true) ↔
    Schedule s plan' ∧ Coins.Assessed s.profile s.parent.economics plan'.funding rows out ∧
      Payouts plan'.required rows := by
  rw [plan_iff,Coins.assess_iff,paid_iff]

theorem settlement_iff (s : Acceptance.State) (p : Plan) (rows : List Coins.Resolved)
    (out : Coins.EconomicProposal) :
    (plan s = .ok p ∧ Coins.assess s.profile s.parent.economics p.funding rows = .ok out ∧
      paid p.required rows = true) ↔ Settlement s.profile s.parent.economics p rows out :=
  assessment_iff s p rows out

end Zcash.Experimental.NU8.Economics
