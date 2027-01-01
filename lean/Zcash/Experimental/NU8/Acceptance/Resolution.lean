module

public import Zcash.Experimental.NU8.Economics.PreparationProofs
public import Zcash.Experimental.NU8.Block.ResolverProofs
import all Zcash.Experimental.NU8.Economics.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Accounting.PoolEffects
open Zcash.Validation.Historical (sourceScheduledLockboxDisbursements)

attribute [local simp] bind pure throw Except.bind Except.pure Functor.map Except.map

/-- The economic scope is derived from the retained state, not from a proposal. -/
def resolutionSchedule (q : Scope) : Economics.Plan :=
  Economics.obligations q.before.profile.consensus q.before.cut q.before.reserve

def resolutionRequest (q : Scope) (f : Policy.Flight) (b : Block.Result) : Coins.Request :=
  ⟨q.before.parent, ⟨f.context.block.epoch, q.input.job, q.input.budget⟩,
    (resolutionSchedule q).scope, Block.Resolver.manifest b⟩

def preparedView (q : Scope) (f : Policy.Flight) (b : Block.Result)
    (checked : Block.Checked) (proposal : Coins.Proposal) : Policy.Prepared :=
  ⟨f, b, checked, resolutionRequest q f b, proposal⟩

theorem preparedView_bindings (q : Scope) (f : Policy.Flight) (b : Block.Result)
    (checked : Block.Checked) (proposal : Coins.Proposal) :
    (preparedView q f b checked proposal).request.parent = q.before.parent ∧
    (preparedView q f b checked proposal).request.funding = (resolutionSchedule q).scope ∧
    (preparedView q f b checked proposal).request.parameters.job = q.input.job ∧
    (preparedView q f b checked proposal).request.parameters.budget = q.input.budget :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Original full-frame readback and identity agreement for every ordered row. -/
inductive ResolutionRows (p : Coins.Parameters) : Nat → List Block.Row → Prop where
  | nil (i) : ResolutionRows p i []
  | cons (i r rs f) (capable : Block.Resolver.capable r = true)
      (ordinal : r.ordinal = i) (original : Coins.Original p (Block.Resolver.occurrence r) f)
      (identity : f.txid = r.txid) (roots : Block.Resolver.sameRoots r f = true)
      (tail : ResolutionRows p (i + 1) rs) : ResolutionRows p i (r :: rs)

/-- The selected funding and independently stated economics of the exact
ordered coin resolution. `read` is the relation for each original frame;
capacity can derive its byte guards without changing any economic rule. -/
def ResolutionCoins (read : Coins.Occurrence → Coins.Frame → Prop)
    (p : Zcash.Network.Historical.Profile) (q : Coins.Request) (out : Coins.Proposal) : Prop :=
  let base := q.parent.economics
  Zip219.Context p base.cut.candidate true ∧ Fees.Selected p base.cut ∧
  q.funding = .feesAndFields out.economics.funding ∧ out.economics.funding.cut = base.cut ∧
  (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) ∧
  ∃ t, Coins.Imported p.consensus base.cut q.parent.entries t ∧
    Coins.Walk p.consensus base.cut.height read (Coins.retainedIds q.parent)
      0 ∅ t q.transactions out.rows out.inventory ∧
    Coins.SignedRows q.parameters out.rows out.signatures ∧
    Coins.AssessmentSource p base out.economics.funding out.rows out.economics

theorem ResolutionCoins.assessment {read p q out} (h : ResolutionCoins read p q out) :
    Coins.AssessmentSource p q.parent.economics out.economics.funding out.rows out.economics := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := h
  exact h

theorem ResolutionCoins.component {p q out} (h : ResolutionCoins (Coins.Original q.parameters) p q out) :
    Coins.Component p q out := by
  obtain ⟨ctx,sel,funding,cut,range,t,loaded,walked,signed,money⟩ := h
  exact ⟨ctx,sel,funding,cut,range,t,loaded,walked,signed,money.assessed⟩

/-- Funding rules not already fixed by the selected context and the actual
reserve transition. The zero-credit scheduler's arithmetic is derived from
the actual assessment, not an independent condition on a second block. -/
def ResolutionFunding (s : State) : Prop :=
  Economics.Opening s ∧ sourceScheduledLockboxDisbursements s.profile.consensus (s.height + 1) = []

/-- Independent ordered resolution, including exact retained inventory, signing
and economic rows. It contains no successful parser, resolver, or preparation
execution. Header checking and primitive construction are separate layers. -/
structure Resolution (q : Scope) (flight : Policy.Flight) (b : Block.Result)
    (_checked : Block.Checked) (proposal : Coins.Proposal) : Prop where
  funding : ResolutionFunding q.before
  profile : flight.context.profile = q.before.profile
  mode : flight.context.block.mode = .historyAuthorization
  parent : q.before.parent.economics.cut = flight.context.block.cut
  headerParent : b.view.header.parentHash.toWireBytes = flight.context.block.cut.parentId
  distinct : (b.rows.map Block.Row.txid).Nodup
  rows : ResolutionRows (resolutionRequest q flight b).parameters 0 b.rows
  epoch : (resolutionRequest q flight b).parameters.epoch = Zcash.Network.NU8.branchId.toNat
  registered : Authorization.Registered
  coins : ResolutionCoins (Coins.Original (resolutionRequest q flight b).parameters) flight.context.profile
    (Authorization.normalize (resolutionRequest q flight b)) proposal

theorem Resolution.component {q f b checked proposal} (h : Resolution q f b checked proposal) :
    Coins.Component f.context.profile (Authorization.normalize (resolutionRequest q f b)) proposal :=
  h.coins.component

theorem Resolution.schedule {q f b checked proposal} (h : Resolution q f b checked proposal) :
    Economics.Schedule q.before (resolutionSchedule q) := by
  obtain ⟨ctx,_,_,_,_,_⟩ := h.coins
  obtain ⟨_,_,_,reserve,_⟩ := h.coins.assessment.settlement
  rw [h.profile] at ctx reserve
  exact ⟨ctx,h.funding.1,h.funding.2,reserve.zeroFees,rfl⟩

/-- The actual assessor accepts these exact resolved occurrences and
returns their prescribed accounting at the retained parent. -/
theorem Resolution.assessment {q f b checked proposal} (h : Resolution q f b checked proposal) :
    Coins.assess q.before.profile q.before.parent.economics proposal.economics.funding proposal.rows =
      .ok proposal.economics := by
  simpa only [Authorization.normalize, resolutionRequest, h.profile] using h.coins.assessment.complete

private theorem sproutRow {co r d flows} (h : Coins.EconomicReadback co r d flows) :
    flows.deltas.sprout = 0 := by
  cases body : r.frame.body <;> cases d <;>
    simp only [Coins.EconomicReadback, body] at h <;> try contradiction
  · obtain ⟨_,_,_,_,_,legacy,flow,_⟩ := h
    rw [flow, legacy] <;> rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,flow⟩ := h
    rw [flow] <;> rfl

private theorem sproutRows {co rs es} (h : Coins.EconomicRows co rs es) :
    (Deltas.sum (es.map fun e => e.flows.deltas)).sprout = 0 := by
  induction h with
  | nil => rfl
  | cons _ read _ ih =>
    change _ + _ = 0
    rw [sproutRow read, ih, Int.add_zero]

/-- Every resolved NU8 format leaves Sprout frozen. The worker's final
unchanged-coordinate check follows from the same ordered settlement, not
another condition on the proposed balances or on private openings. -/
theorem Resolution.unchanged {q f b checked proposal} (h : Resolution q f b checked proposal) :
    q.before.sprout.valueBalance = proposal.economics.after.physical.sprout := by
  obtain ⟨_,_,rows,_,_,_,_,_,_,_,steps,_⟩ := h.coins.assessment.assessed
  have indexed := congrArg (·.sprout) (Fees.Installed.sum steps)
  change proposal.economics.after.physical.sprout =
    q.before.sprout.valueBalance + (Deltas.sum (proposal.economics.rows.map fun e => e.flows.deltas)).sprout at indexed
  simpa only [sproutRows rows, Int.add_zero] using indexed.symm

private theorem ResolutionRows.inspect {p i rows} (h : ResolutionRows p i rows) :
    Block.Resolver.inspectRows p i rows = .ok () := by
  induction h with
  | nil => rfl
  | cons i r rs f capable ordinal original identity roots tail ih =>
    have read := (Coins.readFrame_iff ..).mpr original
    simp [Block.Resolver.inspectRows, Block.Resolver.inspect, capable, ordinal,
      read, identity, roots, Except.bind, Except.mapError, ih]

theorem Resolution.request {q f b checked proposal} (h : Resolution q f b checked proposal) :
    Block.Resolver.request b f.context.block q.before.parent (resolutionSchedule q).scope
      q.input.job q.input.budget = .ok (resolutionRequest q f b) := by
  have rows := h.rows.inspect
  change Block.Resolver.inspectRows ⟨f.context.block.epoch, q.input.job, q.input.budget⟩
    0 b.rows = .ok () at rows
  simp [Block.Resolver.request, resolutionRequest, h.mode, h.parent, h.headerParent, rows]

theorem Resolution.submit {q f b checked proposal} (h : Resolution q f b checked proposal) :
    (Authorization.submit f.context.profile (resolutionRequest q f b)).2 = .ok proposal :=
  (Authorization.submit_iff ..).mpr ⟨h.epoch, h.registered, h.component⟩

/-- The fee and reserve assessment uses the same source-derived funding as the
payout obligations, and the same ordered resolved rows. -/
theorem Resolution.settlement {q f b checked proposal} (h : Resolution q f b checked proposal)
    (paid : Economics.Payouts (resolutionSchedule q).required proposal.rows) :
    Economics.Settlement q.before.profile q.before.parent.economics (resolutionSchedule q)
      proposal.rows proposal.economics := by
  obtain ⟨_, _, funding, _, _, _, _, _, _, assessed⟩ := h.component
  change Fees.Scope.feesAndFields (resolutionSchedule q).funding =
    Fees.Scope.feesAndFields proposal.economics.funding at funding
  have same := Fees.Scope.feesAndFields.inj funding
  refine ⟨h.schedule, ?_, paid⟩
  rw [← same] at assessed
  simpa [Authorization.normalize, resolutionRequest, h.profile] using assessed

theorem Resolution.policy {q f b checked proposal build}
    (h : Resolution q f b checked proposal)
    (preflight : Policy.preflight (q.request (resolutionSchedule q).scope).deployment q.input = .ok f)
    (built : build f.plan = .ok b)
    (matched : Block.check Blake2b256.Model.hash f.context.block b = .ok checked) :
    Policy.prepare (q.request (resolutionSchedule q).scope) build =
      .ok (preparedView q f b checked proposal) := by
  change Policy.preflight (q.before.deployment q.stop) q.input = .ok f at preflight
  have unique := (Policy.checkUnique_iff b.rows ()).mpr h.distinct
  simp [Policy.prepare, Policy.resolve, preflight, built, matched, h.parent, unique,
    h.request, h.submit, Scope.request, preparedView, Except.mapError]

theorem Resolution.prepare {q f b checked proposal sha}
    (h : Resolution q f b checked proposal)
    (preflight : Policy.preflight (q.request (resolutionSchedule q).scope).deployment q.input = .ok f)
    (built : Policy.pureBuilder sha q.input f.plan = .ok b)
    (matched : Block.check Blake2b256.Model.hash f.context.block b = .ok checked) :
    ∃ c, Economics.prepare sha q = .ok c ∧ c.schedule = resolutionSchedule q ∧
      c.prepared = preparedView q f b checked proposal ∧ c.job = Economics.recoveryJob c.prepared := by
  have policy := h.policy preflight built matched
  refine ⟨⟨q, resolutionSchedule q, preparedView q f b checked proposal,
    Economics.recoveryJob (preparedView q f b checked proposal)⟩, ?_, rfl, rfl, rfl⟩
  simp [Economics.prepare, Economics.prepareWith, (Economics.plan_iff ..).mpr h.schedule,
    policy, Except.mapError]

theorem Resolution.staged {q f b checked proposal send}
    (h : Resolution q f b checked proposal)
    (preflight : Policy.preflight (q.request (resolutionSchedule q).scope).deployment q.input = .ok f)
    (built : Policy.stagedBuilder send q.input f.plan = .ok b)
    (matched : Block.check Blake2b256.Model.hash f.context.block b = .ok checked) :
    ∃ c, Economics.staged send q = .ok c ∧ c.schedule = resolutionSchedule q ∧
      c.prepared = preparedView q f b checked proposal ∧ c.job = Economics.recoveryJob c.prepared := by
  have policy := h.policy preflight built matched
  refine ⟨⟨q, resolutionSchedule q, preparedView q f b checked proposal,
    Economics.recoveryJob (preparedView q f b checked proposal)⟩, ?_, rfl, rfl, rfl⟩
  simp [Economics.staged, Economics.prepareWith, (Economics.plan_iff ..).mpr h.schedule,
    policy, Except.mapError]

end Zcash.Experimental.NU8.Acceptance
