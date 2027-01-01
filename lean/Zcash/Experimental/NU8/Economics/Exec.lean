module

public import Zcash.Experimental.NU8.Economics.Payouts
public import Zcash.Experimental.NU8.Economics.Recovery
public import Zcash.Validator.Historical.Cause

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Primitives
open Zcash.Validator

def wireFailure (e : Block.Wire.Error) : Acceptance.Failure :=
  match e with
  | .resourceRefused | .malformed .resourceRefused
  | .transaction _ (.v7 ⟨.field .resourceRefused, _⟩) => .quota {resource := .wireCount}
  | .transaction _ (.v7 ⟨.unsupported, _⟩) => .unsupportedCause .transactionVersion "V7 envelope"
  | .transaction _ (.old cause) =>
    match Historical.transactionKind cause with
    | .resource => .quota {resource := .wireCount}
    | .unsupported => .unsupportedCause .transactionVersion "historical transaction version"
    | .malformed => .malformed (.block e)
  | _ => .malformed (.block e)

def frameFailure (tx : Nat) (cause : Coins.FrameError) : Acceptance.Failure :=
  match cause with
  | .budget | .modern (.source .budget) | .modern (.provider .budget)
  | .modern (.provider (.batch .inputLimit)) => .quota {resource := .checkerBudget}
  | .selection => .context .wrongContext
  | .branch | .modern .branch => .rejected (.resolver (.transaction tx .branch))
  | .framing | .modern (.source .envelope) | .modern (.source .payload) =>
    .malformed (.resolverFrame tx cause)
  | .modern (.source (.unsupported _)) => .unsupportedCause .mode "resolver V7 bundle"
  | .modern (.signing _) => .operation .association s!"resolver frame at transaction {tx}"
  | .modern (.provider cause) => .operation .provider s!"resolver frame at transaction {tx}: {repr cause}"

def resolverFailure : Coins.ResolverError → Acceptance.Failure
  | .rule cause => .rejected (.resolver cause)
  | .frame tx cause => frameFailure tx cause
  | .signing tx cause => .operation .association s!"resolver signing at transaction {tx}: {repr cause}"
  | .parent | .epoch | .fundingSubsidy | .funding .context | .funding .unresolvedCandidate =>
    .context .wrongContext
  | .funding cause => .unsupportedCause .deployment cause.diagnostic
  | .order expected actual => .operation .association s!"resolver occurrence {actual}, expected {expected}"

/-- Only associated checks on source data report rejection. Context and the
local ability to run a check are separate from the rule under evaluation. -/
def classify : Policy.Failure → Acceptance.Failure
  | .selection .parent | .header .parent => .context .wrongContext
  | .selection .source => .operation .association "source cursor"
  | .selection .history => .context .pending
  | .selection .overflow => .unsupportedCause .era "height"
  | .selection .before | .selection .unsupported => .unsupportedCause .era "NU8 activation interval"
  | .selection e => .unsupportedCause .deployment e.code
  | .wire e => wireFailure e
  | .v7Payload _ (.unsupported _) => .unsupportedCause .mode "V7 bundle"
  | .v7Payload i e => .malformed (.v7Payload i e)
  | .quota q => .quota q
  | .buildProvider => .provider "block construction"
  | .header .unsupportedMode => .unsupportedCause .mode "header commitment mode"
  | .resolverContext | .resolverRequest .context => .context .wrongContext
  | .resolverRequest (.frame tx cause) => frameFailure tx cause
  | .resolverRequest (.unsupported _) => .unsupportedCause .transactionVersion "resolver input"
  | .resolverRequest (.order tx) | .resolverRequest (.identity tx) =>
    .operation .association s!"resolver inventory at transaction {tx}"
  | .resolver cause => resolverFailure cause
  | .authorization .association
  | .authorization (.legacyAssociation _)
  | .authorization (.pqAssociation _) => .operation .association "transparent authorization"
  | .authorization .unsupported => .unsupportedCause .mode "transparent authorization"
  | .resource .association | .resource .interval => .operation .association "authorization charges"
  | e => .rejected (.policy e)

/-- Only the two entry points below can construct this nonpublishing object.
Neither accepts a prepared DTO, funding record, nor ledger proposal. -/
structure Candidate where private mk ::
  original : Acceptance.Scope
  schedule : Plan
  prepared : Policy.Prepared
  job : RecoveryJob

structure Checked where private mk ::
  candidate : Candidate
  replies : Replies

def Checked.balances (x : Checked) := x.candidate.prepared.proposal.economics.after
def Checked.reserve (x : Checked) := x.candidate.prepared.proposal.economics.change.child

private def prepareWith (s : Acceptance.Scope) (build : Policy.Builder) : Except Acceptance.Failure Candidate := do
  let schedule ← plan s.before
  let p ← (Policy.prepare (s.request schedule.scope) build).mapError classify
  return ⟨s,schedule,p,recoveryJob p⟩

@[no_expose] def prepare (sha : Sha256.Interpretation) (s : Acceptance.Scope) :=
  prepareWith s (Policy.pureBuilder sha s.input)

@[no_expose] def staged (send : Block.Staged.ShaExchange) (s : Acceptance.Scope) :=
  prepareWith s (Policy.stagedBuilder send s.input)

@[no_expose] def finish (c : Candidate) (r : Replies) : Except Acceptance.Failure Checked := do
  checkRecovery c.job r
  if paid c.schedule.required c.prepared.proposal.rows then return ⟨c,r⟩
  else throw (.rejected .payout)

theorem finish_iff (c r x) : finish c r = .ok x ↔
    checkRecovery c.job r = .ok () ∧ Payouts c.schedule.required c.prepared.proposal.rows ∧
    x.candidate = c ∧ x.replies = r := by
  cases x
  cases e : checkRecovery c.job r with
  | error => simp [finish,e,bind,Except.bind]
  | ok u =>
    cases u
    cases paidEq : paid c.schedule.required c.prepared.proposal.rows <;>
      simp [finish,e,bind,Except.bind,paidEq,← paid_iff,pure,Except.pure,throw,eq_comm]

theorem finish_complete {c r} (recovered : checkRecovery c.job r = .ok ())
    (paidOut : Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ x, finish c r = .ok x :=
  ⟨⟨c,r⟩,(finish_iff ..).mpr ⟨recovered,paidOut,rfl,rfl⟩⟩

/-- Neither success nor failure installs state. In particular a late provider
contradiction discards the whole tentative result. -/
def submit (sha : Sha256.Interpretation) (s : Acceptance.Scope) (r : Replies) :=
  (s.before, prepare sha s >>= fun c => finish c r)

theorem retained (sha s r) : (submit sha s r).1 = s.before := rfl

theorem failed {sha s r e} (failure : (submit sha s r).2 = .error e) :
    submit sha s r = (s.before,.error e) ∧ ¬ ∃ x, (submit sha s r).2 = .ok x := by
  exact ⟨Prod.ext rfl failure,by simp [failure]⟩

end Zcash.Experimental.NU8.Economics
