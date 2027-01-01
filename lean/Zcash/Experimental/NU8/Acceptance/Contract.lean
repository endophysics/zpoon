module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.Acceptance.Spec
public import Zcash.Experimental.NU8.ShieldedState.InventoryExec
public import Zcash.Experimental.NU8.ShieldedState.TreeExec
public import Zcash.Primitives.Groth16.Verifier.Exec
public import Zcash.Pools.Orchard.Recovery.Exec
public import Zcash.Validation.Historical.ActionAuthorizationSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Network.Historical

def State.balances (s : State) : Fees.Balances :=
  { physical := { transparent := s.transparentValueBalance, sprout := s.sprout.valueBalance,
                  sapling := s.sapling.valueBalance, orchard := s.orchard.valueBalance,
                  ironwood := s.ironwood.valueBalance }
    deferred := s.deferredValueBalance
    fdldf := s.fdldf }

/-- The logical seed exception applies only at the NU7 predecessor. -/
def State.reserve (s : State) : Int :=
  match s.profile.consensus.nu7, s.profile.consensus.activations.nu7 with
  | some params, some activation =>
    Zcash.Accounting.Historical.nsmLogicalReserve activation params.initialNsmValueBalance
      s.nsmValueBalance s.height
  | _, _ => s.nsmValueBalance

def State.cut (s : State) : Fees.Cut :=
  ⟨s.profile.profileSha256, Fees.revision, s.profile.consensus.activations.nu8,
    s.profile.consensus.subsidy.maxSubsidy, s.tip.toWireBytes, s.height, s.height + 1⟩

def State.parent (s : State) : Coins.Parent := ⟨⟨s.cut, s.balances, s.reserve⟩, s.entries⟩

def State.asState (s : State) : Zcash.Validation.Historical.State :=
  { profile := s.profile, height := s.height, tip := s.tip, chainWork := s.chainWork,
    headers := s.headers, utxos := ShieldedState.legacyUtxos s.parent, sprout := s.sprout,
    sapling := s.sapling, orchard := s.orchard, ironwood := s.ironwood, history := s.history,
    transparentValueBalance := s.transparentValueBalance, deferredValueBalance := s.deferredValueBalance,
    nsmValueBalance := s.nsmValueBalance, «prefix» := s.prefix }

def State.deployment (s : State) (stop : Option Nat) : Policy.Deployment :=
  ⟨⟨s.profile, s.height, s.tip, s.history.map (·.root)⟩, stop⟩

/-- One operational job, one backing array, one retained consensus cut. -/
structure Scope where
  before : State
  stop : Option Nat
  input : Block.Input
  receivedAt : Nat

/-- Internal projection for the scheduling owner. A caller of the acceptance
endpoint supplies neither the plan nor this record. -/
def Scope.request (q : Scope) (funding : Fees.Scope) : Policy.Request :=
  ⟨q.before.deployment q.stop, q.input, q.before.parent, funding⟩

open Zcash.Validator

abbrev ActionPool := Zcash.Validation.Historical.ActionAuthorization.Pool

inductive HeaderRule where
  | solutionLength | context (reason : Zcash.Validation.Historical.RuleError)
  | target | work | proofOfWork | equihash
  deriving DecidableEq

inductive HistoryRule where
  | commitment (cause : Block.HeaderError)
  | leaf (cause : Zcash.Encoding.Fields.DecodeError)
  deriving DecidableEq

inductive WireFailure where
  | block (cause : Block.Wire.Error)
  | v7Payload (ordinal : Nat) (cause : Zcash.Transaction.Digest.V7.SourceError)
  | resolverFrame (ordinal : Nat) (cause : Coins.FrameError)
  deriving DecidableEq

deriving instance DecidableEq for Zcash.Primitives.Groth16.CheckError

/-- An original-site rule, not a certificate that the candidate violates it.
Indices are zero-based in the original block and the named input/bundle. -/
inductive Rule where
  | policy (cause : Policy.Failure)
  | resolver (cause : Coins.ResolverRule)
  | header (cause : HeaderRule)
  | fdldfOpening | payout
  | legacyScript (ordinal input : Nat) (cause : Zcash.Pools.Transparent.Script.VM.Failure)
  | orchardRestriction (ordinal : Nat)
  | inventory (cause : ShieldedState.Inventory.Error)
  | tree (cause : ShieldedState.Trees.Error)
  | history (cause : HistoryRule)
  | recovery (action : Nat) (stage : Option Zcash.Pools.Orchard.Recovery.Error)
  | saplingSource (ordinal : Nat)
  | saplingProof (ordinal : Nat) (output : Bool) (index : Nat) (cause : Zcash.Primitives.Groth16.CheckError)
  | saplingSpend (ordinal index : Nat)
  | saplingBinding (ordinal : Nat)
  | actionSource (ordinal : Nat) (pool : ActionPool)
  | actionProof (ordinal : Nat) (pool : ActionPool)
  | actionSpend (ordinal : Nat) (pool : ActionPool) (index : Nat)
  | actionBinding (ordinal : Nat) (pool : ActionPool)
  | actionKey (ordinal : Nat) (pool : ActionPool)
  | shieldedInput
  | shieldedAuthorization (ordinal : Nat)
  | comparedSaplingProof (ordinal : Nat)
  | comparedRedJubjub (ordinal : Nat)
  | comparedActionProof (ordinal : Nat)
  | comparedRedPallas (ordinal : Nat)
  deriving DecidableEq

def Rule.code : Rule → String
  | .policy (.preflight cause) => cause.code
  | .policy (.authorization cause) => cause.code
  | .policy (.resource .sigops) => "sigops"
  | .policy (.header .merkle) => "merkle"
  | .policy (.header .commitment) => "commitment"
  | .policy (.header .branch) => "branch"
  | .policy _ => "policy"
  | .resolver cause => cause.code
  | .header .solutionLength => "equihash solution length"
  | .header (.context (.rejected _ .headerVersion)) => "header-version"
  | .header (.context (.rejected _ .headerTime)) => "header-time"
  | .header (.context (.rejected _ .difficulty)) => "difficulty"
  | .header (.context _) => "header-context"
  | .header .target => "target"
  | .header .work => "work"
  | .header .proofOfWork => "proof of work"
  | .header .equihash => "equihash"
  | .fdldfOpening => "fdldfOpening"
  | .payout => "payout"
  | .legacyScript .. => "legacy script"
  | .orchardRestriction _ => "Orchard restriction"
  | .inventory (.anchor _) => "shielded anchor"
  | .inventory (.duplicate _) => "duplicate nullifier"
  | .tree (.sapling .capacity) | .tree (.modern (.capacity _)) => "tree capacity"
  | .tree (.sapling (.commitmentEncoding ..)) | .tree (.modern (.commitmentEncoding ..)) =>
    "commitment encoding"
  | .tree _ => "tree construction"
  | .history (.commitment _) => "history header commitment"
  | .history (.leaf _) => "history leaf metadata"
  | .recovery .. => "invalid-note"
  | .saplingSource _ => "local-sapling-source"
  | .saplingProof _ false _ _ => "local-sapling-spend-proof"
  | .saplingProof _ true _ _ => "local-sapling-output-proof"
  | .saplingSpend .. => "local-sapling-spend"
  | .saplingBinding _ => "local-sapling-binding"
  | .actionSource .. => "local-action-source"
  | .actionProof .. => "local-action-proof"
  | .actionSpend .. => "local-action-spend"
  | .actionBinding .. => "local-action-binding"
  | .actionKey .. => "local-action-randomized-key"
  | .shieldedInput => "shielded input"
  | .shieldedAuthorization _ => "shielded authorization"
  | .comparedSaplingProof _ => "Sapling proof"
  | .comparedRedJubjub _ => "RedJubjub signature"
  | .comparedActionProof _ => "shielded aggregate proof"
  | .comparedRedPallas _ => "RedPallas signature"

def Rule.occurrence : Rule → Option Nat
  | .resolver cause => cause.occurrence
  | .policy (.preflight (.onTransaction tx _)) | .policy (.preflight (.oldPayload tx _))
  | .policy (.authorization (.legacyScript tx ..)) | .policy (.authorization (.pqScript tx ..))
  | .legacyScript tx .. | .orchardRestriction tx | .shieldedAuthorization tx
  | .saplingSource tx | .saplingProof tx .. | .saplingSpend tx .. | .saplingBinding tx
  | .actionSource tx _ | .actionProof tx _ | .actionSpend tx .. | .actionBinding tx _ | .actionKey tx _
  | .comparedSaplingProof tx | .comparedRedJubjub tx | .comparedActionProof tx | .comparedRedPallas tx =>
    some tx
  | .tree (.sapling (.commitmentEncoding tx _)) | .tree (.modern (.commitmentEncoding _ tx _)) =>
    some tx
  | .recovery .. => some 0
  | _ => none

def Rule.site : Rule → Option Nat
  | .resolver cause => cause.site
  | .policy (.authorization (.legacyScript _ i _)) | .policy (.authorization (.pqScript _ i _))
  | .legacyScript _ i _ | .saplingSpend _ i | .saplingProof _ _ i _
  | .actionSpend _ _ i | .recovery i _
  | .tree (.sapling (.commitmentEncoding _ i)) | .tree (.modern (.commitmentEncoding _ _ i)) => some i
  | _ => none

def Rule.actionPool : Rule → Option ActionPool
  | .actionSource _ pool | .actionProof _ pool | .actionSpend _ pool _
  | .actionBinding _ pool | .actionKey _ pool => some pool
  | _ => none

/-- Every local Action rule on the supported NU8 route uses the selected
post-NU6.3 revision, including original V5/V6 occurrences. -/
def Rule.actionRevision (r : Rule) : Option Zcash.Pools.Orchard.Historical.CircuitRevision :=
  r.actionPool.map fun _ => .postNu63

/-- Compatibility prose for the positional workers. Typed readers use `code`
and the occurrence coordinates instead. -/
def Rule.diagnostic : Rule → String
  | .header (.context _) => "header context"
  | .saplingProof .. => "local-sapling-proof"
  | .legacyScript tx i _ => s!"legacy script {tx}:{i}"
  | .resolver cause => cause.diagnostic
  | r => r.code

def quotaDiagnostic (q : Outcome.Quota) : String :=
  match q.resource with
  | .attemptBudget => "attempt budget"
  | .spendAuthLifetime => "SpendAuth batch attempt cap"
  | .spendAuthFallback => "SpendAuth batch fallback quota"
  | .spendAuthStrictAudit => "SpendAuth strict audit quota"
  | .wireCount => "countBudget"
  | .checkerBudget => "messageBudget"
  | .replacementBudget => "replacement capacity"

instance : Repr Rule where
  reprPrec r _ := repr (r.code, r.occurrence, r.site)

instance : Repr WireFailure where
  reprPrec
    | .block cause, _ => repr cause
    | .v7Payload ordinal _, _ => repr ("V7 payload", ordinal)
    | .resolverFrame ordinal cause, _ => repr ("resolver frame", ordinal, cause)

inductive DeploymentFailure where
  | unscheduled | equihashParameters | parameters | historicalWindow | height | successor
  deriving DecidableEq, Repr

def DeploymentFailure.code : DeploymentFailure → String
  | .unscheduled => "unscheduled"
  | .equihashParameters => "equihash parameters"
  | .parameters => "parameters"
  | .historicalWindow => "historical window"
  | .height => "height"
  | .successor => "successor"

inductive Failure where
  | timeDeferred
  | malformed (cause : WireFailure)
  | rejected (rule : Rule)
  | unsupported (domain : String)
  | deployment (cause : DeploymentFailure)
  | unsupportedCause (kind : Outcome.Unsupported) (diagnostic : String)
  | context (reason : Outcome.Context)
  | quota (cause : Outcome.Quota)
  | provider (observation : String)
  | operational (reason : String)
  | operation (kind : Outcome.Operational) (diagnostic : String)
  | stale (owner : String)
  deriving DecidableEq, Repr

def Failure.category : Failure → Outcome.Category
  | .timeDeferred => .deferred
  | .malformed _ => .malformed
  | .rejected _ => .rejected
  | .unsupported _ | .deployment _ | .unsupportedCause .. => .unsupported
  | .context _ => .context
  | .quota _ => .quota
  | .provider _ | .operational _ | .operation .. => .operational
  | .stale _ => .ownership

def attemptQuota (job limit : Nat) : Failure :=
  .quota {resource := .attemptBudget, requested := some 1, available := some (limit - job)}

/-- Shared post-resolution index, not a certificate. In particular these
identities alone establish neither the schedule nor recovery or authorization. -/
structure Bound (q : Scope) (funding : Fees.Scope) (p : Policy.Prepared) : Prop where
  deployment : p.flight.context.deployment = q.before.deployment q.stop
  source : p.flight.context.source = q.input.cursor
  cut : p.flight.context.block.cut = q.before.cut
  parent : p.request.parent = q.before.parent
  schedule : p.request.funding = funding
  job : p.request.parameters.job = q.input.job
  budget : p.request.parameters.budget = q.input.budget
  occurrence : ∀ (i : Nat) row, p.proposal.rows[i]? = some row →
    row.frame.request.ordinal = i ∧ ∃ wire, p.block.view.transactions[i]? = some wire ∧
      row.frame.request.source = wire.source

/-- Installed ledger interpretation, not a second mutable after-ledger. -/
def Installed (s : State) (b : Fees.Balances) (r : Int) : Prop :=
  s.balances = b ∧ s.nsmValueBalance = r

theorem State.reserve_eq (s : State) : s.reserve = s.asState.logicalNsmValueBalance := rfl

theorem Scope.request_eq (q : Scope) (funding : Fees.Scope) :
    q.request funding = .ofState q.before.asState q.stop q.input q.before.parent funding := rfl

theorem State.agreement (s : State) (c : Block.Context) (cutEq : c.cut = s.cut)
    (selected : Fees.Selected s.profile c.cut) (history : s.history.map (·.root) = some c.history)
    (sap : s.sapling.active = true) (orc : s.orchard.active = true) (iron : s.ironwood.active = true) :
    ShieldedState.ParentAgreement c s.asState s.parent := by
  refine ⟨cutEq.symm, selected, ?_, ?_, ?_, history, sap, orc, iron, rfl, rfl, rfl, rfl,
    rfl, rfl, s.reserve_eq, rfl⟩ <;> rw [cutEq] <;> rfl

end Zcash.Experimental.NU8.Acceptance
