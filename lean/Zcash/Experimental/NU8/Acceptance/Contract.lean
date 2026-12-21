module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.ShieldedState.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord SproutState NotePoolState PrefixEntry)

/-- The extension replaces the old table; it is not a second store beside it.
`entries` is the canonical ordered enumeration at a block boundary. Candidate
creator indices are local to the resolver and never cross that boundary. -/
structure State where
  profile : Profile
  height : Nat
  tip : Hash32
  chainWork : Nat
  headers : Array HeaderRecord
  entries : List (OutPoint × Coins.Coin)
  sprout : SproutState
  sapling : NotePoolState
  orchard : NotePoolState
  ironwood : NotePoolState
  history : Option Zcash.Commitments.Historical.History
  transparentValueBalance : Int
  deferredValueBalance : Int
  fdldf : Int
  nsmValueBalance : Int
  «prefix» : Std.TreeMap Nat PrefixEntry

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

inductive Failure where
  | rejected (rule : String)
  | unsupported (domain : String)
  | provider (observation : String)
  | operational (reason : String)
  | stale (owner : String)
  deriving DecidableEq, Repr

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
