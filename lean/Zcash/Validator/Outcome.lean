module

@[expose] public section

namespace Zcash.Validator.Outcome

/-- The boundary at which a representation failed, independent of consensus. -/
inductive Representation where
  | wire | transport | caller
  deriving Repr, DecidableEq

def Representation.code : Representation → String
  | .wire => "wire" | .transport => "transport" | .caller => "caller"

inductive Deferred where
  | time | readiness
  deriving Repr, DecidableEq

def Deferred.code : Deferred → String
  | .time => "time" | .readiness => "readiness"

inductive Unsupported where
  | era | transactionVersion | mode | deployment
  deriving Repr, DecidableEq

def Unsupported.code : Unsupported → String
  | .era => "era" | .transactionVersion => "transaction-version"
  | .mode => "mode" | .deployment => "deployment"

inductive Resource where
  | wireCount | checkerBudget | replacementBudget | attemptBudget
  | spendAuthLifetime | spendAuthFallback | spendAuthStrictAudit
  deriving Repr, DecidableEq

def Resource.code : Resource → String
  | .wireCount => "wire-count" | .checkerBudget => "checker-budget"
  | .replacementBudget => "replacement-budget" | .attemptBudget => "attempt-budget"
  | .spendAuthLifetime => "spend-auth-lifetime" | .spendAuthFallback => "spend-auth-fallback"
  | .spendAuthStrictAudit => "spend-auth-strict-audit"

/-- Counts have the units of the tagged resource. Unknown counts are absent. -/
structure Quota where
  resource : Resource
  requested : Option Nat := none
  available : Option Nat := none
  reached : Option Nat := none
  deriving Repr, DecidableEq

inductive Operational where
  | provider | io | storage | cancelled | incomplete | association | spool
  deriving Repr, DecidableEq

def Operational.code : Operational → String
  | .provider => "provider" | .io => "io" | .storage => "storage" | .cancelled => "cancelled"
  | .incomplete => "incomplete" | .association => "association" | .spool => "spool"

inductive Context where
  | unknownParent | wrongContext | pending | missingAnchor | outsideAnchor
  | pruned | horizon | noWinner | activeExcluded | duplicate | mismatch
  deriving Repr, DecidableEq

def Context.code : Context → String
  | .unknownParent => "unknown-parent" | .wrongContext => "wrong-context" | .pending => "pending"
  | .missingAnchor => "missing-anchor" | .outsideAnchor => "outside-anchor" | .pruned => "pruned"
  | .horizon => "horizon" | .noWinner => "no-winner" | .activeExcluded => "active-excluded"
  | .duplicate => "duplicate" | .mismatch => "mismatch"

inductive Ownership where
  | stale | closed
  deriving Repr, DecidableEq

def Ownership.code : Ownership → String
  | .stale => "stale" | .closed => "closed"

/-- Delivery describes only transfer to a requested sink, not installation. -/
inductive Delivery where
  | notRequested | complete | incomplete
  deriving Repr, DecidableEq

def Delivery.code : Delivery → String
  | .notRequested => "not-requested" | .complete => "complete" | .incomplete => "incomplete"

inductive Category where
  | malformed | rejected | deferred | unsupported | context | quota | operational | ownership
  deriving Repr, DecidableEq

def Category.code : Category → String
  | .malformed => "malformed" | .rejected => "rejected" | .deferred => "deferred"
  | .unsupported => "unsupported" | .context => "context" | .quota => "quota"
  | .operational => "operational" | .ownership => "ownership"

end Zcash.Validator.Outcome
