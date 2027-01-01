import Zcash.Validator.NU8.Refused
import Zcash.Runtime.NU8AcceptanceSessionOriginal
import Zcash.Runtime.NU8SelectionSessionConcrete
import Zcash.Runtime.NU8SessionMoneyAcceptanceOwner
import Zcash.Runtime.NU8SessionMoneySelected
import Zcash.Runtime.NU8SessionMoneySelectedOwner
import Zcash.Runtime.NU8LateCharges
import Zcash.Runtime.NU8LateActionWindow
import Zcash.Runtime.NU8LateConditional
import Zcash.Experimental.NU8.Acceptance.LateInventorySites
import Zcash.Experimental.NU8.Acceptance.LateActionFormal
import Zcash.Validation.Historical.ExperimentalReservation

namespace Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8AttemptCapacity
open Zcash.Runtime.NU8SourceSupply Zcash.Runtime.NU8SourceOperating
open Zcash.Validation.Historical.Ironwood

/-- The selected executable, not an arbitrary predicate on authorization jobs. -/
abbrev Selected (p : NU8Acceptance.Providers) := LocalProfile p LocalDecision.check

abbrev Valid {p} (profile : Selected p) (residual : Meaning) :=
  ConcreteCandidate (concreteMeaning profile.keys residual) profile

/-- The realization and the occurrence schedule are outputs. Neither an
accepted worker nor a supplied positive-response trace is an input. -/
theorem realize {p residual parent generation raw i} {profile : Selected p}
    (source : Valid profile residual parent generation raw i) (session : Nat) :
    let m := concreteMeaning profile.keys residual
    ∃ trees mmr plan original r,
      SourceHistory.Canonical m parent generation raw i trees mmr ∧
      NU8SelectedEvidence.Realization m p.localSapling (some LocalDecision.check) plan ∧
      NU8SelectedEvidence.Selected m p.localSapling (some LocalDecision.check) session
        (scope parent generation raw) (i.fill trees mmr) plan p.scripts.pq.identity original r :=
  SourceCandidate.selected source session

/-- The exact observed one-edge call, including the mandatory accounting
append. `deterministic` imposes individual or strict-audit operation. The
batch direction consumes the owner but never assumes bad-event exclusion. -/
theorem edge_complete {p residual parent generation raw i session live s deterministic provisioned}
    {profile : Selected p} (source : Valid profile residual parent generation raw i)
    (effects : Effects p live)
    (work : NU8AcceptanceSession.WorkHost (concreteMeaning profile.keys residual) p
      LocalDecision.check deterministic provisioned effects.refs parent generation raw i session s)
    (attempts : Report.Attempts) (execution : Option Historical.ExecutionConfig)
    (spool : ∀ row t, ObservedAt p (some LocalDecision.check) session (scope parent generation raw) s row t execution →
      live t → At (attempts.record row) t (fun accepted u => accepted = true ∧ live u))
    (initial : live s) :
    let m := concreteMeaning profile.keys residual
    ∃ trees mmr, SourceHistory.Canonical m parent generation raw i trees mmr ∧
      At (observedWorker p (some LocalDecision.check) session attempts execution (scope parent generation raw)) s
        (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after parent ∧
          Source m (scope parent generation raw) out.after ∧
          (deterministic → out.assurance.entries = []) ∧ OwnerUse p out) :=
  observed_complete profile source effects
    ⟨work.observed profile (concreteMeaning.operations _ _),spool⟩ initial

export NU8SourceSupply.ConcreteCandidate (ofSourceRows)
export NU8AcceptanceSession (runWorker_original_complete late_refuses_recorded
  saplingGateRefuses actionGateRefuses recoveryGateRefuses ordinaryBundlesRefuse
  batchPayoutInputs batchCollectorOfLocalVisit owner_quota_worker)
export Zcash.Runtime.NU8Capacity.Selection (selector_worker_original_source_session
  selector_worker_original_recorded_source_session selector_worker_concrete_source_session
  selector_worker_concrete_recorded_source_session)
export NU8AcceptanceSession.RecordedSession (settledMoney)
export Zcash.Runtime.NU8Capacity.Selection.SelectorSessionRun (individualMoney settlementFromCut)
export Zcash.Validator.NU8Worker (validate_return install_return install_delivered deliver_return)
export Zcash.Validator.NU8.Opening (openGenesis_complete receive_complete)
export NU8BatchOwner.LocalOperations (fallback_then_stale)
export NU8BatchPublication.Closed (checked_wire_debits)
export NU8BatchPublication.Reached (audit_keeps_publication_entries)
export Zcash.Runtime.NU8Capacity.Selection (deterministicModern_inherits)

end Zcash.Validator.NU8.Proofs
