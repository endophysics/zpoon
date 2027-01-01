-- Legacy header for the state publication consumer.
import Zcash.Runtime.Historical.StatePublication
import Zcash.Runtime.Historical.PedersenChecks
import Zcash.Runtime.Historical.RecoveryKeysProofs
import Zcash.Validation.Historical.RecoveryKeysProofs
import Zcash.Runtime.Historical.LocalStateWire
import Zcash.Chain.Historical.RecoverySelected
import Zcash.Validation.Historical.LocalStateVerdicts

namespace Zcash.Runtime.Historical.BranchProbe
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
/-- The selected decorator checks the actual inner return and cannot replace
its rows. The equality is about the pure recovery decision underlying the
runtime's recorded observations, not a premise that observations are true. -/
theorem withPedersenChecks_returned {selected profile sprout authorization base scope rows exchanges}
    (ran : Returns ((withPedersenChecks (some selected) profile sprout authorization base).authorize scope rows) exchanges) :
    ∃ checked, Returns (base.authorize scope rows) checked ∧ exchanges.receipts = checked.receipts ∧
      Zcash.Validation.Historical.RecoveryKeys.check scope checked.receipts selected.profile authorization = .ok () := by
  unfold withPedersenChecks at ran
  obtain ⟨checked, issued, ran⟩ := transport_bind ran
  dsimp only at ran
  generalize gateEq : selected.recover scope checked.receipts authorization = gate at ran
  obtain ⟨decision, pedersenRows, keyRows⟩ := gate
  obtain ⟨rounds, _, ran⟩ := transport_bind ran
  have replay : (selected.recover scope checked.receipts authorization).1 =
      Zcash.Validation.Historical.RecoveryKeys.check scope checked.receipts selected.profile authorization :=
    Zcash.Runtime.Historical.RecoveryKeys.recover_eq_check _ _ _ _
  cases decision with
  | error err =>
    obtain ⟨_, _, stopped⟩ := transport_bind ran
    obtain ⟨_,_,stopped⟩ := stopped
    cases stopped
  | ok pass =>
    cases pass
    refine ⟨checked, issued, ?_, ?_⟩
    · exact (congrArg (Exchanges.receipts (m := Transport)) (pure_returns ran)).symm
    · simpa only [gateEq] using replay.symm

/-- The state-publication proof can use this actual decorator: its successful
return still has exactly the materialized rows of the source producers. -/
theorem withPedersenChecks_state_authorizer {state authorization base selected profile sprout}
    (inner : StateAuthorizer state authorization base) :
    StateAuthorizer state authorization (withPedersenChecks (some selected) profile sprout authorization base) := by
  intro scope rows exchanges ran
  obtain ⟨calls, issued, unchanged, _⟩ := withPedersenChecks_returned ran
  obtain ⟨produced, packet, residual, made, woven, exactRows⟩ := inner scope rows calls issued
  exact ⟨produced, packet, residual, made, woven, unchanged.trans exactRows⟩

/-- Without legacy recovery the decorator can still veto later inspection,
and replaces the Sapling exchange, but it does not change authorized rows. -/
theorem withPedersenChecks_none_returned {profile sprout authorization base scope rows exchanges}
    (ran : Returns ((withPedersenChecks none profile sprout authorization base).authorize scope rows) exchanges) :
    ∃ checked, Returns (base.authorize scope rows) checked ∧ exchanges.receipts = checked.receipts := by
  unfold withPedersenChecks at ran
  obtain ⟨checked, issued, ran⟩ := transport_bind ran
  obtain ⟨_, _, ran⟩ := transport_bind ran
  exact ⟨checked, issued, (congrArg (Exchanges.receipts (m := Transport)) (pure_returns ran)).symm⟩

/-- State provenance survives the exact post-state decorator for either
recovery selection. Exchange truthfulness still belongs to the final backend. -/
theorem pedersenState_authorizer {state authorization base recovery profile sprout}
    (enabled : state.enabled = true) :
    StateAuthorizer state authorization
      (withPedersenChecks recovery profile sprout authorization (withState state authorization base)) := by
  cases recovery with
  | none =>
    intro scope rows exchanges ran
    obtain ⟨checked, issued, unchanged⟩ := withPedersenChecks_none_returned ran
    obtain ⟨produced, packet, residual, made, woven, exactRows⟩ :=
      withState_authorizer enabled scope rows checked issued
    exact ⟨produced, packet, residual, made, woven, unchanged.trans exactRows⟩
  | some _ => exact withPedersenChecks_state_authorizer (withState_authorizer enabled)

/-- Read the gate from the actual worker composition used for tree-local
validation with either old recovery selection. In particular a successful
legacy gate cannot be derived just by checking the shorter external vector. -/
theorem withPedersenChecks_materialized {state authorization base selected profile sprout scope rows exchanges}
    (enabled : state.enabled = true)
    (ran : Returns ((withPedersenChecks (some selected) profile sprout authorization
      (withState state authorization base)).authorize scope rows) exchanges) :
    ∃ (packet : LocalState.Materialized ⟨state, authorization, scope⟩),
      StateOperations.collect ⟨state, authorization, scope⟩ packet.residual = .ok packet ∧
      exchanges.receipts = packet.receipts ∧
      Zcash.Validation.Historical.RecoveryKeys.check scope packet.receipts selected.profile authorization = .ok () := by
  obtain ⟨checked, issued, unchanged, gate⟩ := withPedersenChecks_returned ran
  obtain ⟨calls, produce, packet, made, _, woven, exactRows⟩ := withState_authorize_returned enabled issued
  have residual := (LocalState.Plan.materialize_source woven).2.1
  refine ⟨packet, ?_, unchanged.trans exactRows, exactRows ▸ gate⟩
  simpa only [StateOperations.collect, made, bind, Except.bind, residual] using woven

/-- When all selected operations succeed the retained decorator establishes
both legacy recovery subchecks on the materialized schedule. -/
theorem withPedersenChecks_pools {state authorization base selected profile sprout scope rows exchanges}
    (enabled : state.enabled = true)
    (ran : Returns ((withPedersenChecks (some selected) profile sprout authorization
      (withState state authorization base)).authorize scope rows) exchanges)
    (shape : ExactNativeReceiptShapes scope.prepared (authorization.jobs scope) exchanges.receipts) :
    Zcash.Validation.Historical.RecoveryKeys.checkSaplingM Zcash.Validation.Historical.RecoveryKeys.silent
      scope exchanges.receipts selected.profile authorization = .ok () ∧
    Zcash.Validation.Historical.RecoveryKeys.checkIronwoodM Zcash.Validation.Historical.RecoveryKeys.silent
      scope exchanges.receipts selected.profile authorization = .ok () := by
  obtain ⟨packet, _, receipts, checked⟩ := withPedersenChecks_materialized enabled ran
  exact Zcash.Validation.Historical.RecoveryKeys.checkedPools shape (receipts.symm ▸ checked)

/-- The executable decision on a reached negative prefix checks the two
pools in order and then the terminal association; later jobs are not needed. -/
theorem pedersenRecovery_failedPrefix {p : LocalState.Plan} (packet : LocalState.Materialized p)
    (selected : RecoveryMode)
    (failed : exactFailedPrefix p.scope.prepared p.jobs packet.receipts = true) :
    (selected.recover p.scope packet.receipts p.authorization).1 =
      match Zcash.Validation.Historical.RecoveryKeys.checkSaplingM Zcash.Validation.Historical.RecoveryKeys.silent
          p.scope packet.receipts selected.profile p.authorization with
      | .error e => .error (.saplingRecovery e)
      | .ok () => Zcash.Validation.Historical.RecoveryKeys.checkTerminal packet.receipts
          (Zcash.Validation.Historical.RecoveryKeys.checkIronwoodM Zcash.Validation.Historical.RecoveryKeys.silent
            p.scope packet.receipts selected.profile p.authorization) := by
  change exactFailedPrefix p.scope.prepared (p.authorization.jobs p.scope) packet.receipts = true at failed
  trans Zcash.Validation.Historical.RecoveryKeys.check p.scope packet.receipts selected.profile p.authorization
  · exact Zcash.Runtime.Historical.RecoveryKeys.recover_eq_check _ _ _ _
  · simp only [Zcash.Validation.Historical.RecoveryKeys.check, Zcash.Validation.Historical.RecoveryKeys.checkM,
      failed, Bool.or_true, ite_true, bind, pure]
    rfl

end Zcash.Runtime.Historical.BranchProbe
