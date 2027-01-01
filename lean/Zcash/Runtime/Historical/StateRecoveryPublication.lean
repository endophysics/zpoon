-- Legacy header for the state publication consumer.
import Zcash.Runtime.Historical.StatePublication
import Zcash.Runtime.Historical.PedersenChecks
import Zcash.Runtime.Historical.RecoveryKeysProofs
import Zcash.Validation.Historical.RecoveryKeysProofs
import Zcash.Validation.Historical.LocalStateVerdicts
import Zcash.Runtime.Historical.LocalStateWire
import Zcash.Runtime.Historical.WorkerPublicationProofs
import Zcash.Chain.Historical.RecoverySelected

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
  obtain ⟨calls, produce, packet, made, _, woven, exactRows, _⟩ := withState_authorize_returned enabled issued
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

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPublication

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives.Historical

/-- Orchard proofs on the private replay belong to the same fresh suffix
that the selected publisher returns, not to the contender's earlier checks. -/
structure OrchardReplay (p : Interpreters) (providers : Providers) (book : Book) (key : Ticket)
    (result : Result) : Prop where
  fresh : ∃ tip common edges, key = ticket book tip ∧
    rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
    Suffix common edges result.book.current.active ∧
    edges.map Edge.source = (replacement book tip).map Candidate.source ∧
    ∀ edge ∈ edges, LocalStateObserved p providers.state providers.receiptMode edge

theorem OrchardReplay.atJob {p providers book key result}
    (proof : OrchardReplay p providers book key result) :
    ∃ tip common edges, key = ticket book tip ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok common ∧
      Suffix common edges result.book.current.active ∧
      edges.map Edge.source = (replacement book tip).map Candidate.source ∧
      ∀ edge ∈ edges, ∀ {i : Nat} {job : Job},
        (providers.receiptMode.jobs edge.result.checked.scope)[i]? = some job →
        providers.state.owner job.kind = .orchardRecovery →
        edge ∈ result.book.current.active.records ∧
          ∃ w, OrchardInstallation edge.result i job w ∧
            MixedBlockValidation.PreparedSource p.sha p.blake edge.before
              ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope := by
  obtain ⟨tip, common, edges, ticketEq, cut, suffix, sources, observed⟩ := proof.fresh
  exact ⟨tip, common, edges, ticketEq, cut, suffix, sources,
    fun _ member {_ _} scheduled selected => suffix.localOrchard observed member scheduled selected⟩

/-- Project the actual checks from the mandatory attempt spool, preserving
the checked return, replay-derived parent, and installed state. -/
theorem chooseRetained_orchard {p root providers realize mode context spool failed limit book key result}
    (registry : Registry p root book)
    (ownsState : ∀ b, StateAuthorizer providers.state providers.receiptMode (realize b))
    (sprout : providers.state.trees = true → providers.localSprout = true)
    (laws : LocalIOExchanges p providers (replayBackend providers realize) mode)
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool failed) limit book key) result)
    (published : result.status = .published) :
    OrchardReplay p providers book key result := by
  obtain ⟨tip, common, edges, ticketEq, _, _, cut, suffix, sources, _, observed⟩ :=
    streamed_state_local registry laws ownsState sprout ran published
  exact ⟨tip, common, edges, ticketEq, cut, suffix, sources, fun e mem => (observed e mem).2⟩

/-- This is the same spool-wrapped route used by `chooseRetained_orchard`.
A rejected recovery attempt in a private suffix cannot publish its prefix. -/
theorem chooseRetained_refused_keeps {providers realize context spool failed limit book key result}
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool failed) limit book key) result)
    (refused : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips :=
  publishM_refused ran refused

/-- On the streamed publish command, an acknowledged decision gives Orchard
evidence for the very transition the actor may install. Report delivery
comes after installation and neither changes nor generates this evidence. -/
theorem sealed_orchard {p root providers realize mode context spool failed run frame key budget decode evidence step row}
    (registry : Registry p root run.book)
    (ownsState : ∀ b, StateAuthorizer providers.state providers.receiptMode (realize b))
    (sprout : providers.state.trees = true → providers.localSprout = true)
    (laws : LocalIOExchanges p providers (replayBackend providers realize) mode)
    (command : PublishCommand run frame key budget)
    (sealed : Returned (sealSelected spool failed
      (SelectionProbe.operate decode
        (fun n => persistAttempt context spool failed (attemptWith providers n realize))
        (chooseRetained providers realize (persistAttempt context spool failed))
        run.book.current (some run) frame) evidence) (step, true))
    (published : step.status = .published) (decision : evidence step = some row) :
    ∃ result, step = publishTransition key result ∧ OrchardReplay p providers run.book key result ∧
      Returned (persistPublication spool failed row) true := by
  obtain ⟨result, actual, same, publishedResult⟩ := sealed_publish_readback command sealed published
  have wrote := (sealSelected_readback sealed).2
  rw [decision] at wrote
  exact ⟨result, same, chooseRetained_orchard registry ownsState sprout laws actual publishedResult, wrote⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerPublication
