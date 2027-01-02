module

public import Zcash.Runtime.Historical.LocalLateDispatch
public import Zcash.Runtime.Historical.LocalOriginalRowsSchedule
public import Zcash.Runtime.Historical.LocalDeliveryTurns
public import Zcash.Runtime.Historical.LocalRefusalDispatch
public import Zcash.Runtime.Historical.BranchStateIO
import all Zcash.Runtime.Historical.WorkerConcreteCompletion
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.BranchState
import all Zcash.Runtime.Historical.LocalCompletionAligned
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt WorkerCompletion

private abbrev Concrete : Interpreters :=
  ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩

/-- The selected row vector is reconstructed at the authorizer boundary,
without assuming a valid Script, Sapling authorization, or completed state.
The two initial normalizers and the local state weave use the same scope. -/
structure OriginalDecisionRows (p : Providers) (scope : MixedBlockValidation.Prepared)
    (calls : Exchanges Transport) : Prop where
  normalized : ∃ proof signed residual mode,
    p.proofRoute.normalize scope (JoinSplitSignatures.wireJobs p.joinSplitSignatures
      (externalJobs p.state (p.receiptMode.jobs scope))) [] = .ok proof ∧
    p.joinSplitSignatures = some mode ∧
    MixedBlockValidation.localSignatureReceipts mode scope proof
      (externalJobs p.state (p.receiptMode.jobs scope)) = .ok signed ∧
    ScriptTrace.ReceiptOrigins signed residual ∧ StateRows p scope residual calls.receipts
  primitives : LocalDelivery.InProcess ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩ calls
  script : ∀ job (s : WorkerReplay.World),
    (ScriptExecution.checkM calls.blake job scope.commitments.projection scope.prepared calls.receipts).run s =
      .ok (.ok (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Blake2b256.hash) job
        scope.commitments.projection scope.prepared calls.receipts)) s

set_option maxHeartbeats 1500000 in
/-- Read the local state, proof, and signature row vectors out of the
actual configured authorizer. In-process exchanges compute on those rows,
including when the pure Script check returns an error. -/
theorem originalDecisionRows_of_authorize {check sdk p b scope calls}
    (selected : LocalSelection check (.local sdk) p) (issued : Returned (backend p) b)
    (ran : Returns ((configured p false false b).authorize scope []) calls) :
    OriginalDecisionRows p scope calls := by
  have trees : p.state.trees = true := by rw [selected.state]; rfl
  have verdicts : p.state.verdicts = true := by rw [selected.state]; rfl
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, trees]
  have owner : p.proofRoute.enabled = true := p.proofRoute.enabled_of_phgr (by
    rw [selected.phgr]
    exact fun h => JoinSplitPlan.Groth16Mode.noConfusion h)
  have digests := issuedLocalDigests (p := Concrete) selected.localHash rfl rfl issued
  rw [configuredCall] at ran
  have ran := selectedState_returned ran
  change Returns ((withState p.state p.receiptMode b).authorize scope []) calls at ran
  obtain ⟨baseCalls, produced, packet, producedAt, baseAt, packetAt, receipts, _⟩ :=
    withState_authorize_returned enabled ran
  obtain ⟨otherCalls, internal, otherAt, equation⟩ := WorkerPreparation.woven_returned enabled ran
  have stateAt : StateRows p scope baseCalls.receipts calls.receipts :=
    receipts.symm ▸ .assembled enabled producedAt packetAt
  obtain ⟨base, route, core⟩ := WorkerAuthorization.backend_core issued
  rw [route] at baseAt
  obtain ⟨proof, rawCalls, proofAt, rawAt, sealed⟩ := withSproutGroth16_returned owner baseAt
  rw [core] at rawAt
  obtain ⟨original, origin, exactCalls⟩ := transport_bind rawAt
  cases pure_returns exactCalls
  obtain ⟨signed, signedAt, signedRows⟩ := original.property _ selected.signatures
  have sameResidual : baseCalls.receipts = original.val.receipts := by
    rw [sealed]
    unfold sealSproutProofSchedule
    split <;> rfl
  refine ⟨⟨proof,signed,baseCalls.receipts,_,proofAt,selected.signatures,signedAt,
    sameResidual.symm ▸ signedRows,stateAt⟩,?_,?_⟩
  · subst calls
    simp only [stateExchanges, trees, verdicts, ↓reduceIte]
    refine ⟨?_,?_,?_,?_⟩
    · intro req s
      change ((if 4 ≤ (req.head?.bind (·.signingRequest)).getD 0 then
        pure (ConcreteBlake.exchange req) else otherCalls.blake req : Transport _)).run s = _
      split
      · rfl
      · rename_i high
        rw [WorkerPreparation.issued_lowBlake issued otherAt req (Nat.lt_of_not_ge high)]
        exact digests.blake req s
    · intro call req s
      rfl
    · intro req s
      change EST.Out.ok (Except.ok (ConcreteSinsemilla.exchange req)) s =
        .ok (.ok (NoteTreeStaged.idealExchange Sinsemilla.tree req)) s
      rw [ConcreteSinsemilla.exchange_eq]
      rfl
    · intro req s
      change EST.Out.ok (Except.ok (ConcretePedersen.exchange req)) s =
        .ok (.ok (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree req)) s
      rw [ConcretePedersen.exchange_eq]
  · subst calls
    simp only [stateExchanges, trees, verdicts, ↓reduceIte]
    intro job s
    exact WorkerScriptReplay.localReplay ConcreteBlake.hash_model otherCalls.blake job
      scope.commitments.projection scope.prepared internal s

private theorem OriginalDecisionRows.boundAligned {p scope calls}
    (rows : OriginalDecisionRows p scope calls)
    (mode : p.receiptMode = .actionFull true)
    (job : Nat) (sprout : Option (MixedBlockValidation.SproutReady scope))
    (live : WorkerReplay.World → Prop) :
    Aligned live (MixedBlockValidation.finishBoundM p.receiptMode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts sprout)
      (boundModel Concrete p.receiptMode job calls.noteJob scope calls.receipts sprout) := by
  have script : Aligned live (ScriptExecution.checkM calls.blake job scope.commitments.projection
      scope.prepared calls.receipts) (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Concrete.blake) job
        scope.commitments.projection scope.prepared calls.receipts) :=
    fun s hs => ⟨s, rows.script job s, hs⟩
  have turns := (rows.primitives.primitiveTurns live live job scope).toTurns script.positive
  rw [← mode] at turns
  cases checked : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Concrete.blake) job
      scope.commitments.projection scope.prepared calls.receipts with
  | ok r => cases r; exact turns.finishBoundAligned checked sprout
  | error reason =>
    unfold boundModel MixedBlockValidation.finishBoundM MixedBlockValidation.withHistoryPlanM
    apply WorkerCompletion.alignedExcept turns.header
    intro header hHeader
    apply WorkerCompletion.alignedExcept (turns.sapling.map (·.mapError MixedBlockValidation.Error.saplingTreeTransport))
    intro tree hTree
    apply WorkerCompletion.alignedValue
    intro computed hComputed
    apply WorkerCompletion.alignedValue
    intro notes hNotes
    apply WorkerCompletion.alignedExcept (turns.modern.map (·.mapError MixedBlockValidation.Error.saplingInputs))
    intro modern hModern
    apply WorkerCompletion.alignedExcept (script.map (·.mapError MixedBlockValidation.Error.scriptExecution))
    intro _ passed
    rw [checked] at passed
    cases passed

/-- The selected preauthorized completion model executes the same Sapling,
Script, tree, history and installer checks with pure local exchanges. -/
def originalDecisionFinish (p : Providers) (scope : MixedBlockValidation.Prepared)
    (token : Ironwood.Preauthorized p.checkAction p.actionMode scope)
    (calls : Exchanges Transport) (job : Nat) (sprout : MixedBlockValidation.SproutReady scope) :
    Except Ironwood.FinishError (Ironwood.Finished p.checkAction) :=
  Ironwood.finishPreauthorizedM (m := Id) p.checkAction p.actionMode p.localSapling
    (Blake2b256.Batch.ideal Blake2b256.hash) (BranchStagedIO.historyExchange Blake2b256.hash)
    (NoteTreeStaged.idealExchange Sinsemilla.tree) (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree)
    job calls.noteJob scope token calls.receipts (some sprout)

set_option maxHeartbeats 1300000 in
/-- Invert or run the actual finisher, including all its failure
alternatives, on reconstructed rows. Inspection of the result is a
separate service and does not change this pure decision. -/
theorem OriginalDecisionRows.finish {p scope calls}
    (rows : OriginalDecisionRows p scope calls)
    (localMode : p.receiptMode = .actionFull true)
    (token : Ironwood.Preauthorized p.checkAction p.actionMode scope)
    (job : Nat) (sprout : MixedBlockValidation.SproutReady scope) (s : WorkerReplay.World) :
    (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling calls.blake calls.history
      calls.note calls.sapling job calls.noteJob scope token calls.receipts (some sprout)).run s =
      .ok (.ok (originalDecisionFinish p scope token calls job sprout)) s := by
  unfold originalDecisionFinish Ironwood.finishPreauthorizedM Ironwood.finishWithActionM
  cases hSapling : Ironwood.checkSapling p.localSapling scope with
  | error reason => rfl
  | ok sapling =>
    cases hAction : token.action with
    | error reason => rfl
    | ok action =>
      cases hSprout : Ironwood.sproutGuard p.receiptMode scope calls.receipts (some sprout) with
      | error reason =>
        change Ironwood.sproutGuard (p.actionMode.receiptMode p.localSapling.isSome) _ _ _ = _ at hSprout
        simp only [hSprout]
        rfl
      | ok accepted =>
        cases accepted
        change Ironwood.sproutGuard (p.actionMode.receiptMode p.localSapling.isSome) _ _ _ = _ at hSprout
        simp only [hSprout]
        let live := fun t : WorkerReplay.World => t = s
        obtain ⟨t, ran, same⟩ := ((rows.boundAligned localMode job (some sprout) live).map
          (Ironwood.complete p.actionMode sapling action)) s rfl
        cases same
        exact ran

/-- Staged validation following local Sapling authorization. Each result
still uses the exact selected schedule, including its resource guards. -/
def originalDecisionBound (p : Providers) (scope : MixedBlockValidation.Prepared)
    (calls : Exchanges Transport) (job : Nat) (ready : MixedBlockValidation.SproutReady scope) :
    Except MixedBlockValidation.Error { result : MixedBlockValidation.Accepted // result.checked.scope = scope } :=
  boundModel ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩
    p.receiptMode job calls.noteJob scope calls.receipts (some ready)

/-- The selected late phase discovers its first fault. Downstream
predicates are not required to hold when a prior fault stops execution. -/
inductive OriginalFinisherDecision (p : Providers) (scope : MixedBlockValidation.Prepared)
    (calls : Exchanges Transport) (job : Nat) (ready : MixedBlockValidation.SproutReady scope)
    (keys : SaplingGroth16.Keys) :
    Except Ironwood.FinishError (Ironwood.Finished p.checkAction) → Prop where
  | sapling {error} : SaplingGroth16.checkLocal keys scope = .error error →
      OriginalFinisherDecision p scope calls job ready keys (.error (.sapling error))
  | sproutGuard {inventory error} : SaplingGroth16.checkLocal keys scope = .ok inventory →
      MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts = .error error →
      OriginalFinisherDecision p scope calls job ready keys (.error (.validation error))
  | stagedStop {inventory error} : SaplingGroth16.checkLocal keys scope = .ok inventory →
      MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts = .ok () →
      originalDecisionBound p scope calls job ready = .error error →
      OriginalFinisherDecision p scope calls job ready keys (.error (.validation error))
  | completed {inventory bound out} : SaplingGroth16.checkLocal keys scope = .ok inventory →
      MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts = .ok () →
      originalDecisionBound p scope calls job ready = .ok bound →
      out.result = bound.val →
      OriginalFinisherDecision p scope calls job ready keys (.ok out)

/-- A bad Sapling authorization wins even if a later Script or final rule
also fails. The later stages are not premises of this calculation. -/
theorem originalDecisionFinish_sapling {p scope calls job ready token keys error}
    (selected : p.localSapling = some keys)
    (bad : SaplingGroth16.checkLocal keys scope = .error error) :
    originalDecisionFinish p scope token calls job ready = .error (.sapling error) := by
  simp [originalDecisionFinish, Ironwood.finishPreauthorizedM, Ironwood.finishWithActionM, Ironwood.checkSapling,
    selected, bad, Except.mapError, Except.map, pure, Pure.pure]

set_option maxHeartbeats 1300000 in
/-- A passed preauthorization token selects the full-local inventory.
The remaining decisions are evaluated in selected order on the very
same woven rows; in particular a later installer refusal does not require
the failure of any authorization equation. -/
theorem originalDecisionFinish_cases {p : Providers} {scope calls job ready keys}
    (token : Ironwood.Preauthorized p.checkAction p.actionMode scope)
    (full : p.actionMode = .fullLocal) (selected : p.localSapling = some keys) :
    OriginalFinisherDecision p scope calls job ready keys (originalDecisionFinish p scope token calls job ready) := by
  have authorized {mode} (tk : Ironwood.Preauthorized p.checkAction mode scope)
      (isFull : mode = .fullLocal) : ∃ action, tk.action = .ok (some action) := by
    subst mode
    cases tk with
    | full inventory _ => exact ⟨inventory,rfl⟩
    | deferred notFull => exact (notFull rfl).elim
  obtain ⟨action,authorized⟩ := authorized token full
  cases checked : SaplingGroth16.checkLocal keys scope with
  | error error =>
    rw [originalDecisionFinish_sapling selected checked]
    exact .sapling checked
  | ok inventory =>
    have sapling : Ironwood.checkSapling p.localSapling scope = .ok (some ⟨keys,inventory⟩) := by
      simp [Ironwood.checkSapling, selected, checked, Except.mapError, Except.map]
    unfold originalDecisionFinish Ironwood.finishPreauthorizedM Ironwood.finishWithActionM
    rw [sapling, authorized]
    have guard : Ironwood.sproutGuard p.receiptMode scope calls.receipts (some ready) =
        (MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts).mapError .validation := rfl
    change Ironwood.sproutGuard (p.actionMode.receiptMode p.localSapling.isSome) _ _ _ = _ at guard
    cases sprout : MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts with
    | error error =>
      simp only [guard,sprout]
      exact .sproutGuard checked sprout
    | ok accepted =>
      cases accepted
      have matchBound : MixedBlockValidation.finishBoundM (m := Id)
          (p.actionMode.receiptMode p.localSapling.isSome)
          (Blake2b256.Batch.ideal Blake2b256.hash) (BranchStagedIO.historyExchange Blake2b256.hash)
          (NoteTreeStaged.idealExchange Sinsemilla.tree) (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree)
          job calls.noteJob scope calls.receipts (some ready) = originalDecisionBound p scope calls job ready := rfl
      simp only [guard,sprout,Except.mapError,matchBound,functor_norm]
      cases staged : originalDecisionBound p scope calls job ready with
      | error error =>
        change OriginalFinisherDecision p scope calls job ready keys
          (Ironwood.complete p.actionMode (some ⟨keys, inventory⟩) (some action) (.error error))
        exact .stagedStop checked sprout staged
      | ok bound =>
        simp only [full]
        exact .completed checked sprout staged rfl

theorem OriginalFinisherDecision.completed_scope {p scope calls job ready keys out}
    (decision : OriginalFinisherDecision p scope calls job ready keys (.ok out)) :
    out.result.checked.scope = scope := by
  cases decision with
  | @completed inventory bound _ _ _ _ same =>
    rw [same]
    exact bound.property

/-- Additional readback of a prepared stop. A pure refusal is separate
from the typed postflight result and from a caught IO exception. -/
inductive OriginalPreparedStop (p : Providers) (scope : MixedBlockValidation.Prepared) : Failure → Prop where
  | sprout {error} : MixedBlockValidation.prepareSprout scope = .error error →
      OriginalPreparedStop p scope (.finish error)
  | action {error} : Ironwood.preauthorize p.checkAction p.actionMode scope = .error error →
      OriginalPreparedStop p scope (.localAction error)
  | authorize {phase f} : AuthorizerStop p scope [] phase f → OriginalPreparedStop p scope f
  | script {calls} : OriginalDecisionRows p scope calls → p.script.check calls.receipts = false →
      OriginalPreparedStop p scope (.finish (.scriptExecution .association))
  | finish {calls ready job token stop f} :
      MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token →
      OriginalDecisionRows p scope calls →
      FinishStop p calls stop (.ok (originalDecisionFinish p scope token calls job ready)) f →
      OriginalPreparedStop p scope f
  | io : OriginalPreparedStop p scope .provider

set_option maxHeartbeats 1300000 in
/-- The selected stage, exact woven rows when reached, and pure completion
alternative are consequences of the dispatched result. -/
theorem PreparedDispatchFailure.originalStop {check sdk p c x scope s f}
    (selected : LocalSelection check (.local sdk) p)
    (supported : sdk.supports scope.prepared.era = true) (raw : x.receipts = [])
    (reached : PreparedDispatchFailure p (configured p false false) c x scope s f) :
    OriginalPreparedStop p scope f := by
  cases reached with
  | fault => exact .io
  | @gate b t u stage _ issued _ gate =>
    have opened : Returned (backend p) b := ⟨s,t,issued⟩
    cases gate with
    | sprout bad => exact .sprout bad
    | action _ bad => exact .action bad
    | authorize _ _ bad =>
      have enabled : p.state.enabled = true := by rw [selected.state]; rfl
      have config : p.config.isNone = false := by simp [selected.selected]
      have owner : p.proofRoute.enabled = true := p.proofRoute.enabled_of_phgr (by
        rw [selected.phgr]; exact fun h => JoinSplitPlan.Groth16Mode.noConfusion h)
      have eligible := LocalOriginalRows.checkEra selected supported
      rw [raw] at bad
      obtain ⟨phase, stopped⟩ := authorizerStop_of_return opened enabled config owner eligible
        selected.signatures bad
      exact .authorize stopped
    | script _ _ auth stopped =>
      rw [raw] at auth
      exact .script (originalDecisionRows_of_authorize selected opened ⟨_,_,auth⟩) stopped
    | @finish ready token calls begin endWorld result _ sprouted authorized auth _ checked stopped =>
      rw [raw] at auth
      have rows := originalDecisionRows_of_authorize selected opened ⟨_,_,auth⟩
      have ran := rows.finish selected.receiptMode token (configured p false false b).job ready begin
      have equal := (EST.Out.ok.inj (checked.symm.trans ran)).1
      exact .finish sprouted authorized rows (equal ▸ stopped)

/-- The issued check completed on the exact locally woven rows, and its
postflight did not supersede that result. -/
def OriginalDecisionCompleted (p : Providers) (accepted : MixedBlockValidation.Accepted) : Prop :=
  ∃ (scope : MixedBlockValidation.Prepared) (calls : Exchanges Transport)
      (ready : MixedBlockValidation.SproutReady scope)
      (token : Ironwood.Preauthorized p.checkAction p.actionMode scope)
      (job : Nat) (out : Ironwood.Finished p.checkAction),
    MixedBlockValidation.prepareSprout scope = .ok ready ∧
    Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token ∧
    OriginalDecisionRows p scope calls ∧ p.script.check calls.receipts = true ∧
    originalDecisionFinish p scope token calls job ready = .ok out ∧
    Returns (calls.inspect (.ok out.result)) () ∧ out.result = accepted ∧ accepted.checked.scope = scope

/-- Derive the completed alternative from the original selected attempt,
not from an admitted source successor or a successful finisher hypothesis. -/
theorem originalDecisionCompleted_of_attempt {check sdk p limit c x}
    {ok : Checked c x} (selected : LocalSelection check (.local sdk) p) (raw : x.receipts = [])
    (ran : Returned (attemptWith p limit (configured p false false) c x) (.ok ok)) :
    OriginalDecisionCompleted p ok.result := by
  obtain ⟨b,opened,ran⟩ := attemptWith_local_returned (by
    rw [selected.action]; exact fun h => Ironwood.ProofMode.noConfusion h) ran
  obtain ⟨scope,calls,sprout,token,out,_,sprouted,authorized,supplied,script,finished,inspected,same,_,_⟩ :=
    validateLocalProofsM_returned ran
  simp only [selected.sprout, ↓reduceIte] at sprouted
  cases prepared : MixedBlockValidation.prepareSprout scope with
  | error bad =>
    simp [prepared, Functor.map, Except.map] at sprouted
  | ok ready =>
    simp [prepared, Functor.map, Except.map] at sprouted
    subst sprout
    rw [raw] at supplied
    have rows := originalDecisionRows_of_authorize selected opened supplied
    obtain ⟨s,t,finished⟩ := finished
    have model := rows.finish selected.receiptMode token (configured p false false b).job ready s
    rw [Ironwood.finishPreauthorizedM_eq token] at model
    have equation := Except.ok.inj (EST.Out.ok.inj (model.symm.trans finished)).1
    have sapling : ∃ keys, p.localSapling = some keys := by
      cases h : p.localSapling with
      | some keys => exact ⟨keys,rfl⟩
      | none =>
        have mode := selected.receiptMode
        rw [Providers.receiptMode, selected.action, h] at mode
        cases mode
    obtain ⟨keys,selectedKey⟩ := sapling
    have decision := originalDecisionFinish_cases token selected.action selectedKey
      (calls := calls) (job := (configured p false false b).job) (ready := ready)
    rw [equation] at decision
    exact ⟨scope,calls,ready,token,_,out,prepared,authorized,rows,script,equation,inspected,same,
      same ▸ decision.completed_scope⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
