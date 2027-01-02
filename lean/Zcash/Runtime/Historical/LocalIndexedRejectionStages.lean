module

public import Zcash.Runtime.Historical.LocalOriginalDecision
public import Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.LocalStateExec
import all Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.ScriptExecutionProofs
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Validation.Historical.HistoryExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open WorkerAuthorization WorkerCompletion
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical

private theorem wovenScript {parent input scope} (prep : Preparation parent input scope)
    {p : LocalState.Plan} (scopeEq : p.scope = scope) (verdicts : p.mode.verdicts = true)
    {trees jobs slots residual rows r} (source : LocalState.Slots p trees jobs slots)
    (woven : LocalState.weave slots residual = .ok rows) (member : r ∈ rows) (script : r.job.kind = .scripts) :
    ∃ work, ScriptExecution.inspect scope.commitments.projection scope.prepared r = .ok work := by
  induction source generalizing residual rows with
  | nil => cases residual <;> cases woven; simp at member
  | @cons job slot jobs slots head _ ih =>
    cases owned : slot.localResult with
    | some result =>
      cases tail : LocalState.weave slots residual with
      | error e => simp [LocalState.weave, owned, tail] at woven
      | ok rest =>
        have same : result.receipt :: rest = rows := by simpa [LocalState.weave, owned, tail, Except.map] using woven
        subst rows
        rcases List.mem_cons.mp member with rfl | further
        · have original : MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash parent
              (cursor input) input.receivedAt p.scope := scopeEq.symm ▸ prep.original
          have shape := head.receipt_shape original owned
          have kind : job.kind = .scripts := shape.1.1 ▸ script
          have selected : p.mode.owner job.kind = .scripts := by simp [LocalState.Mode.owner, kind, verdicts]
          obtain ⟨_,witness⟩ := head
          simp only [selected] at witness
          obtain ⟨w, checked, known⟩ := witness
          cases Option.some.inj (owned.symm.trans known)
          obtain ⟨tx, localCheck, _⟩ := (LocalScript.produce_sound checked).inspect
          exact ⟨_,scopeEq ▸ localCheck⟩
        · exact ih tail further
    | none =>
      cases residual with
      | nil => simp [LocalState.weave, owned] at woven
      | cons row residual =>
        have origin (same : row.job = slot.job) (kind : row.job.kind = .scripts) : False := by
          have kind : job.kind = .scripts := (same.trans head.1) ▸ kind
          have selected : p.mode.owner job.kind = .scripts := by simp [LocalState.Mode.owner, kind, verdicts]
          have source := head.2
          rw [selected] at source
          obtain ⟨w,_,slotAt⟩ := source
          rw [owned] at slotAt
          cases slotAt
        by_cases same : row.job = slot.job
        · cases ok : row.ok with
          | false =>
            cases residual with
            | cons => simp [LocalState.weave, owned, same, ok] at woven
            | nil =>
              have eq : [row] = rows := by simpa [LocalState.weave, owned, same, ok] using woven
              subst rows
              cases List.mem_singleton.mp member
              exact (origin same script).elim
          | true =>
            cases tail : LocalState.weave slots residual with
            | error e => simp [LocalState.weave, owned, same, ok, tail] at woven
            | ok rest =>
              have eq : row :: rest = rows := by simpa [LocalState.weave, owned, same, ok, tail, Except.map] using woven
              subst rows
              rcases List.mem_cons.mp member with rfl | further
              · exact (origin same script).elim
              · exact ih tail further
        · simp [LocalState.weave, owned, same] at woven

/-- The selected local VM rejects before the residual authorizer. A woven
Script record at its original owner is therefore a positive trace, not
an input on which the later comparison can produce a Script rejection. -/
theorem OriginalDecisionRows.noScriptRefusal {check sdk parent input p scope calls job tx i cause}
    (selected : LocalSelection check (.local sdk) p) (prep : Preparation parent input scope)
    (source : OriginalDecisionRows p scope calls)
    (failed : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Blake2b256.hash) job
      scope.commitments.projection scope.prepared calls.receipts = .error (.script tx i cause)) : False := by
  have replayed := ScriptExecution.checkM_script_error_replayed (Blake2b256.Batch.ideal Blake2b256.hash)
    job scope.commitments.projection scope.prepared calls.receipts tx i cause failed
  obtain ⟨receipt,member,bad,_⟩ := ScriptExecution.collect_failed_receipt replayed
  have kind : receipt.job.kind = .scripts := by
    by_contra no
    simp only [ScriptExecution.inspect,ScriptExecution.selected,no,ite_false] at bad
    cases h : receipt.scriptExecution <;> simp [h] at bad
  obtain ⟨_,_,_,_,_,_,_,_,state⟩ := source.normalized
  have active : p.state.enabled = true := by rw [selected.state]; rfl
  have verdicts : p.state.verdicts = true := by rw [selected.state]; rfl
  have fromState {residual rows} (state : StateRows p scope residual rows) (member : receipt ∈ rows) :
      ∃ work, ScriptExecution.inspect scope.commitments.projection scope.prepared receipt = .ok work := by
    cases state with
    | external off => rw [off] at active; cases active
    | assembled _ made woven =>
      have slots := (LocalState.Plan.produce_source made).slots
      obtain ⟨packetEq,_,readback⟩ := LocalState.Plan.materialize_source woven
      change LocalState.readEnriched _ _ = _ at readback
      rw [packetEq] at readback
      exact wovenScript prep rfl verdicts slots (LocalState.read_weave readback) member kind
  obtain ⟨_,positive⟩ := fromState state member
  cases bad.symm.trans positive

namespace JoinSplitStage

open JoinSplitPlan

/-- Only the original local normalizers can emit these diagnostics, not the
native comparison inventory built and checked by the staged finisher. -/
def NativeError : JoinSplitPlan.Error → Prop
  | .localSignatureInvalid .. | .localGroth16Invalid .. | .localPhgrInvalid .. => False
  | _ => True

private def NativeErrors (out : Except JoinSplitPlan.Error α) : Prop :=
  ∀ e, out = .error e → NativeError e

private theorem NativeErrors.bind {first : Except JoinSplitPlan.Error α} {next : α → Except JoinSplitPlan.Error β}
    (safe : NativeErrors first) (tail : ∀ a, NativeErrors (next a)) : NativeErrors (first.bind next) := by
  cases first with
  | error e => exact fun cause found => safe cause (congrArg Except.error (Except.error.inj found))
  | ok a => exact tail a

private theorem NativeErrors.map {first : Except JoinSplitPlan.Error α} {f : α → β}
    (safe : NativeErrors first) : NativeErrors (first.map f) := by
  cases first with
  | error e => exact fun cause found => safe cause (congrArg Except.error (Except.error.inj found))
  | ok a => intro e bad; cases bad

private theorem collectNative {f : α → Except JoinSplitPlan.Error β} (safe : ∀ a, NativeErrors (f a)) (xs : List α) :
    NativeErrors (collectM (m := Id) f xs) := by
  induction xs with
  | nil => intro e bad; cases bad
  | cons a xs ih =>
    intro e bad
    cases h : f a with
    | error err =>
      have same : err = e := by simpa [collectM, h, bind, Bind.bind, pure, Pure.pure] using bad
      exact safe a e (same ▸ h)
    | ok b =>
      simp only [collectM, h] at bad
      exact ih.map e bad

private theorem targetsNative (i : Nat) (views : List Zcash.Transaction.Supported.View) : NativeErrors (targetsFrom i views) := by
  induction views generalizing i with
  | nil => intro e bad; cases bad
  | cons view rest ih =>
    unfold targetsFrom
    split
    · exact ih _
    · split
      · exact ih _
      · split
        · intro e bad; cases bad; trivial
        · exact (ih _).map

private theorem signingNative (sha : ShaExchange Id) (blake : BlakeExchange Id) job era target :
    NativeErrors (signingMessageM (m := Id) sha blake job era target) := by
  intro e failed
  unfold signingMessageM at failed
  cases h : signingSchedule era target with
  | error err =>
    simp only [h] at failed
    have same : err = e := Except.error.inj failed
    subst err
    unfold signingSchedule at h
    simp only [Except.mapError] at h
    split at h <;> split at h <;> cases h <;> trivial
  | ok plan =>
    cases plan with
    | sha256d bytes =>
      simp only [h, signingShaM] at failed
      dsimp only [bind,pure] at failed
      split at failed
      · cases failed; trivial
      · simp only [Except.mapError] at failed
        split at failed <;> cases failed
        trivial
    | personalized stages =>
      simp only [h] at failed
      dsimp only [bind,pure] at failed
      split at failed <;> cases failed <;> trivial

private theorem hSigNative (blake : BlakeExchange Id) job tx i msg : NativeErrors (hSigM (m := Id) blake job tx i msg) := by
  intro e failed
  unfold hSigM at failed
  dsimp only [bind, pure] at failed
  split at failed
  · cases failed
    trivial
  · split at failed <;> cases failed <;> trivial

private theorem compareNative {calls receipts} : NativeErrors (compareCalls calls receipts) := by
  induction calls generalizing receipts with
  | nil => intro e bad; cases receipts <;> cases bad; trivial
  | cons call calls ih =>
    cases receipts with
    | nil => intro e bad; cases bad; trivial
    | cons receipt receipts =>
      unfold compareCalls
      split
      · exact ih
      · intro e bad; cases bad; cases call <;> trivial

theorem checkM_nativeError {sha : ShaExchange Id} {blake : BlakeExchange Id} {job prepared projection receipts e}
    (failed : checkM (m := Id) sha blake job prepared projection receipts = .error e) : NativeError e := by
  have planSafe : NativeErrors (planM (m := Id) sha blake job prepared projection) := by
    unfold planM buildM
    cases picked : targets projection with
    | error err =>
      intro e failed
      have same : err = e := Except.error.inj (show (Except.error err : Except Error Inventory) = .error e from failed)
      exact targetsNative _ _ e (same ▸ picked)
    | ok inventory =>
      apply collectNative _ inventory
      intro target e failed
      unfold buildTransactionM at failed
      cases signed : signingMessageM (m := Id) sha blake job prepared.era target with
      | error err =>
        have same : err = e := by simpa [signed, bind, Bind.bind, pure, Pure.pure] using failed
        exact signingNative sha blake job prepared.era target e (same ▸ signed)
      | ok msg =>
        apply (collectNative (f := fun (description,index) => (hSigM (m := Id) blake job target.txIndex index
          (messageFor (target.authorization.materialize target.view.bytes).publicKey description)).map
            (makeProof prepared target index description
              (messageFor (target.authorization.materialize target.view.bytes).publicKey description)))
            (fun ⟨_,_⟩ => (hSigNative blake _ _ _ _).map) _).map
        simp only [signed] at failed
        exact failed
  change ((planM (m := Id) sha blake job prepared projection).bind (compare · receipts)) = _ at failed
  exact planSafe.bind (fun inventory => compareNative.bind (fun _ _ bad => by cases bad)) e failed

end JoinSplitStage

open MixedBlockValidation

/-- The noncompletion diagnostics that denote consensus invalidity, not
staged context, resource, transport, or ownership failures. -/
inductive NoncompletionDiagnostic : MixedBlockValidation.Error → Prop where
  | script {tx input cause} : NoncompletionDiagnostic (.scriptExecution (.script tx input cause))
  | joinSignature {tx label input} : NoncompletionDiagnostic (.joinSplitInputs (.localSignatureInvalid tx label input))
  | phgr {tx js e} : NoncompletionDiagnostic (.joinSplitInputs (.localPhgrInvalid tx js e))
  | groth {tx js e} : NoncompletionDiagnostic (.joinSplitInputs (.localGroth16Invalid tx js e))
  | sprout {tx js} : NoncompletionDiagnostic (.sproutConstruction (.unknownAnchor tx js))

private theorem noHistoryFault {err}
    (bad : NoncompletionDiagnostic (historyFailure err)) : False := by cases err <;> cases bad

private theorem disjointMap {source : Except ε α} {map : ε → MixedBlockValidation.Error} {e}
    (err : source.mapError map = .error e) (meaning : NoncompletionDiagnostic e)
    (safe : ∀ a, source = .error a → NoncompletionDiagnostic (map a) → False) : False := by
  cases source with
  | ok a => cases err
  | error a => exact safe a rfl (Except.error.inj err ▸ meaning)

private theorem headerNoDiagnostic {scope job e}
    (bad : checkHeaderM (m := Id) (Blake2b256.Batch.ideal Blake2b256.hash) job scope = .error e)
    (meaning : NoncompletionDiagnostic e) : False := by
  unfold checkHeaderM at bad
  split at bad
  · split at bad
    · cases Except.error.inj bad
      cases meaning
    · rename_i h _
      change ((match Zcash.Commitments.HistoryAuthorization.combineM (m := Id)
          (Blake2b256.Batch.ideal Blake2b256.hash) job h.root scope.commitments.authorizationRoot with
        | .error e => .error (.historyAuthorization e)
        | .ok digest => if scope.prepared.block.commitment = digest then .ok ⟨scope,some digest⟩
            else .error .headerCommitment) : Except MixedBlockValidation.Error HeaderChecked) = .error e at bad
      split at bad
      · cases Except.error.inj bad
        cases meaning
      · split at bad
        · cases bad
        · cases Except.error.inj bad
          cases meaning
  · cases bad

private theorem planNotesNoDiagnostic {mode scope receipts e}
    (bad : planNotesFor mode scope receipts = .error e) (meaning : NoncompletionDiagnostic e) : False := by
  unfold planNotesFor at bad
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at bad
  repeat' first
    | (cases bad; done)
    | (rename_i err h
       have h' := (Except.error.inj bad) ▸ h
       exact disjointMap h' meaning (fun a _ proof => by first | exact noHistoryFault proof | cases proof))
    | (cases Except.error.inj bad; cases meaning)
    | split at bad

private theorem planHistoryNoDiagnostic {header notes completed e}
    (bad : planHistory header notes completed = .error e) (meaning : NoncompletionDiagnostic e) : False :=
  disjointMap bad meaning (fun _ _ proof => noHistoryFault proof)

set_option maxHeartbeats 2400000 in
/-- Dedicated-local semantic noncompletion failures can only be emitted by
the earlier owners: the finisher neither re-runs their kernels nor
reinterprets a provider error as a negative rule. -/
theorem OriginalDecisionRows.noStagedNoncompletion {check sdk parent input p scope calls job ready e}
    (selected : LocalSelection check (.local sdk) p) (prep : Preparation parent input scope)
    (rows : OriginalDecisionRows p scope calls)
    (failed : originalDecisionBound p scope calls job ready = .error e)
    (meaning : NoncompletionDiagnostic e) : False := by
  unfold originalDecisionBound boundModel MixedBlockValidation.finishBoundM MixedBlockValidation.withHistoryPlanM at failed
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure] at failed
  -- `Id` exchanges reduce to their pure results, including the typed map
  -- from each independently owned component's error vocabulary.
  simp only [Functor.map] at failed
  repeat' first
    | (cases failed; done)
    | (rename_i err h
       have errAt := h
       rw [Except.error.inj failed] at errAt
       first
        | exact headerNoDiagnostic errAt meaning
        | exact planNotesNoDiagnostic errAt meaning
        | exact planHistoryNoDiagnostic errAt meaning
        | exact disjointMap errAt meaning (fun a whereAt tagged => by
            first
            | exact noHistoryFault tagged
            | (cases tagged; done)
            | cases tagged <;> exact rows.noScriptRefusal selected prep whereAt
            | have native := JoinSplitStage.checkM_nativeError whereAt
              cases tagged <;> exact native))
    | (rename_i err h
       have errAt := h
       rw [Except.error.inj failed] at errAt
       unfold compareSapling at errAt
       split at errAt
       · cases errAt
       · cases Except.error.inj errAt
         cases meaning)
    | (rename_i err h
       have errAt := h
       rw [Except.error.inj failed] at errAt
       simp only [selectSprout, compareSprout] at errAt
       split at errAt
       · cases Except.error.inj errAt
         cases meaning
       · split at errAt
         · cases Except.error.inj errAt
           cases meaning
         · cases errAt)
    | split at failed

end Zcash.Runtime.Historical.BranchProbe.LocalSource
