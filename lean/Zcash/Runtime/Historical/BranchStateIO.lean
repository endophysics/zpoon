module

public import Zcash.Runtime.Historical.BranchState
public import Zcash.Runtime.Historical.BranchStagedIO
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.SproutExec
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives BranchStagedIO

/-- The selected authorizer's real residual result is woven into the already
computed state schedule. Neither the authorizer nor an observer supplies
any covered row. -/
theorem withState_authorize_returned {state authorization base scope rows exchanges}
    (enabled : state.enabled = true)
    (ran : Returns ((withState state authorization base).authorize scope rows) exchanges) :
    ∃ (calls : Exchanges Transport) (produced : LocalState.Produced ⟨state, authorization, scope⟩)
      (packet : LocalState.Materialized ⟨state, authorization, scope⟩),
      (LocalState.Plan.produce ⟨state, authorization, scope⟩) = .ok produced ∧
      Returns (base.authorize scope rows) calls ∧
      (LocalState.Plan.materialize ⟨state, authorization, scope⟩ produced calls.receipts) = .ok packet ∧
      exchanges.receipts = packet.receipts ∧ exchanges.inspect = calls.inspect := by
  simp only [withState, enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨produced, production, rerun⟩ := transport_bind ran
  obtain ⟨calls, replied, rerun⟩ := transport_bind rerun
  obtain ⟨packet, woven, rerun⟩ := transport_bind rerun
  have checked {ε α : Type} {step : Except ε α} {map : ε → Failure} {out : α}
      (ran : Returns (ExceptT.mk (pure (step.mapError map)) : Transport α) out) : step = .ok out := by
    obtain ⟨s,t,ran⟩ := ran
    have ok : step.mapError map = .ok out := (EST.Out.ok.inj ran).1
    cases step with
    | error => cases ok
    | ok x => exact congrArg Except.ok (Except.ok.inj ok)
  refine ⟨calls, produced, packet, checked production, replied, checked woven, ?_⟩
  cases selected : state.trees <;> simp only [selected, ↓reduceIte] at rerun <;>
    cases (pure_returns rerun) <;> exact ⟨rfl, rfl⟩

/-- Primitive reply laws of a selected local-state run, independent of which
authorization roles the worker performs locally. -/
structure StateIOExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) : Prop where
  resources : ∀ (input : Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨input.raw, 0, input.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan
  preparation : ∀ b, Returned (backend providers) b →
    ShaReplies p.sha (realize b).sha ∧ BlakeReplies p.blake (realize b).blake
  completion : ∀ b, Returned (backend providers) b → ∀ scope receipts e,
    Returns ((realize b).authorize scope receipts) e →
      BlakeReplies p.blake e.blake ∧ HistoryReplies p.blake e.history ∧
      NoteReplies p.sinsemilla e.note ∧ SaplingReplies p.pedersen e.sapling

theorem preparation_resources {sha blake j before cursor time scope}
    (bound : ∀ plan, MixedBlockCommitments.Staged.preflight cursor = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : MixedBlockValidation.prepareExactM (m := Id) sha blake j before cursor time = .ok scope) :
    ∃ plan, MixedBlockProjection.planExact cursor = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan := by
  open MixedBlockCommitments.Staged in
  cases checked : preflight cursor with
  | error e =>
    unfold MixedBlockValidation.prepareExactM at ready
    split at ready
    · cases ready
    · simp [decodeExactM, checked] at ready
  | ok plan =>
    have within := bound plan checked
    unfold preflight at checked
    cases planned : MixedBlockProjection.planExact cursor with
    | error => simp [planned, Except.mapError, bind, Except.bind] at checked
    | ok plan' =>
      cases count : MixedBlockCommitments.checkCount plan'.view.transactions.length with
      | error => simp [planned, count, Except.mapError, bind, Except.bind] at checked
      | ok u =>
        cases u
        cases bounded : checkResources plan' with
        | error => simp [planned, count, bounded, Except.mapError, bind, Except.bind] at checked
        | ok u =>
          cases u
          have eq : plan' = plan := by
            simpa [planned, count, bounded, Except.mapError, bind, Except.bind, pure, Except.pure] using checked
          subst plan
          exact ⟨plan', rfl, count, within⟩

theorem noteIdealTruth (tree) : NoteTreeStaged.Truthful tree (NoteTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

theorem saplingIdealTruth (tree) : SaplingTreeStaged.Truthful tree (SaplingTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

def nativeStateChecker (p : Providers) (b : Backend Transport) : Checker Transport :=
  if p.localSprout then validateSproutM b p.script
  else if p.script.enabled then validateScriptsM b p.script else validateM b

theorem attemptWith_nativeState_returned {providers realize limit c x} {ok : Checked c x}
    (native : providers.actionMode = .native) (sapling : providers.localSapling = none)
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    ∃ b, Returned (backend providers) b ∧ Returns (nativeStateChecker providers (realize b) c x) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold attemptWith at ran
  by_cases blocked : c.generation ≥ limit
  · simp only [blocked, ↓reduceIte] at ran
    cases ran
  · simp only [blocked, ↓reduceIte] at ran
    obtain ⟨ret,_,ran,done⟩ := returned_bind ran
    have eq : ret = .error (.ok ok) ∨ ret = .ok (.ok ok) := by
      cases ret <;> cases (EST.Out.ok.inj done).1 <;> simp
    change EST.tryCatch _ _ s = _ at ran
    unfold EST.tryCatch at ran
    split at ran
    · rename_i result w entered
      cases ran
      obtain ⟨b,u,host,after⟩ := returned_bind entered
      have selection : (providers.actionMode != .native || providers.localSapling.isSome) = false := by
        rw [native, sapling]
        rfl
      simp only [selection, Bool.false_eq_true, ↓reduceIte] at after
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          have same : .error (.ok accepted) = ret := by
            dsimp only at done
            repeat' first
              | exact (EST.Out.ok.inj done).1
              | (obtain ⟨⟨⟩,_,_,last⟩ := returned_bind done; exact (EST.Out.ok.inj last).1)
              | split at done
          rcases eq with eq | eq
          · cases Except.ok.inj (Except.error.inj (same.trans eq))
            exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases same.trans eq
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

theorem nativeStateChecker_steps {providers b c x} {ok : Checked c x}
    (checked : Returns (nativeStateChecker providers b c x) (.ok ok)) :
    ∃ (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)),
      Returns (prepareM b c x.source) (.ok scope) ∧
      (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout ∧
      Returns (b.authorize scope x.receipts) e ∧
      (providers.localSprout = true → providers.script.check e.receipts = true) ∧
      Returns (MixedBlockValidation.finishForM .native e.blake e.history e.note e.sapling
        b.job e.noteJob scope e.receipts sprout) (.ok ok.result) ∧
      Returns (e.inspect (.ok ok.result)) () := by
  unfold nativeStateChecker at checked
  cases configured : providers.localSprout with
  | true =>
    simp only [configured, ↓reduceIte, validateSproutM] at checked
    obtain ⟨candidate, staged, checked⟩ := transport_bind checked
    cases candidate with
    | error err => cases pure_returns checked
    | ok scope =>
      cases ready : MixedBlockValidation.prepareSprout scope with
      | error err =>
        simp only [ready] at checked
        cases pure_returns checked
      | ok sprout =>
        simp only [ready] at checked
        obtain ⟨e, auth, checked⟩ := transport_bind checked
        by_cases allowed : providers.script.check e.receipts = true
        · simp only [allowed, ↓reduceIte] at checked
          obtain ⟨result, finished, checked⟩ := transport_bind checked
          obtain ⟨⟨⟩, inspected, checked⟩ := transport_bind checked
          cases result with
          | error err => cases pure_returns checked
          | ok accepted =>
            have exactResult : accepted = ok.result := congrArg Checked.result (Except.ok.inj (pure_returns checked))
            rw [exactResult] at finished
            unfold MixedBlockValidation.finishSproutM at finished
            split at finished
            · cases pure_returns finished
            · exact ⟨scope, e, some sprout, staged, by simp [ready], auth, fun _ => allowed,
                finished, exactResult ▸ inspected⟩
        · simp only [allowed] at checked
          cases pure_returns checked
  | false =>
    simp only [configured, Bool.false_eq_true, ↓reduceIte] at checked
    have invoke :
        ∃ scope e, Returns (prepareM b c x.source) (.ok scope) ∧
          Returns (b.authorize scope x.receipts) e ∧
          Returns (MixedBlockValidation.finishM e.blake e.history e.note e.sapling
            b.job e.noteJob scope e.receipts) (.ok ok.result) ∧
          Returns (e.inspect (.ok ok.result)) () := by
      cases script : providers.script.enabled <;>
        simp only [script, Bool.false_eq_true, ↓reduceIte, validateScriptsM, validateM] at checked <;>
        obtain ⟨prep, staged, checked⟩ := transport_bind checked <;>
        cases prep with
        | error err => cases pure_returns checked
        | ok scope =>
          obtain ⟨e, auth, checked⟩ := transport_bind checked
          first
          | have step := transport_bind checked
            clear step
          | by_cases allowed : providers.script.check e.receipts = true <;>
              simp only [allowed, ↓reduceIte] at checked
            case neg => cases pure_returns checked
          obtain ⟨result, finished, checked⟩ := transport_bind checked
          obtain ⟨⟨⟩, inspected, checked⟩ := transport_bind checked
          cases result with
          | error err => cases pure_returns checked
          | ok accepted =>
            have exactResult : accepted = ok.result := congrArg Checked.result (Except.ok.inj (pure_returns checked))
            exact ⟨scope, e, staged, auth, exactResult ▸ finished, exactResult ▸ inspected⟩
    obtain ⟨scope, e, staged, auth, finished, inspected⟩ := invoke
    exact ⟨scope, e, none, staged, rfl, auth, by simp, finished, inspected⟩

end Zcash.Runtime.Historical.BranchProbe
