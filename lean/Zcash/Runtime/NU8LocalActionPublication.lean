module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Runtime.NU8OrdinaryReadback
public import Zcash.Experimental.NU8.Acceptance.ActionLocalReadback
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open NU8BatchPublication

/-- The selected worker's ordinary entry and the collection it actually
returned. `selected` excludes native authorization evidence at Action jobs. -/
structure IndividualReturn (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (session : Nat) (q : Scope) (out : Ready q) where
  run : Individual q out
  configured : ∃ job sLog aLog stages log observe trace,
    run.backend = actionOrdinary p session job sLog aLog stages log observe trace check
  selected : ActionLocalSelection.check session run.work.plan run.answers.shielded = .ok ()
  checkedBy : CheckedBy check run.answers.shielded

theorem IndividualReturn.used {p check session q out} (a : IndividualReturn p check session q out) :
    ActionLocalSelection.Used out session a.run.work.plan a.run.answers.shielded :=
  ActionLocalSelection.used_ordinary a.selected a.run.actions

/-- The entered mode, determined by the live owner at the start of this
attempt. The opt-in arm has an actual entered batch validator and claim. -/
inductive SelectedReturn (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (session : Nat) (q : Scope) (out : Ready q) : Prop where
  | individual (r : IndividualReturn p check session q out)
  | opted (h : NU8BatchOwner.Handle) (mode : Mode) (owned : p.batch = some h)
      (a : BatchReadback p session h q out (some (check,mode))) (r : Reached a)

def selectedActionAttempt (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (session : Nat) (traces : IO.Ref (Array Json)) : Retained.Checker IO :=
  NU8Acceptance.attemptAuthorized p (some check) session traces id

private theorem individual_returned {p check session traces q out s t}
    (ran : NU8Acceptance.attemptWithAction p session traces id none (some (check,none)) q s = .ok (.ok out) t) :
    SelectedReturn p check session q out := by
  obtain ⟨r,job,sLog,aLog,stages,log,observe,trace,backend⟩ := action_individual_read ran
  have collected := r.stages.collected
  rw [backend,actionOrdinary_collect] at collected
  obtain ⟨selected,origin⟩ := collect_action_gate collected
  exact .individual ⟨r,⟨job,sLog,aLog,stages,log,observe,trace,backend⟩,selected,origin⟩

/-- This conclusion is obtained from the successful returned `Ready`, not a
trace log, request count, or second invocation of the selected checker. -/
theorem selected_readback {p check session traces q out}
    (returned : Returned (selectedActionAttempt p check session traces q) (.ok out)) :
    SelectedReturn p check session q out := by
  obtain ⟨s,t,ran⟩ := returned
  unfold selectedActionAttempt NU8Acceptance.attemptAuthorized at ran
  dsimp only at ran
  by_cases conflict : p.redpallas.isSome = true
  · simp only [conflict,↓reduceIte] at ran
    cases ran
  · simp only [conflict] at ran
    cases owned : p.batch with
    | none =>
      simp only [owned] at ran
      exact individual_returned (NU8RedJubjub.skipPure ran)
    | some h =>
      simp only [owned] at ran
      obtain ⟨mode,u,_,next⟩ := returned_bind ran
      cases mode with
      | none => exact individual_returned next
      | some mode =>
        obtain ⟨a,_,_,_⟩ := action_batch_returned_at (p := p) (h := h) next
        obtain ⟨r⟩ := a.reached
        exact .opted h mode owned a r

structure ResidualExchanges (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (m : Meaning) (build : Authorization.PQ.Build) (jobs : List MixedShielded.Job) (r : Answers) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  recovery : Economics.truthful m.recovery r.recovery
  sapling : ∀ (i : Nat) (j : MixedShielded.Job) (a : LocalSaplingCheck.Evidence), jobs[i]? = some j →
    r.shielded[i]? = some (MixedShielded.Evidence.localSapling a) → ∃ k, keys = some k
  native : ∀ (i : Nat) (j : MixedShielded.Job) key receipts, jobs[i]? = some j →
    r.shielded[i]? = some (MixedShielded.Evidence.mk key receipts) →
    keys = none ∧ j.pool = .sapling ∧ ∀ receipt ∈ receipts, receipt.accepted = true →
      m.shielded.meaning j receipt.call

/-- Laws are for the actual entered exchanges. In particular no native
provider is assumed to decide any Action proof or signature. -/
structure Exchanges (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning) : Prop where
  ordinary : ∀ session q out (r : IndividualReturn p check session q out),
    ActionLocal.IOContext m r.run.backend q ∧
      ResidualExchanges p.localSapling m r.run.backend.build (MixedShielded.jobs r.run.work.plan) r.run.answers
  charged : ∀ session q out h mode, p.batch = some h →
    ∀ (a : BatchReadback p session h q out (some (check,mode))) (r : Reached a),
      ActionLocal.IOContext m a.backend.ordinary q ∧
        ResidualExchanges p.localSapling m a.backend.ordinary.build (MixedShielded.jobs r.work.plan)
          ⟨r.answers.scripts,r.answers.old,r.answers.shielded.map Batch.Reply.observed,r.answers.recovery⟩

/-- The source transition and inventory are indexed by the same collected
answers and exact installed state. The checker identity is the one selected
for this issuance, not a claim about a newly checked copy of an old input. -/
@[expose] def Installed (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (session : Nat) {q : Scope} (out : Ready q) : Prop :=
  ∃ build c w r authorized trees mmr,
    Transition (ActionLocal.meaning check p.localSapling m) q out.after build c w r authorized trees mmr ∧
    ActionLocalSelection.Used out session w.plan r.shielded ∧
    ∀ a ∈ out.localActions, a.residual.checker = check

private theorem IndividualReturn.installed {p check m session q out} (a : IndividualReturn p check session q out)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    Installed p check m session out := by
  obtain ⟨ctx,law⟩ := laws.ordinary session q out a
  have ex := a.run.stages.execution ctx.hashes (ctx.trees a.run.candidate a.run.work a.run.trees)
  have shielded : ActionLocal.Interpretation check p.localSapling m.shielded
      (MixedShielded.jobs a.run.work.plan) a.run.answers.shielded :=
    ⟨fun _ _ e obs _ atRow => a.checkedBy e (List.mem_of_getElem? atRow) obs,law.sapling,law.native⟩
  have interpreted := ActionLocal.interpreted (authorized_exact a.run.stages.authorized).2.1
    shielded law.scripts law.recovery
  refine ⟨_,_,_,_,_,_,_,ex.sound (m := ActionLocal.meaning check p.localSapling m)
    prior (fun owner h => ctx.header _ owner (h ▸ a.run.stages.observedHeader))
    interpreted,a.used,?_⟩
  intro checked mem
  obtain ⟨i,j,r,jobAt,replyAt,localAt,_,_⟩ := a.used.owner mem
  exact shielded.selected i j r checked jobAt replyAt localAt

private theorem Reached.installedActions {p check m session h q out mode} (owned : p.batch = some h)
    {a : BatchReadback p session h q out (some (check,mode))} (r : Reached a)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out := by
  obtain ⟨ctx,law⟩ := laws.charged session q out h mode owned a r
  have safe : ¬ TranscriptBad r.answers.observations := by
    simpa [Ready.batch,Assurance.batch,r.assurance,r.answers.entries_exact] using outside
  have work : Execution m.sha m.pedersen m.sinsemilla a.backend.ordinary.build q r.reply
      r.answers.counterfactual out r.candidate r.work r.authorized r.trees r.history :=
    ⟨r.stages.domain,Economics.staged_sound ctx.hashes r.stages.prepared,r.stages.plan,
      Batch.authorize_counterfactual r.authorization safe,ctx.trees _ _ _ r.stages.built,
      r.stages.history,r.stages.same,r.stages.result,r.stages.charges⟩
  have shielded : ActionLocal.Interpretation check p.localSapling m.shielded
      (MixedShielded.jobs r.work.plan) (r.answers.shielded.map Batch.Reply.observed) := by
    refine ⟨?_,law.sapling,law.native⟩
    intro i j e evidence jobAt observedAt hit
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp
      (by simpa only [List.getElem?_map] using observedAt)
    exact r.action_checker (List.mem_of_getElem? atRow) (by cases row <;> exact hit)
  have interpreted := ActionLocal.interpretedBatch (Batch.authorize_checked r.authorization) safe
    shielded law.scripts law.recovery
  refine ⟨_,_,_,_,_,_,_,work.sound (m := ActionLocal.meaning check p.localSapling m)
    prior (fun owner h => ctx.header _ owner (h ▸ r.stages.observedHeader))
    interpreted,r.usedActions,?_⟩
  intro checked mem
  obtain ⟨i,j,e,jobAt,replyAt,localAt,_,_⟩ := r.usedActions.owner mem
  obtain ⟨original,found,rfl⟩ := Batch.reply_at replyAt
  exact r.action_checker (List.mem_of_getElem? found) (by cases original <;> exact localAt)

/-- An ordinary returned ticket needs no conditional signature hypothesis. -/
theorem ordinary_installed {p check m session q out} (a : IndividualReturn p check session q out)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    Installed p check m session out := a.installed laws prior

/-- Audit returns only individual authorization, with no conditional
observations. Its charged owner execution is distinct from individual mode. -/
theorem audit_installed {p check m session h q out} (owned : p.batch = some h)
    {a : BatchReadback p session h q out (some (check,.strict))} (r : Reached a)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    Installed p check m session out ∧ out.batch = [] := by
  have empty := r.audit_empty
  exact ⟨Reached.installedActions owned r laws prior
    (by rw [empty]; rintro ⟨_,mem,_⟩; exact List.not_mem_nil mem),empty⟩

/-- The conditional consequence is only under the exclusion for the exact
retained observations of this `Ready`. No positive aggregate is relabelled
as an individual signature check. -/
theorem selected_installed {p check m session traces q out}
    (ran : Returned (selectedActionAttempt p check session traces q) (.ok out))
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out := by
  cases selected_readback ran with
  | individual a => exact a.installed laws prior
  | opted _ _ owned _ r => exact Reached.installedActions owned r laws prior outside

end Zcash.Runtime.NU8LocalAction
