module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8OrdinaryReadback
import all Zcash.Experimental.NU8.Acceptance.Proofs
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
public import Zcash.Runtime.NU8OrdinaryReadback
public import Zcash.Experimental.NU8.Acceptance.ActionLocalReadback
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

public section
namespace Zcash.Runtime.NU8LocalAction

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open NU8BatchPublication
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

/-- The selected worker's ordinary entry and the collection it actually
returned. `selected` excludes native authorization evidence at Action jobs. -/
structure IndividualReturn (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (session : Nat) (q : Scope) (out : Ready q) where
  run : Individual q out
  configured : ∃ job sLog aLog stages log observe trace,
    run.backend = actionOrdinary p session job sLog aLog stages log observe trace check
  selected : ActionLocalSelection.check session run.work.plan run.answers.shielded = .ok ()
  checkedBy : CheckedBy check run.answers.shielded
  saplingSource : ActionLocalSelection.SaplingSource p.localSapling session run.work.plan run.answers.shielded

theorem IndividualReturn.used {p check session q out} (a : IndividualReturn p check session q out) :
    ActionLocalSelection.Used out session a.run.work.plan a.run.answers.shielded :=
  ActionLocalSelection.used_ordinary a.selected a.run.actions

theorem IndividualReturn.usedSapling {p check session q out} (a : IndividualReturn p check session q out) :
    ActionLocalSelection.UsedSapling out p.localSapling session a.run.work.plan a.run.answers.shielded := by
  apply a.saplingSource.used _ (authorized_exact a.run.stages.authorized).2.1
  rw [a.run.stages.locals]
  have authorized := a.run.stages.authorized
  simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at authorized
  obtain ⟨_,_,⟨⟩,_,_,_,issued⟩ := authorized
  rw [← issued]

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

/-- The selected Action attempt with the production observation sink. -/
def selectedActionRecordAttempt (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck)
    (session : Nat) (traces : IO.Ref (Array Json)) (emit : NU8Report.AttemptRecord → IO Unit) : Retained.Checker IO :=
  recordedAttempt p session traces emit (some check)

private theorem individual_returned {p check session traces record q out s t}
    (ran : NU8Acceptance.attemptWithAction p session traces id none (some (check,none)) q record s =
      .ok (.ok out) t) :
    SelectedReturn p check session q out := by
  obtain ⟨r,job,sLog,aLog,stages,log,observe,trace,backend⟩ := action_individual_read ran
  have collected := r.stages.collected
  rw [backend,actionOrdinary_collect] at collected
  obtain ⟨selected,origin,sapling⟩ := collect_action_gate collected
  exact .individual ⟨r,⟨job,sLog,aLog,stages,log,observe,trace,backend⟩,selected,origin,sapling⟩

private theorem selected_returned {p : NU8Acceptance.Providers} {check session traces record q out s t}
    (ran : (do
      let mode ← match p.batch with
        | none => pure none
        | some h => NU8BatchOwner.mode h
      NU8Acceptance.attemptWithAction p session traces id (if mode.isSome then p.batch else none)
        (some (check,mode)) q record : IO _) s = .ok (.ok out) t) :
    SelectedReturn p check session q out := by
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
      obtain ⟨a,_⟩ := action_batch_record_returned_at (p := p) (h := h) next
      obtain ⟨r⟩ := a.reached
      exact .opted h mode owned a r

/-- This conclusion is obtained from the successful returned `Ready`, not a
trace log, request count, or second invocation of the selected checker. -/
theorem selected_readback {p check session traces q out}
    (returned : Returned (selectedActionAttempt p check session traces q) (.ok out)) :
    SelectedReturn p check session q out := by
  obtain ⟨s,t,ran⟩ := returned
  unfold selectedActionAttempt NU8Acceptance.attemptAuthorized at ran
  dsimp only at ran
  by_cases conflict : p.redpallas.isSome = true <;> simp only [conflict,↓reduceIte] at ran
  · cases ran
  · exact selected_returned (record := none) (traces := traces) ran

/-- Streaming the attempt record does not change the reached action authority
or the live owner's claim for the selected return. -/
theorem selected_record_readback {p check session traces emit q out}
    (returned : Returned (selectedActionRecordAttempt p check session traces emit q) (.ok out)) :
    SelectedReturn p check session q out := by
  obtain ⟨s,t,ran⟩ := returned
  unfold selectedActionRecordAttempt recordedAttempt NU8Acceptance.attemptRecordAuthorized at ran
  dsimp only at ran
  by_cases conflict : p.redpallas.isSome = true <;>
    simp only [Option.isSome_some,Bool.true_and,Option.map_some,conflict,↓reduceIte] at ran
  · cases ran
  · exact selected_returned ran

structure ResidualExchanges (keys : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (m : Meaning) (build : Authorization.PQ.Build) (jobs : List MixedShielded.Job) (r : Answers) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  recovery : Economics.truthful m.recovery r.recovery
  native : keys = none → ∀ (i : Nat) (j : MixedShielded.Job) key receipts,
    jobs[i]? = some j → r.shielded[i]? = some (MixedShielded.Evidence.mk key receipts) →
    j.pool = .sapling → ∀ receipt ∈ receipts, receipt.accepted = true → m.shielded.meaning j receipt.call

private theorem ResidualExchanges.interpretation {keys session m build plan r check}
    (law : ResidualExchanges keys m build (MixedShielded.jobs plan) r)
    (action : CheckedBy check r.shielded)
    (sapling : ActionLocalSelection.SaplingSource keys session plan r.shielded)
    (selected : ∀ i j e, (MixedShielded.jobs plan)[i]? = some j → r.shielded[i]? = some e →
      ActionLocalSelection.selected plan.prepared session i j e.action? = true) :
    ActionLocal.Interpretation check keys m.shielded (MixedShielded.jobs plan) r.shielded := by
  refine ⟨fun _ _ e a _ rowAt => action e (List.mem_of_getElem? rowAt) a,
    fun _ _ _ jobAt rowAt => sapling.local_keys jobAt rowAt,?_⟩
  intro i j key receipts jobAt rowAt
  have pool := ActionLocalSelection.uncovered (selected i j _ jobAt rowAt)
  have noKeys := sapling.native_mode jobAt rowAt pool
  exact ⟨noKeys,pool,law.native noKeys i j key receipts jobAt rowAt pool⟩

private theorem batch_sources {p h config check mode plan rows}
    (wire : ActionWireReached p h config check mode plan rows) :
    ActionLocalSelection.SaplingSource p.localSapling plan.owner.session plan.mixed (rows.map Batch.Reply.observed) ∧
      ∀ i j e, plan.shielded[i]? = some j → (rows.map Batch.Reply.observed)[i]? = some e →
        ActionLocalSelection.selected plan.mixed.prepared plan.owner.session i j e.action? = true := by
  have picked : ∀ i j e, plan.shielded[i]? = some j → (rows.map Batch.Reply.observed)[i]? = some e →
      ActionLocalSelection.selected plan.mixed.prepared plan.owner.session i j e.action? = true := by
    intro i j e jobAt observedAt
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp
      (by simpa only [List.getElem?_map] using observedAt)
    rw [Batch.Reply.observed_action]
    exact ActionLocalSelection.checkBatch_at wire.selected jobAt atRow
  have raw := batch_sapling (keys := p.localSapling) wire.answered
  exact ⟨(raw.map Batch.Reply.observed_local).source picked,picked⟩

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

/-- The source transition and both inventories use the same collected answers
and installed state. The Action checker and Sapling owner session are those
of this issuance, not of a later check on a copy of the input. -/
@[expose] def Installed (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (session : Nat) {q : Scope} (out : Ready q) : Prop :=
  ∃ build c w r authorized trees mmr,
    Transition (ActionLocal.meaning check p.localSapling m) q out.after build c w r authorized trees mmr ∧
    ActionLocalSelection.Used out session w.plan r.shielded ∧
    (∀ a ∈ out.localActions, a.residual.checker = check) ∧
    ActionLocalSelection.UsedSapling out p.localSapling session w.plan r.shielded ∧
    out.skippedOutputs = Monetary.skippedOutputValue c.prepared.proposal.rows

private theorem IndividualReturn.installed {p check m session q out} (a : IndividualReturn p check session q out)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    Installed p check m session out := by
  obtain ⟨ctx,law⟩ := laws.ordinary session q out a
  have ex := a.run.stages.execution ctx.hashes (ctx.trees a.run.candidate a.run.work a.run.trees)
  have shielded := law.interpretation a.checkedBy a.saplingSource a.used.indexed
  have interpreted := ActionLocal.interpreted (authorized_exact a.run.stages.authorized).2.1
    shielded law.scripts law.recovery
  refine ⟨_,_,_,_,_,_,_,ex.sound (m := ActionLocal.meaning check p.localSapling m)
    prior (fun owner h => ctx.header _ owner (h ▸ a.run.stages.observedHeader))
    interpreted,a.used,?_,a.usedSapling,a.run.stages.skippedOutputs⟩
  intro checked mem
  obtain ⟨i,j,r,jobAt,replyAt,localAt,_,_⟩ := a.used.owner mem
  exact shielded.selected i j r checked jobAt replyAt localAt

set_option maxHeartbeats 600000 in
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
  obtain ⟨wire⟩ := r.action_wire
  obtain ⟨source,picked⟩ := batch_sources wire
  have checked : CheckedBy check (r.answers.shielded.map Batch.Reply.observed) := by
    intro e mem evidence atEvidence
    obtain ⟨row,seen,rfl⟩ := List.mem_map.mp mem
    rw [Batch.Reply.observed_action] at atEvidence
    exact NU8BatchWire.runLocalAction_checker wire.answered seen atEvidence
  have done := Batch.authorize_checked r.authorization
  have interpreted := ActionLocal.interpretedBatch done safe
    (law.interpretation checked source picked) law.scripts law.recovery
  have retained : out.localSapling = r.answers.shielded.filterMap Batch.Reply.local? := by
    have authorized := r.authorization
    simp only [authorizeBatch,authorizeWith,bind_ok,map_ok,pure_ok] at authorized
    obtain ⟨_,_,⟨⟩,_,_,_,issued⟩ := authorized
    exact r.stages.locals.trans (congrArg Authorized.localSapling issued).symm
  have kept : out.localSapling = r.answers.counterfactual.shielded.filterMap MixedShielded.Evidence.local? := by
    change out.localSapling =
      (r.answers.shielded.map Batch.Reply.counterfactual).filterMap MixedShielded.Evidence.local?
    rw [retained,List.filterMap_map]
    exact congrArg (fun read => r.answers.shielded.filterMap read) (funext Batch.Reply.counterfactual_local).symm
  have sapling : ActionLocalSelection.UsedSapling out p.localSapling session r.work.plan r.answers.counterfactual.shielded :=
    (source.counterfactual (r := r.answers)).used kept (Batch.finish_counterfactual done safe)
  have actions : ActionLocalSelection.Used out session r.work.plan r.answers.counterfactual.shielded :=
    ActionLocalSelection.used_batch wire.selected r.actions
  refine ⟨_,_,_,_,_,_,_,work.sound (m := ActionLocal.meaning check p.localSapling m)
    prior (fun owner h => ctx.header _ owner (h ▸ r.stages.observedHeader))
    interpreted,actions,?_,sapling,r.stages.skippedOutputs⟩
  intro checked mem
  obtain ⟨_,_,_,_,replyAt,localAt,_,_⟩ := actions.owner mem
  obtain ⟨original,found,rfl⟩ := Batch.reply_at replyAt
  exact NU8BatchWire.runLocalAction_checker wire.answered (List.mem_of_getElem? found)
    ((Batch.Reply.counterfactual_action original).symm.trans localAt)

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

private theorem SelectedReturn.installed {p check m session q out} (reached : SelectedReturn p check session q out)
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out := by
  cases reached with
  | individual a => exact a.installed laws prior
  | opted _ _ owned _ r => exact Reached.installedActions owned r laws prior outside

/-- The conditional consequence is only under the exclusion for the exact
retained observations of this `Ready`. No positive aggregate is relabelled
as an individual signature check. -/
theorem selected_installed {p check m session traces q out}
    (ran : Returned (selectedActionAttempt p check session traces q) (.ok out))
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out :=
  (selected_readback ran).installed laws prior outside

theorem selected_record_installed {p check m session traces emit q out}
    (ran : Returned (selectedActionRecordAttempt p check session traces emit q) (.ok out))
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out :=
  (selected_record_readback ran).installed laws prior outside

theorem recorded_acceptance_installed {p check m session attempts q out}
    (ran : Returned (recordedAcceptanceCheck p (some check) session attempts q) (.ok out))
    (laws : Exchanges p check m) (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (outside : ¬ TranscriptBad out.batch) : Installed p check m session out := by
  obtain ⟨cell,traces,returned⟩ := recorded_acceptance_returned ran
  exact selected_record_installed (traces := traces) (emit := cell.set ∘ some) returned laws prior outside

end Zcash.Runtime.NU8LocalAction
