module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.LivePath
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.RetainedCore
public import Zcash.Experimental.NU8.Monetary
public import Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8MonetaryReadback

public section

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication
open Zcash.Chain.Historical.Monetary (Inventory)

/-- Interpret the native operations of the entered worker arm only. With
no batch owner, the charged clause is unreachable. -/
structure WorkerExchanges (p : NU8Acceptance.Providers) (m : Meaning) : Prop where
  ordinary : OrdinaryExchanges p m
  charged : ∀ {session q out} h, p.batch = some h →
    ∀ (seen : BatchReadback p session h q out) (run : Reached seen), Semantics m run

theorem WorkerExchanges.unowned {providers m} (unowned : providers.batch = none)
    (ordinary : OrdinaryExchanges providers m) : WorkerExchanges providers m :=
  ⟨ordinary, fun _ selected => by simp [unowned] at selected⟩

/-- The measured skip and source rows are read from the exact returned
ordinary ticket, not from its JSON representation. -/
def ordinarySource {m q out} (seen : Individual q out) (law : seen.Laws m)
    (prior : Fidelity m q.before) : ReachedSource m out := by
  have run := seen.stages.execution law.hashes (fun _ => law.trees)
  exact ⟨_,_,_,_,_,_,_,run.sound prior law.header law.observations,seen.stages.skippedOutputs⟩

/-- An aggregate positive is interpreted only under the existing batch
exclusion, with reached execution and the original owner ticket intact. -/
noncomputable def chargedSource {m p session handle q out} {a : BatchReadback p session handle q out}
    (seen : Reached a) (law : Semantics m seen) (prior : Fidelity m q.before)
    (safe : ¬ TranscriptBad out.batch) : ReachedSource m out :=
  ⟨_,_,_,_,_,_,_,seen.transition law prior safe,seen.stages.skippedOutputs⟩

private inductive WorkerReadback (p : NU8Acceptance.Providers) (session : Nat)
    (traces : IO.Ref (Array Lean.Json)) (q : Scope) (out : Ready q) (s t : World) where
  | ordinary (start : World) (ran : ordinaryAttempt p session traces q start = .ok (.ok out) t)
      (seen : OrdinaryReturn p session q out)
  | opted (h : NU8BatchOwner.Handle) (mode : Mode) (observed : BatchReadback p session h q out)
      (selected : p.batch = some h) (entered : NU8BatchOwner.mode h s = .ok (some mode) observed.workerAt)
      (log : observed.traceLog = traces) (finish : observed.workerDone = t) (run : Reached observed)

private theorem readWorker {p session traces q out s t}
    (ran : selectedAttempt p session traces q s = .ok (.ok out) t) :
    Nonempty (WorkerReadback p session traces q out s t) := by
  rcases worker_readback_at ran with ⟨start,ordinary⟩ | ⟨h,mode,seen,selected,entered,log,finish⟩
  · obtain ⟨seen⟩ := ordinary_configured_read ordinary
    exact ⟨.ordinary start ordinary seen⟩
  · obtain ⟨run⟩ := seen.reached
    exact ⟨.opted h mode seen selected entered log finish run⟩

private structure ReturnedWorker (p : NU8Acceptance.Providers) (session : Nat)
    (traces : IO.Ref (Array Lean.Json)) (q : Scope) (out : Ready q) where
  start : World
  finish : World
  ran : selectedAttempt p session traces q start = .ok (.ok out) finish
  read : WorkerReadback p session traces q out start finish

/-- Fix the reached reader before asking for opening laws. Choose the
observed worker stages, not an arbitrary acceptance transition. -/
noncomputable def workerSource {m p session traces q out}
    (returned : Returned (selectedAttempt p session traces q) (.ok out))
    (laws : WorkerExchanges p m) :
    Fidelity m q.before → (¬ TranscriptBad out.batch) → ReachedSource m out :=
  let bound := Classical.choice (show Nonempty (ReturnedWorker p session traces q out) from by
    obtain ⟨s,t,ran⟩ := returned
    obtain ⟨read⟩ := readWorker ran
    exact ⟨⟨s,t,ran,read⟩⟩)
  match bound.read with
  | .ordinary _ _ seen => fun prior _ => ordinarySource seen.run (laws.ordinary seen) prior
  | .opted handle _ seen selected _ _ _ run =>
    chargedSource run (laws.charged handle selected seen run)

/-- The selected local Action and Sapling inventories are indexed by the
very same plan and ordered answers as the monetary source. -/
structure LocalReachedSource (p : NU8Acceptance.Providers) (check : NU8Acceptance.ActionCheck) (m : Meaning)
    (session : Nat) {q : Scope} (out : Ready q) where
  source : ReachedSource (ActionLocal.meaning check p.localSapling m) out
  action : ActionLocalSelection.Used out session source.work.plan source.answers.shielded
  checker : ∀ a ∈ out.localActions, a.residual.checker = check
  sapling : ActionLocalSelection.UsedSapling out p.localSapling session source.work.plan source.answers.shielded

private noncomputable def actionSource {p check m session} {q : Scope} {out : Ready q}
    (installed : NU8LocalAction.Installed p check m session out) : LocalReachedSource p check m session out :=
  Classical.choice (show Nonempty (LocalReachedSource p check m session out) from by
    obtain ⟨build,c,w,r,a,trees,mmr,transition,action,checker,sapling,skip⟩ := installed
    exact ⟨⟨⟨build,c,w,r,a,trees,mmr,transition,skip⟩,action,checker,sapling⟩⟩)

/-- Both local-authorization inventories refer to this selected worker's
installed evidence. No native verdict for them is recreated. -/
noncomputable def actionWorkerReadback {p check m session traces q out}
    (ran : Returned (NU8LocalAction.selectedActionAttempt p check session traces q) (.ok out))
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (safe : ¬ TranscriptBad out.batch) : LocalReachedSource p check m session out :=
  actionSource (NU8LocalAction.selected_installed ran laws prior safe)

noncomputable def actionWorkerSource {p check m session traces q out}
    (ran : Returned (NU8LocalAction.selectedActionAttempt p check session traces q) (.ok out))
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (safe : ¬ TranscriptBad out.batch) : ReachedSource (ActionLocal.meaning check p.localSapling m) out :=
  (actionWorkerReadback ran laws prior safe).source

noncomputable def strictActionReader {p check m session handle q out} (owner : p.batch = some handle)
    {a : BatchReadback p session handle q out (some (check,.strict))} (ran : Reached a)
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (_ : ¬ TranscriptBad out.batch) : ReachedSource (ActionLocal.meaning check p.localSapling m) out :=
  (actionSource (NU8LocalAction.audit_installed owner ran laws prior).1).source

theorem strictActionSource {p check m session handle q out} (owner : p.batch = some handle)
    {a : BatchReadback p session handle q out (some (check,.strict))} (ran : Reached a)
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    ReturnedSource (ActionLocal.meaning check p.localSapling m) out ∧ out.batch = [] := by
  have empty := ran.audit_empty
  exact ⟨(strictActionReader owner ran laws prior (by simp [empty, TranscriptBad])).returned,empty⟩

/-- Compose the actual native worker's returned transition with its
accepted-slot opening and creator laws. No other transition is needed. -/
theorem workerOpenRule {providers m session log p past initial choice authority historic recent live q} {out : Ready q}
    (prior : InventoryHistory (p := p) m past initial choice authority (historic := historic) recent q.before live)
    (ran : Returned (selectedAttempt providers session log q) (.ok out))
    (laws : WorkerExchanges providers m)
    (safe : ¬ TranscriptBad out.batch)
    (openings : AcceptedOpeningLaws prior out (workerSource ran laws)) :
    OpenedReturn prior out :=
  OpenedReturn.ofReached prior (workerSource ran laws) safe openings

/-- An owner-free ordinary check has no batch observation to discharge. -/
theorem defaultWorkerOpenRule {providers m session log p past initial choice authority historic recent live q}
    {out : Ready q}
    (prior : InventoryHistory (p := p) m past initial choice authority (historic := historic) recent q.before live)
    (ran : Returned (selectedAttempt providers session log q) (.ok out))
    (unowned : providers.batch = none) (ordinary : OrdinaryExchanges providers m)
    (openings : AcceptedOpeningLaws prior out (workerSource ran (WorkerExchanges.unowned unowned ordinary))) :
    OpenedReturn prior out := by
  rcases worker_readback ran with plain | ⟨_,selected,_,_⟩
  · obtain ⟨_,_,attempt⟩ := plain
    obtain ⟨issued⟩ := ordinary_read attempt
    have safe : ¬ TranscriptBad out.batch := by
      simp [Ready.batch, Assurance.batch, issued.deterministic, Assurance.individual, TranscriptBad]
    exact workerOpenRule prior ran (WorkerExchanges.unowned unowned ordinary) safe openings
  · simp [unowned] at selected

/-- The selected Action-local interpretation includes whichever Sapling
route was configured, and the same conditional observations as this return. -/
theorem actionWorkerOpenRule {providers check m session log p past initial choice authority historic recent live q}
    {out : Ready q}
    (prior : InventoryHistory (p := p) (ActionLocal.meaning check providers.localSapling m)
      past initial choice authority (historic := historic) recent q.before live)
    (ran : Returned (NU8LocalAction.selectedActionAttempt providers check session log q) (.ok out))
    (laws : NU8LocalAction.Exchanges providers check m)
    (safe : ¬ TranscriptBad out.batch)
    (openings : AcceptedOpeningLaws prior out (actionWorkerSource ran laws)) :
    OpenedReturn prior out :=
  OpenedReturn.ofReached prior (actionWorkerSource ran laws) safe openings

/-- Strict audit discharges the observation condition internally. -/
theorem strictActionOpenRule {providers check m session h p past initial choice authority historic recent live q}
    {out : Ready q}
    (prior : InventoryHistory (p := p) (ActionLocal.meaning check providers.localSapling m)
      past initial choice authority (historic := historic) recent q.before live)
    (owner : providers.batch = some h)
    {a : BatchReadback providers session h q out (some (check,.strict))} (ran : Reached a)
    (laws : NU8LocalAction.Exchanges providers check m)
    (openings : AcceptedOpeningLaws prior out (strictActionReader owner ran laws)) :
    OpenedReturn prior out :=
  OpenedReturn.ofReached prior (strictActionReader owner ran laws) (by simp [ran.audit_empty, TranscriptBad]) openings

-- Successful replay keeps every installed observation. A refused command
-- has no retained calls, even if its owner still recorded worker charges.
private theorem replayCoverage {check work inputs next s t calls}
    (ran : LivePath.Replay check work inputs next s t calls) :
    LivePath.batch work.active ⊆ LivePath.batch next.active ∧
    ∀ hit ∈ calls, hit.ready.batch ⊆ LivePath.batch next.active := by
  induction ran with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | @cons c x xs next s u t seen ok returned rest ih =>
    have step : LivePath.batch (RetainedCore.install ok).active = ok.batch ++ LivePath.batch c.active := by
      simp only [RetainedCore.install, LivePath.batch, LivePath.entries, List.flatMap_cons, List.map_append,
        Ready.batch, Assurance.batch]
    refine ⟨fun e mem => ih.1 (by rw [step]; exact List.mem_append_right _ mem), ?_⟩
    intro hit member e mem
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ih.1 (by rw [step]; exact List.mem_append_left _ mem)
    · exact ih.2 hit earlier mem

private theorem retainedCallSafe {check c keys inputs s t out calls}
    (ran : LivePath.Command check c keys inputs s t out calls)
    (safe : ¬ TranscriptBad (LivePath.batch out.published.active)) :
    ∀ hit ∈ calls, ¬ TranscriptBad hit.ready.batch := by
  cases ran with
  | refused => simp
  | accepted _ replay _ installed _ =>
    intro hit mem bad
    obtain ⟨event, heard, wrong⟩ := bad
    exact safe ⟨event, installed.symm ▸ (replayCoverage replay).2 hit mem heard, wrong⟩

/-- Exact ordinary acceptance result, including a rejected or blocked
replacement. The successful calls come from the worker equation. -/
theorem switched {m p past initial choice authority historic c keys inputs s t out recent live}
    {check : Retained.Checker IO}
    (ran : Retained.switchM check c keys inputs s = .ok out t)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (rules : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c keys (LivePath.switch_trace ran).choose)
      (fun parent ok _ => OpenedReturn parent.selected ok)) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened)) ∧
      (out.failure ≠ none → out.published.active = c.active ∧ Nonempty
        (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live)) :=
  acceptancePublication (LivePath.switch_trace ran).choose_spec prior rules

/-- Pending/resume failure does not alter the selected inventory. The same
rule also handles a healthy continuation of a previously refused command. -/
theorem resumed {m p past initial choice authority historic c pending session generation source s t out recent live}
    {check : Retained.Checker IO}
    (ran : Retained.resumeM check c pending session generation source s = .ok out t)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (rules : OpeningAt (m := m) (choice := choice) (historic := historic) (authority := authority)
      (past := past) (initial := initial) (CommandSite c [] (LivePath.resume_trace ran).choose)
      (fun parent ok _ => OpenedReturn parent.selected ok)) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened)) ∧
      (out.failure ≠ none → out.published.active = c.active ∧ Nonempty
        (RetainedOpenings m p past initial choice authority (historic := historic) out.published.active recent live)) :=
  acceptancePublication (LivePath.resume_trace ran).choose_spec prior rules

/-- Installed monetary readback for an actual native worker command.
The command supplies both the rewind and the reached successful returns. -/
theorem workerAcceptance {providers m p past initial choice authority historic session log c keys inputs s t out calls recent live}
    (ran : LivePath.Command (selectedAttempt providers session log) c keys inputs s t out calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (laws : WorkerExchanges providers m)
    (openings : AcceptedCommandOpenings prior keys calls (fun returned =>
      workerSource (session := session) (traces := log) returned laws))
    (safe : ¬ TranscriptBad (LivePath.batch out.published.active)) :
    ∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened) :=
  (acceptancePublication ran prior fun parent ready before after returned site =>
    workerOpenRule parent.selected ⟨before,after,returned⟩ laws
      (retainedCallSafe ran safe _ site.mem) (openings parent ready before after returned site)).1

/-- Without an owner, every reached check is ordinary. There is no
probabilistic hypothesis, including on an already certified incumbent. -/
theorem defaultAcceptance {providers m p past initial choice authority historic session log c keys inputs s t out calls recent live}
    (ran : LivePath.Command (selectedAttempt providers session log) c keys inputs s t out calls)
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) c.active recent live)
    (unowned : providers.batch = none)
    (ordinary : OrdinaryExchanges providers m)
    (openings : AcceptedCommandOpenings prior keys calls (fun returned =>
      workerSource (session := session) (traces := log) returned (WorkerExchanges.unowned unowned ordinary))) :
    ∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      out.published.active next opened) :=
  (acceptancePublication ran prior fun parent ready before after returned site =>
    defaultWorkerOpenRule parent.selected ⟨before,after,returned⟩ unowned ordinary
      (openings parent ready before after returned site)).1

/-- Both switch and resume of the joint-local checker use this consequence of
their returned command, without rechecking the Action or Sapling cases. -/
theorem actionAcceptance {providers check m p past initial choice authority historic session log c keys inputs s t out calls recent live}
    (ran : LivePath.Command (NU8LocalAction.selectedActionAttempt providers check session log) c keys inputs s t out calls)
    (prior : RetainedOpenings (ActionLocal.meaning check providers.localSapling m) p past initial choice authority
      (historic := historic) c.active recent live)
    (laws : NU8LocalAction.Exchanges providers check m)
    (openings : AcceptedCommandOpenings prior keys calls (fun returned =>
      actionWorkerSource (session := session) (traces := log) returned laws))
    (safe : ¬ TranscriptBad (LivePath.batch out.published.active)) :
    ∃ next opened, Nonempty (RetainedOpenings (ActionLocal.meaning check providers.localSapling m) p past initial choice
      authority (historic := historic) out.published.active next opened) :=
  (acceptancePublication ran prior fun parent ready before after returned site =>
    actionWorkerOpenRule parent.selected ⟨before,after,returned⟩ laws
      (retainedCallSafe ran safe _ site.mem) (openings parent ready before after returned site)).1

end Zcash.Runtime.NU8MonetaryPublication
