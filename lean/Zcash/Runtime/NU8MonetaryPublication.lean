module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Experimental.NU8.Monetary
public import Zcash.Runtime.NU8LocalActionPublication
public import Zcash.Runtime.NU8MonetaryReadback

public section

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication
open Zcash.Chain.Historical.Monetary (Inventory)

/-- The measured source skip and all proof-relevant source facts are read
from the exact returned ordinary ticket, not from its JSON representation. -/
theorem ordinarySource {m q out} (seen : Individual q out) (law : seen.Laws m)
    (prior : Fidelity m q.before) : ReturnedSource m out := by
  have run := seen.stages.execution law.hashes (fun _ => law.trees)
  exact ⟨_,_,_,_,_,_,_,run.sound prior law.header law.observations,seen.stages.skippedOutputs⟩

/-- An aggregate positive is interpreted only under the existing batch
exclusion, with reached execution and the original owner ticket intact. -/
theorem chargedSource {m p session handle q out} {a : BatchReadback p session handle q out}
    (seen : Reached a) (law : Semantics m seen) (prior : Fidelity m q.before)
    (safe : ¬ TranscriptBad out.batch) : ReturnedSource m out :=
  ⟨_,_,_,_,_,_,_,seen.transition law prior safe,seen.stages.skippedOutputs⟩

/-- Default/native operation or the actually selected charged mode. No
extra individual authorization is performed to read monetary effects. -/
theorem workerSource {m p session traces q out}
    (returned : Returned (selectedAttempt p session traces q) (.ok out))
    (ordinary : ∀ observed : Individual q out, observed.Laws m)
    (charged : ∀ h, p.batch = some h → ∀ (observed : BatchReadback p session h q out)
      (run : Reached observed), Semantics m run)
    (prior : Fidelity m q.before) (safe : ¬ TranscriptBad out.batch) : ReturnedSource m out := by
  rcases worker_readback returned with plain | ⟨handle,selected,_,⟨observed⟩⟩
  · obtain ⟨s,t,ran⟩ := plain
    obtain ⟨readback⟩ := ordinary_read ran
    exact ordinarySource readback (ordinary readback) prior
  · obtain ⟨run⟩ := observed.reached
    exact chargedSource run (charged handle selected observed run) prior safe

private theorem actionSource {p check m session} {q : Scope} {out : Ready q}
    (installed : NU8LocalAction.Installed p check m session out) :
    ReturnedSource (ActionLocal.meaning check p.localSapling m) out := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,_,_,_,skip⟩ := installed
  exact ⟨build,c,w,r,a,trees,mmr,transition,skip⟩

/-- Simultaneous local Sapling and Action authorization does not recreate
native proof verdicts. The residual laws are exactly the existing worker
laws for this configured mode, exchanging only reached operations. -/
theorem actionWorkerSource {p check m session traces q out}
    (ran : Returned (NU8LocalAction.selectedActionAttempt p check session traces q) (.ok out))
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before)
    (safe : ¬ TranscriptBad out.batch) : ReturnedSource (ActionLocal.meaning check p.localSapling m) out :=
  actionSource (NU8LocalAction.selected_installed ran laws prior safe)

theorem strictActionSource {p check m session handle q out} (owner : p.batch = some handle)
    {a : BatchReadback p session handle q out (some (check,.strict))} (ran : Reached a)
    (laws : NU8LocalAction.Exchanges p check m)
    (prior : Fidelity (ActionLocal.meaning check p.localSapling m) q.before) :
    ReturnedSource (ActionLocal.meaning check p.localSapling m) out ∧ out.batch = [] := by
  obtain ⟨installed,empty⟩ := NU8LocalAction.audit_installed owner ran laws prior
  exact ⟨actionSource installed,empty⟩

/-- Exact ordinary acceptance result, including a rejected or blocked
replacement. The successful calls come from the worker equation. -/
theorem switched {m p past initial choice authority c keys inputs s t out recent live}
    {check : Retained.Checker IO}
    (ran : Retained.switchM check c keys inputs s = .ok out t)
    (prior : RetainedOpenings m p past initial choice authority c.active recent live)
    (rules : ∀ hit ∈ (LivePath.switch_trace ran).choose,
      ModernOpenRule m p past initial choice authority hit.ready) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority out.published.active next opened)) ∧
      (out.failure ≠ none → out.published.active = c.active ∧
        Nonempty (RetainedOpenings m p past initial choice authority out.published.active recent live)) :=
  acceptancePublication (LivePath.switch_trace ran).choose_spec prior rules

/-- Pending/resume failure does not alter the selected inventory. The same
rule also handles a healthy continuation of a previously refused command. -/
theorem resumed {m p past initial choice authority c pending session generation source s t out recent live}
    {check : Retained.Checker IO}
    (ran : Retained.resumeM check c pending session generation source s = .ok out t)
    (prior : RetainedOpenings m p past initial choice authority c.active recent live)
    (rules : ∀ hit ∈ (LivePath.resume_trace ran).choose,
      ModernOpenRule m p past initial choice authority hit.ready) :
    (∃ next opened, Nonempty (RetainedOpenings m p past initial choice authority out.published.active next opened)) ∧
      (out.failure ≠ none → out.published.active = c.active ∧
        Nonempty (RetainedOpenings m p past initial choice authority out.published.active recent live)) :=
  acceptancePublication (LivePath.resume_trace ran).choose_spec prior rules

end Zcash.Runtime.NU8MonetaryPublication
