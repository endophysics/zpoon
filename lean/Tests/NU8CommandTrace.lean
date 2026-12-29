module

import all Init.System.IO
import all Init.System.ST
import Zcash.Runtime.NU8CommandTrace

open Lean Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.NU8BatchPublication

/-- A successful speculative prefix followed by an operational refusal is
not published, but both timed selected calls are present in order. A third
input is pending and must never appear in the trace. `first` and `second`
are timed returns of the production worker, not a substituted checker. -/
example (d : Deployment) (log : IO.Ref (Array Json)) (c : Retained.Controller)
    (a b pending : Retained.Input) (s u t : World)
    (ok : Ready (scope c.active.state.view c.generation a))
    (first : selectedAttempt d.providers d.handle.session log _ s = .ok (.ok ok) u)
    (second : selectedAttempt d.providers d.handle.session log
      (scope (RetainedCore.install (c := c) ok).active.state.view
        (RetainedCore.install (c := c) ok).generation b) u =
        .ok (.error (.operational "late funding refusal")) t) :
    Retained.switchM (selectedAttempt d.providers d.handle.session log) c [] [a,b,pending] s =
      .ok ⟨{c with generation := c.generation + 2},some (.operational "late funding refusal"),1⟩ t ∧
    switchVisits d log c [] [a,b,pending] s =
      [⟨d.handle.session,log,_,s,u,.ok ok,first⟩,
       ⟨d.handle.session,log,_,u,t,.error (.operational "late funding refusal"),second⟩] ∧
    Timeline d s t (switchVisits d log c [] [a,b,pending] s) := by
  let check := selectedAttempt d.providers d.handle.session log
  have rebuilt : RetainedCore.rebuildM check c 0 [a,b,pending] s =
      .ok (.error ⟨.operational "late funding refusal",1,c.generation + 1⟩) t := by
    change EST.bind (selectedAttempt d.providers d.handle.session log _) _ s = _
    simp only [EST.bind,first]
    change EST.bind (selectedAttempt d.providers d.handle.session log _) _ u = _
    simp only [EST.bind]
    rw [second]
    rfl
  have actual : Retained.switchM check c [] [a,b,pending] s =
      .ok ⟨{c with generation := c.generation + 2},some (.operational "late funding refusal"),1⟩ t := by
    change EST.bind (RetainedCore.rebuildM check c 0 [a,b,pending]) _ s = _
    simp only [EST.bind]
    erw [rebuilt]
    rfl
  refine ⟨actual,?_,switch_timeline d actual⟩
  rw [switch_visits_next d (base := c.active) rfl first,
    switch_visits_stop d (base := (RetainedCore.install (c := c) ok).active) rfl second]

#print axioms Zcash.Runtime.NU8BatchPublication.switch_timeline
#print axioms Zcash.Runtime.NU8BatchPublication.resume_timeline
#print axioms Zcash.Runtime.NU8BatchPublication.complete_timeline
#print axioms Zcash.Runtime.NU8BatchPublication.publish_timeline
