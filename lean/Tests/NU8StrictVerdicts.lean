module

public import Zcash.Runtime.NU8StrictVerdicts

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime NU8StrictVerdicts NU8StrictCollector

/-- A client compares actual selected collector transitions. Its inputs are
primitive correspondence and the entered validation worlds, not `AuditRows`
or a premise deciding whether the candidate is valid. -/
example {p h} {config : BatchCollector p h} {plan s t o u log observe audit serial}
    (bounded : p.workers = none)
    (strictRun : config.run plan s = .ok audit t)
    (ordinaryRun : localOrdinary p plan.owner.session log observe plan.owner.candidate plan.mixed o = .ok serial u)
    (providers : PrimitiveComparisons p h plan) :
    CollectionVerdict p.scripts.pq.identity plan audit serial :=
  local_collectors bounded strictRun ordinaryRun providers

/-- Both actual validators return a ticket; compare everything installed, not
just the tip, root, or acceptance bit. The same client works for the native
mode and the RedPallas gate used with either local tree realization. -/
example {config : NU8BatchPublication.Configuration} {p h session mode log normal q past s o t u a b}
    (bounded : p.workers = none)
    (collector : normal.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (config.backend p session h).ordinary normal q past)
    (providers : PreparedPrimitives (config.backend p session h) p h q)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (strictRun : validateBatchM (config.backend p session h) q s = .ok (.ok a) t)
    (ordinaryRun : validateM normal q o = .ok (.ok b) u) : a.after = b.after :=
  (validateIO_strict_serial bounded collector shared providers frame start strictRun ordinaryRun).state_eq

/-- The state consequence of actual worker success needs no bad-event
exclusion when every reached owner start selected strict mode. -/
example {m p session traces h q out}
    (ran : Returned (NU8BatchPublication.batchAttempt p session traces h q) (.ok out))
    (strict : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a)
      (wire : NU8BatchPublication.WireReached p h a.configuration _ r.answers.shielded),
        StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt)
    (meaning : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a), NU8BatchPublication.Semantics m r)
    (prior : Fidelity m q.before) : Source m q out.after :=
  strict_worker_source ran strict meaning prior

-- The live local rejection and the wire's negative receipt are the same
-- consensus verdict. Disagreement and sampling remain different errors.
example : verdict (.rejected "RedPallas signature") = verdict (.rejected "shielded authorization") ∧
    verdict (.provider "RedPallas disagreement") ≠ verdict (.rejected "shielded authorization") ∧
    verdict (.operational "SpendAuth batch coefficient screening") ≠
      verdict (.operational "SpendAuth strict audit quota") := by decide

#print axioms Zcash.Runtime.NU8BatchWire.wire_returned
#print axioms Zcash.Runtime.NU8BatchOwner.run_strict_receipts
#print axioms Zcash.Runtime.NU8StrictVerdicts.validateIO_strict_serial
#print axioms Zcash.Runtime.NU8StrictVerdicts.strict_worker_source
