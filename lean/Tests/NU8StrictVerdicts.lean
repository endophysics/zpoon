module

public import Zcash.Runtime.NU8StrictVerdicts
import Zcash.Runtime.NU8RedPallas
import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime NU8StrictVerdicts NU8StrictCollector

/-- A client compares actual selected collector transitions. Its inputs are
primitive correspondence and the entered validation worlds, not `AuditRows`
or a premise deciding whether the candidate is valid. -/
example {p h} {config : BatchCollector p h} {plan s t o u log observe audit serial}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (strictRun : config.run plan s = .ok audit t)
    (ordinaryRun : localOrdinary p plan.owner.session log observe plan.owner.candidate plan.mixed o = .ok serial u)
    (providers : PrimitiveComparisons config plan log s o) :
    CollectionVerdict p.scripts.pq.identity plan audit serial :=
  local_collectors bounded scripts nativeSapling strictRun ordinaryRun providers

/-- Both actual validators return a ticket; compare everything installed, not
just the tip, root, or acceptance bit. The same client works for the native
mode and the RedPallas gate used with either local tree realization. -/
example {config : NU8BatchPublication.Configuration} {p h session mode log normal q past s o t u a b}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (collector : normal.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (config.backend p session h).ordinary normal q past)
    (providers : PreparedPrimitives config p h session mode log normal q past s o)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (strictRun : validateBatchM (config.backend p session h) q s = .ok (.ok a) t)
    (ordinaryRun : validateM normal q o = .ok (.ok b) u) : a.after = b.after :=
  (validateIO_strict_serial bounded scripts nativeSapling collector shared providers frame start strictRun ordinaryRun).state_eq

private theorem negatives {config : NU8BatchPublication.Configuration} {p h session mode log normal q past s o t u}
    {serialReason auditReason}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (collector : normal.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (config.backend p session h).ordinary normal q past)
    (providers : PreparedPrimitives config p h session mode log normal q past s o)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o) :
    (∀ b, validateBatchM (config.backend p session h) q s = .ok (.error (.rejected auditReason)) t →
      validateM normal q o = .ok (.ok b) u → False) ∧
    (∀ a, validateBatchM (config.backend p session h) q s = .ok (.ok a) t →
      validateM normal q o = .ok (.error (.rejected serialReason)) u → False) :=
  ⟨fun _ a b => (validateIO_strict_serial bounded scripts nativeSapling collector shared providers frame start a b).audit_rejected_not_success,
   fun _ a b => (validateIO_strict_serial bounded scripts nativeSapling collector shared providers frame start a b).ordinary_rejected_not_success⟩

-- Use the configured native collector, not an unconstrained equality of verdicts.
example {config : NU8BatchPublication.Configuration} {p h session q past s o t u auditOrdinal}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (shared : SharedIO (config.backend p session h).ordinary (config.backend p session h).ordinary q past)
    (providers : PreparedPrimitives config p h session .native config.log (config.backend p session h).ordinary q past s o)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect .native p session config.log) past)
    (start : past s o) :
    let b := config.backend p session h
    (∀ out, validateBatchM b q s = .ok (.error (.rejected (.shieldedAuthorization auditOrdinal))) t →
      validateM b.ordinary q o = .ok (.ok out) u → False) ∧
    (∀ out, validateBatchM b q s = .ok (.ok out) t →
      validateM b.ordinary q o = .ok (.error (.rejected .shieldedInput)) u → False) :=
  negatives bounded scripts nativeSapling (native_configured_collect bounded scripts nativeSapling) shared providers frame start

-- The RedPallas gate can reject under its own diagnostic; that is not a
-- provider disagreement and cannot be paired with strict success.
example {config : NU8BatchPublication.Configuration} {p h session q past s o t u ref auditOrdinal serialOrdinal}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (shared : SharedIO (config.backend p session h).ordinary
      (NU8RedPallas.observed ref (config.backend p session h).ordinary) q past)
    (providers : PreparedPrimitives config p h session (.localPallas (NU8RedPallas.observe ref)) config.log
      (NU8RedPallas.observed ref (config.backend p session h).ordinary) q past s o)
    (frame : CollectorFrame (config.backend p session h)
      (OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log) past)
    (start : past s o) :
    let b := config.backend p session h
    let serial := NU8RedPallas.observed ref b.ordinary
    (∀ out, validateBatchM b q s = .ok (.error (.rejected (.shieldedAuthorization auditOrdinal))) t →
      validateM serial q o = .ok (.ok out) u → False) ∧
    (∀ out, validateBatchM b q s = .ok (.ok out) t →
      validateM serial q o = .ok (.error (.rejected (.comparedRedPallas serialOrdinal))) u → False) :=
  negatives bounded scripts nativeSapling (redpallas_configured_collect bounded scripts nativeSapling) shared providers frame start

-- Selecting local Sinsemilla changes the tree engine, not the reached
-- RedPallas authorization comparison or its semantic refusal boundary.
example {config : NU8BatchPublication.Configuration} {p h session q past s o t u ref observe auditOrdinal serialOrdinal}
    (bounded : p.workers = none) (scripts : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (shared : SharedIO (config.backend p session h).ordinary
      (ProtocolSinsemilla.backend (config.backend p session h).ordinary observe (NU8RedPallas.observe ref)) q past)
    (providers : PreparedPrimitives config p h session (.localPallas (NU8RedPallas.observe ref)) config.log
      (ProtocolSinsemilla.backend (config.backend p session h).ordinary observe (NU8RedPallas.observe ref)) q past s o)
    (frame : CollectorFrame (config.backend p session h)
      (OrdinaryMode.collect (.localPallas (NU8RedPallas.observe ref)) p session config.log) past)
    (start : past s o) :
    let b := config.backend p session h
    let serial := ProtocolSinsemilla.backend b.ordinary observe (NU8RedPallas.observe ref)
    (∀ out, validateBatchM b q s = .ok (.error (.rejected (.shieldedAuthorization auditOrdinal))) t →
      validateM serial q o = .ok (.ok out) u → False) ∧
    (∀ out, validateBatchM b q s = .ok (.ok out) t →
      validateM serial q o = .ok (.error (.rejected (.comparedRedPallas serialOrdinal))) u → False) :=
  negatives bounded scripts nativeSapling (sinsemilla_configured_collect bounded scripts nativeSapling) shared providers frame start

/-- The state consequence of actual worker success needs no bad-event
exclusion when every reached owner start selected strict mode. -/
example {m p session traces h q out}
    (ran : Returned (NU8BatchPublication.batchAttempt p session traces h q) (.ok out))
    (strict : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a)
      (wire : NU8BatchPublication.WireReached p h a.configuration _ r.answers.shielded),
        StrictCalls h wire.live wire.limits p.shielded wire.trace wire.full wire.residual wire.wireAt
          wire.saplingGate)
    (meaning : ∀ (a : NU8BatchPublication.BatchReadback p session h q out)
      (r : NU8BatchPublication.Reached a), NU8BatchPublication.Semantics m r)
    (prior : Fidelity m q.before) : Source m q out.after :=
  strict_worker_source ran strict meaning prior

-- The live local rejection and the wire's negative receipt are the same
-- consensus verdict. Disagreement and sampling remain different errors.
example : verdict (.rejected (.comparedRedPallas 0)) = verdict (.rejected (.shieldedAuthorization 0)) ∧
    verdict (.provider "RedPallas disagreement") ≠ verdict (.rejected (.shieldedAuthorization 0)) ∧
    verdict (.operational "SpendAuth batch coefficient screening") ≠
      verdict (.quota ⟨.spendAuthStrictAudit, some 3, some 2, none⟩) := by decide

#print axioms Zcash.Runtime.NU8BatchWire.wire_returned
#print axioms Zcash.Runtime.NU8BatchOwner.run_strict_receipts
#print axioms Zcash.Runtime.NU8StrictVerdicts.validateIO_strict_serial
#print axioms Zcash.Runtime.NU8StrictVerdicts.ValidationVerdict.audit_rejected_not_success
#print axioms Zcash.Runtime.NU8StrictVerdicts.ValidationVerdict.ordinary_rejected_not_success
#print axioms Zcash.Runtime.NU8StrictVerdicts.strict_worker_source
