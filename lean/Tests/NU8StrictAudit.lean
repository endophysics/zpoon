module

public import Zcash.Experimental.NU8.Acceptance.BatchAuditIO

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch

/-- The negative individual path uses a real strict receipt (the same
ordered receipt construction used by the owner), after another job has
already passed. The ordinary collector still has its entire answer. -/
example {build} {c : Economics.Candidate} {w : Work}
    {session realization limits scripts old recovery first before later jobs}
    {checked : Policy.PolicyChecked} {residual : Batch.Residual} {m : Member}
    {g : Group (Parallel.Plan.ofPrepared session realization limits c w.plan)}
    (site : m ∈ g.members) (falseIndividual : m.individual = false)
    (schedule : (Parallel.Plan.ofPrepared session realization limits c w.plan).shielded =
      first :: .modern g.modern :: jobs)
    (earlier : Batch.check 0 first
      (.individual before false : Batch.Reply (Parallel.Plan.ofPrepared session realization limits c w.plan)) = .ok ())
    (transparent : Transparent.check c.prepared build scripts old = .ok checked)
    (associated : MixedShielded.association (.modern g.modern)
      (.mk residual.derived (residual.proof :: (serialReceipts Member.individual g.members ++ [residual.binding]))) = true) :
    authorize build c w
      ⟨scripts,old,before :: .mk residual.derived
        (residual.proof :: (serialReceipts Member.individual g.members ++ [residual.binding])) :: later,recovery⟩ =
      .error (mixedError (.invalid g.occurrence)) := by
  let p := Parallel.Plan.ofPrepared session realization limits c w.plan
  let row : MixedShielded.Evidence := .mk residual.derived
    (residual.proof :: (serialReceipts Member.individual g.members ++ [residual.binding]))
  let original : Answers := ⟨scripts,old,before :: row :: later,recovery⟩
  have reached : m.receipt m.individual ∈ row.receipts :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem site))
  have negative : Batch.AuditRows p 1 (.modern g.modern :: jobs) (row :: later) (.error (.invalid g.occurrence)) := by
    simpa only [Group.occurrence, Parallel.Task.occurrence, g.modernAt, MixedShielded.Job.occurrence] using
      Batch.AuditRows.negative_of_receipt (p := p) (i := 1) (js := jobs) (es := later)
        associated true reached falseIndividual
  have rows : Batch.AuditRows p 0 p.shielded original.shielded (.error (.invalid g.occurrence)) := by
    change Batch.AuditRows p 0 p.shielded (before :: row :: later) (.error (.invalid g.occurrence))
    rw [show p.shielded = _ from schedule]
    exact .next earlier negative
  have matched : Batch.AuditCollection build p (.error (mixedError (.invalid g.occurrence))) (.ok original) :=
    .negative transparent rows
  exact matched.authorize_eq.symm

/-- When proof or Binding is negative, strict need not reach the
individual owner; the same original full row already rejects in serial. -/
example {p : Parallel.Plan} {g : Group p} {e : Batch.Residual} {spends js es}
    (admitted : Batch.eligible g = true) (residual : Batch.Residual.associated g e = true)
    (binding : e.binding.accepted = false)
    (ordinary : MixedShielded.association (.modern g.modern)
      (.mk e.derived (e.proof :: (spends ++ [e.binding]))) = true) :
    MixedShielded.scan (.modern g.modern :: js) (.mk e.derived (e.proof :: (spends ++ [e.binding])) :: es) =
      .error (.invalid g.occurrence) := by
  have reached : Batch.AuditRows p g.position (.modern g.modern :: js)
      (.mk e.derived (e.proof :: (spends ++ [e.binding])) :: es) (.error (.invalid g.occurrence)) :=
    .residualNegative rfl admitted residual (by simp [Batch.Residual.accepted,binding]) ordinary
  exact reached.scan_eq.symm

/-- A malformed or foreign row at the first differing slot cannot supply
an individual consensus rejection, even if it reports a negative bit. -/
example {p i j js e es} (foreign : MixedShielded.association j e = false) :
    ¬ Batch.AuditRows p i (j :: js) (e :: es) (.error (.invalid j.occurrence)) := by
  intro matched
  simpa [Except.bind,MixedShielded.scan,foreign] using matched.scan_eq

/-- Draw failure and an ordinary collector's successful return are not
matched completed verdicts, including when that return contains a negative. -/
example {build p r} : ¬ Batch.AuditCollection build p
    (.error (.operational "SpendAuth batch coefficient screening")) (.ok r) := by
  intro related
  cases related

/-- A consumer can compare two actual return transitions, not only pure
backends or synthetic collector success. -/
example {b serialBackend q past s o t u strict ordinary} (matched : Batch.AuditIO b serialBackend q past)
    (start : past s o) (audited : validateBatchM b q s = .ok strict t)
    (serial : validateM serialBackend q o = .ok ordinary u) :
    strict.map Ready.after = ordinary.map Ready.after :=
  Batch.validateIO_audit_serial matched start audited serial

#print axioms Zcash.Experimental.NU8.Acceptance.Batch.AuditRows.scan_eq
#print axioms Zcash.Experimental.NU8.Acceptance.Batch.AuditCollection.authorize_eq
#print axioms Zcash.Experimental.NU8.Acceptance.Batch.validate_audit_serial
#print axioms Zcash.Experimental.NU8.Acceptance.Batch.validateIO_audit_serial
