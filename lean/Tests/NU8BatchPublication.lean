module

public import Zcash.Experimental.NU8.Selection.BatchPublication

open Zcash.Experimental.NU8
open Acceptance Selection Parallel.SpendBatch

/-- Use the actual indexed acceptance return; no caller-side roster or
counterfactual receipt reconstruction is part of this consumer. -/
example {m q b out} (truth : Batch.Faithful m q b) (parent : Fidelity m q.before)
    (ok : validateBatchM b q = .ok out) (safe : ¬ TranscriptBad out.batch) :
    Source m q out.after :=
  Batch.validate_sound truth parent ok safe

example {m q b out} (truth : Batch.FaithfulIO m q b) (parent : Fidelity m q.before)
    (ok : Returned (validateBatchM b q) (.ok out)) (safe : ¬ TranscriptBad out.batch) :
    Source m q out.after :=
  Batch.validateIO_sound truth parent ok safe

/-- Retained source maximality and the installed state's independent
certificate travel together even when policy changed during replay. -/
example {m v root} (x : BatchPublication v)
    (registry : Registry.Sound v (primitives m) root x.before)
    (current : Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v) (safe : ¬ TranscriptBad x.events) :
    ∃ t, Greatest (roster x.before) t ∧ Certified m root x.after.current.active.image := by
  obtain ⟨t,maximum,_,_,_,state,_⟩ := x.sound registry current laws safe
  exact ⟨t,maximum,state⟩

#print axioms Zcash.Experimental.NU8.Acceptance.Batch.validate_audit_serial
#print axioms Zcash.Experimental.NU8.Acceptance.Batch.validate_sound
#print axioms Zcash.Experimental.NU8.Acceptance.Batch.validateIO_sound
#print axioms Zcash.Experimental.NU8.Selection.BatchPublication.sound
#print axioms Zcash.Experimental.NU8.Selection.publishIO_batch_source
#print axioms Zcash.Experimental.NU8.Selection.publishIO_batch_refused
#print axioms Zcash.Experimental.NU8.Selection.batch_publication_error_le
#print axioms Zcash.Experimental.NU8.Selection.batch_publication_lifetime_error_le
#print axioms Zcash.Experimental.NU8.Selection.adaptive_batch_publication_error_le
#print axioms Zcash.Experimental.NU8.Selection.adaptive_batch_publication_lifetime_error_le
