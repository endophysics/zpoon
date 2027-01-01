module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8PublicationExperiment
import Zcash.Runtime.NU8LateCharges

open Zcash.Experimental.NU8
open Acceptance Selection Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8BatchPublication

private def LocalHeaderValid (request : Header.Request) : Prop :=
  (ProtocolEquihash.evaluate request).reply request = .result request true

private theorem localHeaderLaw (command : Array String) (deadline : IO.Ref Nat) :
    HeaderLaw LocalHeaderValid .lean command deadline := by
  intro session log request returned
  obtain ⟨s,t,ran⟩ := returned
  change ProtocolEquihash.exchange (NU8Acceptance.observeEquihash session log) request none s =
    .ok (.result request true) t at ran
  unfold ProtocolEquihash.exchange at ran
  obtain ⟨⟨⟩,_,_,reply⟩ := returned_bind ran
  exact (EST.Out.ok.inj reply).1

/-- Selecting the local header checker admits a specific validity predicate
that rejects malformed headers. No law is required for another backend
with the same final result, or even for another header implementation. -/
example {m : Meaning} {p : NU8Acceptance.Providers} {session traces h q out}
    (mode : p.headerMode = .lean) (sha : m.sha = Digest.sha)
    (header : m.equihash = LocalHeaderValid)
    (ok : Returned (batchAttempt p session traces h q) (.ok out))
    (prior : Fidelity m q.before) (safe : ¬ TranscriptBad out.batch)
    (observations : ∀ (a : BatchReadback p session h q out) (r : Reached a),
      Batch.Boundary m p.scripts.pq.identity _ r.answers)
    (trees : ∀ (a : BatchReadback p session h q out) (r : Reached a),
      ShieldedState.Trees.construct m.pedersen m.sinsemilla r.work.effects.inputs = .ok r.trees) :
    Source m q out.after ∧ ¬ m.equihash ⟨0,ByteArray.empty,0,0⟩ := by
  refine ⟨batch_worker_sound prior ok (fun a r => ⟨sha,?_,observations a r,trees a r⟩) safe,?_⟩
  · rw [mode,header]
    exact localHeaderLaw p.headerCommand p.headerDeadline
  · rw [header]
    intro invalid
    cases invalid

/-- Branch source preservation uses the worker's actual split, with an
individual meaning premise for ordinary returns only. -/
example {m p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out))
    (ordinary : Returned (ordinaryAttempt p session traces q) (.ok out) → Preserves m q out.after)
    (batch : ∀ h, p.batch = some h →
      ∀ (a : BatchReadback p session h q out) (r : Reached a), Semantics m r)
    (safe : ¬ TranscriptBad out.batch) : Preserves m q out.after :=
  worker_source ok ordinary batch safe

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

/-- Auditing a new child does not empty the experiment while its paid
conditional ancestor or an eligible retained competitor still contributes. -/
example {p session h} {parent : Selection.Image} {generation source out check}
    {a : BatchReadback p session h (scope parent.phase.view generation source) out (some (check,.strict))}
    (r : Reached a) {book : Book} {published : Result}
    (image : published.book.current.active.image = Selection.extend parent generation source out)
    (entry : OwnedEntry)
    (prior : entry ∈ parent.batchEntries ∨ ∃ tip ∈ eligible book, entry ∈ tip.path.image.batchEntries) :
    entry ∈ LiveBook.entries book published := by
  rw [r.audit_keeps_publication_entries image]
  exact List.mem_append.mpr (prior.imp id List.mem_flatMap.mpr)

#print axioms Zcash.Runtime.NU8BatchPublication.batch_returned
#print axioms Zcash.Runtime.NU8BatchPublication.BatchReadback.owner_claim
#print axioms Zcash.Runtime.NU8BatchPublication.Reached.wire
#print axioms Zcash.Runtime.NU8BatchPublication.Reached.owner_entries
#print axioms Zcash.Runtime.NU8BatchPublication.Reached.step
#print axioms Zcash.Runtime.NU8BatchPublication.worker_readback_at
#print axioms Zcash.Runtime.NU8BatchPublication.batch_worker_sound
#print axioms Zcash.Runtime.NU8BatchPublication.worker_readback
#print axioms Zcash.Runtime.NU8BatchPublication.worker_source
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
#print axioms Zcash.Runtime.NU8BatchPublication.entered_exists
#print axioms Zcash.Runtime.NU8BatchPublication.Closed.charged
#print axioms Zcash.Runtime.NU8BatchPublication.Framed.paid
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.sound
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.greatest
#print axioms Zcash.Runtime.NU8BatchPublication.worker_error_le
#print axioms Zcash.Runtime.NU8BatchPublication.worker_lifetime_error_le
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.accepted
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.authorized
#print axioms Zcash.Runtime.NU8BatchOwner.LockModel.run_charges
#print axioms Zcash.Runtime.NU8BatchPublication.Closed.worker_failure_charges
#print axioms Zcash.Runtime.NU8BatchPublication.Invocation.modern
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.incorrect
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.timeline
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.charges
#print axioms Zcash.Runtime.NU8BatchPublication.Execution.refusedSwitch
#print axioms Zcash.Runtime.NU8BatchPublication.Closed.retry_charges
