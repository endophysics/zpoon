module

import Zcash.Runtime.NU8StrictVerdicts

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime NU8StrictCollector NU8StrictVerdicts NU8BatchWire

/-- Compare the strict invocation while a second invocation of the very same
configured collector and plan has a reached conditional-positive owner call.
Only the first invocation supplies the strict owner premise. -/
theorem compare_with_conditional_retry {p h} {config : BatchCollector p h}
    {plan log s o t u retryStart audited serial}
    (bounded : p.workers = none) (off : p.localRedJubjub = false) (nativeSapling : p.localSapling = none)
    (auditRun : config.run plan s = .ok audited t)
    (serialRun : ordinary p plan.owner.session log plan.owner.candidate plan.mixed o = .ok serial u)
    (here : ActiveBatch config plan s)
    (hereStrict : StrictCalls h here.live here.limits p.shielded here.trace config.full config.residual here.wireAt
      (config.saplingGate plan))
    (retry : ActiveBatch config plan retryStart) {calls}
    (retryTrace : RunTrace h retry.live retry.limits p.shielded retry.trace config.full config.residual
      (config.saplingGate plan) retry.wireAt retry.wireDone retry.wireResult calls)
    (call : OwnerCall h retry.live) (member : call ∈ calls) {cert}
    (conditional : call.result = .ok (.inr cert))
    (scripts : ∀ (a : ScriptsAt p plan.owner.session plan.owner.candidate (config.run plan) s)
      (b : ScriptsAt p plan.owner.session plan.owner.candidate
        (ordinary p plan.owner.session log plan.owner.candidate plan.mixed) o),
      a.reply.answers = b.reply.answers ∧ a.reply.old = b.reply.old)
    (shielded : ∀ (active : ActiveBatch config plan s)
      (native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o)
      (packets : NativePackets native), Exchanges active packets)
    (source : ∀ (native : NativeShielded p plan.owner.session log plan.owner.candidate plan.mixed o)
      es rows, native.answer = .ok (es,rows) → ∀ j ∈ plan.shielded,
        ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (recovery : ∀ (a : RecoveryAt p plan.owner.candidate.job (config.run plan) s)
      (b : RecoveryAt p plan.owner.candidate.job (ordinary p plan.owner.session log plan.owner.candidate plan.mixed) o),
      a.answer = b.answer ∨
      (∃ f, a.answer = .error f ∧ Refusal f) ∨ (∃ f, b.answer = .error f ∧ Refusal f)) :
    CollectionVerdict p.scripts.pq.identity plan audited serial ∧ retryStart ≠ s := by
  have modeHere (a : ActiveBatch config plan s) :
      StrictCalls h a.live a.limits p.shielded a.trace config.full config.residual a.wireAt (config.saplingGate plan) := by
    rw [← here.unique a]
    exact hereStrict
  refine ⟨native_collectors bounded off nativeSapling auditRun serialRun ⟨scripts,modeHere,shielded,source,recovery⟩,?_⟩
  intro same
  subst retryStart
  have strict := modeHere retry _ _ _ retryTrace call member
  have ran := call.returned
  rw [conditional] at ran
  have impossible := NU8BatchOwner.run_strict_receipts strict ran
  cases impossible

#print axioms compare_with_conditional_retry
#print axioms NU8StrictCollector.ActiveBatch.unique
#print axioms NU8StrictCollector.NativeShielded.unique
#print axioms NU8StrictCollector.RecoveryAt.unique
