module

import Zcash.Runtime.NU8ParallelCost

namespace Tests.NU8ParallelClosure
open Zcash.Experimental.NU8 Acceptance Resources Zcash.Runtime
open Zcash.Pools.Transparent.Script
open NU8ParallelRefinement NU8ParallelIO NU8ParallelCost

/-- Public imports only. Neither an indexed result store nor a family
observation, cut, or independent cost witness is an argument. -/
example (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (r : Execution b other c p) :
    other c p = b.collect c p ∧ ∃ x cost, Entered r.toEnvironment r.afterLog x ∧
      reported x ≤ cost Collector.Unit.events ∧ Collector.Below cost (Collector.allowance c.prepared) ∧
      (NU8ParallelResults.measure x.bundles).output ≤ (MixedShielded.jobs p).length * (limits r.pool).outputBytes := by
  obtain ⟨eq,x,cost,debit⟩ := physical prim digest r
  exact ⟨eq,x,cost,debit.entered,debit.visible,debit.bounded,debit.replies⟩

example (calls : Calls b other q) (prior : Fidelity m q.before) (truth : Faithful m q b)
    (ok : validateM (m := Id) {b with collect := other} q = .ok out) :
    Source m q out.after := accepted calls prior truth ok

example (v : Replacement.Host m) (runs : History v other)
    (src : Replacement.Sources v s key parents) :
    (Replacement.execute v s key).1 = Selection.publishM (validators v other) s key :=
  (replacement v other (fun session scope => run_view (runs session scope)) src).1

#check NU8ParallelDispatch.Executed.summarize
#check NU8ParallelDispatch.Mutation.omitted_rejected
#check NU8ParallelPool.run_with_ledger
#check NU8ParallelResults.from_dispatch
#check NU8ParallelResults.Completed.physical
#check NU8ParallelResults.Completed.serial_prefix
#check NU8ParallelResults.entry_marked
#check NU8ParallelSerial.serial
#check NU8ParallelScriptIO.collect
#check NU8ParallelWireIO.reference
#check NU8ParallelWireIO.scheduled
#check NU8ParallelWireIO.response_bound
#check NU8ParallelRecoveryIO.reference
#check NU8ParallelRecoveryIO.scheduled
#check NU8ParallelVisits.issue
#check NU8ParallelVisits.pq
#check schedule_execution
#check captured
#check reconstruction
#check run_view
#check accepted
#check physical
#check attempt
#check record_erases
#check failing_edge
#check private_prefix
#print NU8ParallelPool.Handles
#print NU8ParallelSerial.Fixed
#print NU8ParallelScriptIO.Native
#print NU8ParallelWireIO.Transport
#print NU8ParallelRecoveryIO.Native
#print Run
#print Environment
#print Execution
#print Accounted
#print axioms reconstruction
#print axioms physical
#print axioms accepted
#print axioms private_prefix
#print axioms NU8ParallelDispatch.Mutation.omitted_rejected
end Tests.NU8ParallelClosure
