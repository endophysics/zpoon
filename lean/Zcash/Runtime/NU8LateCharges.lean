module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8FailedCharges
public import Zcash.Runtime.NU8LateChargesWire

public section
namespace Zcash.Runtime.NU8BatchPublication
open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch Selection
open NU8BatchOwner (Charge ReachedCharges)

/-- A known reached failed slot remains an exact slice of the real wire
charges and embeds into the same owner's closed lifetime. The conclusion
is independent of whether the rest of the candidate could have published. -/
theorem Closed.checked_wire_debits {d : Deployment} {owner : OwnedSession cap} {path : owner.Coordinates}
    (closed : Closed d path) {site : WorkerSite action record} (frame : ScopedFailureFrame d site)
    (w : FailedWireCall d) (selected : w.route = some (check,mode))
    (entered : site.Enters d w.operationKind w.action w.start)
    {calls : List (NU8BatchWire.ReachedOwnerCall d.handle w.token)}
    (wire : NU8BatchWire.LocalRunTrace d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config w.route) (workerResidual d w.config w.route) (w.config.saplingGate d.providers w.plan)
      check (workerActionObserver w.config) w.start w.finish w.result calls)
    {call : NU8BatchWire.CheckedOwnerCall d.handle w.token} (seen : .inr call ∈ calls)
    (later : (d.lock.state w.finish).Continues (d.lock.state d.last)) :
    ∃ (cs before own after : List Charge),
      w.Charges cs ∧ cs = before ++ own ++ after ∧ ReachedCharges d.handle w.token call.group call.atWorld own ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs ∧
      ∀ c ∈ own, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs,charged,holds⟩ := w.local_trace_charges frame selected entered wire
  obtain ⟨before,own,after,rfl,reached⟩ := charged.checked_slice seen
  refine ⟨_,before,own,after,.localAction selected wire charged,rfl,reached,holds,?_⟩
  intro c mem
  exact closed.charged later (holds.issued c (List.mem_append_left _ (List.mem_append_right _ mem))).2

/-- Even after a strict local child, the source-soundness exclusion for
a selection publication must still cover its retained conditional parent
and every eligible contender from the original book. -/
theorem Reached.audit_keeps_publication_entries {p session h} {parent : Selection.Image} {generation source out check}
    {a : BatchReadback p session h (scope parent.phase.view generation source) out (some (check,.strict))}
    (r : Reached a) {book : Book} {published : Result}
    (image : published.book.current.active.image = Selection.extend parent generation source out) :
    LiveBook.entries book published = parent.batchEntries ++ (eligible book).flatMap (·.path.image.batchEntries) := by
  rw [LiveBook.entries,image,r.audit_keeps_ancestor]

end Zcash.Runtime.NU8BatchPublication
