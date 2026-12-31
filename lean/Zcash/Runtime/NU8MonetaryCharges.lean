module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8MonetaryPublication
public import Zcash.Runtime.NU8PublicationExperiment

public section

namespace Zcash.Runtime.NU8MonetaryPublication

open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication

/-- The selected replay uses the same invocation as the charged execution.
The successful result and every eligible competing branch retain their own
monetary facts. Charges are read from *all* reached calls, not just those
whose source rows occur in the published amount equation. -/
theorem chargedSelection {d m root p book xs u s t vs key result}
    {owner : OwnedSession cap} {path : owner.Coordinates} {boundary : Boundary m p}
    (prior : Execution d m root (.selection book) xs u s vs)
    (invocation : Invocation) (frame : Invocation.TraceFrame d invocation book)
    (ran : Selection.publishM (invocation.validators d book) book key s = .ok result t)
    (laws : ∀ call a w
      (hit : Selection.LiveBook.PublishCall (invocation.validators d book) book key s t call a w),
      invocation.Laws d m book call a w hit.returns)
    (money : SelectionLaws boundary (invocation.validators d book))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (success : result.status = .published)
    (closed : Closed d path) (frames : VisitFrames (vs ++ publishVisits d invocation book key s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last))
    (safe : ¬ TranscriptBad (Publication.events (.selection book key result))) :
    Selection.LiveBook.Authorized m root book key result ∧
    (∃ live, ImageAccounting boundary result.book.current.active.image live) ∧
    (∀ tip ∈ Selection.eligible book, ∃ live, ImageAccounting boundary tip.path.image live) ∧
    ∃ cs, VisitCharges d (vs ++ publishVisits d invocation book key s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨_,selected,eligible⟩ := selectedPublication money current contenders ran success safe
  exact ⟨prior.authorized invocation frame ran laws success safe,selected,eligible,
    (prior.publish invocation frame ran laws).charges closed frames remaining⟩

/-- Cancelled/rejected work can leave the monetary spine unchanged and still
consume real owner tickets. The same closed owner accounts for retries;
starting a different branch or crossing NU8 does not reset its coordinates. -/
theorem chargedRefusal {d m root p past initial choice authority c xs u s t vs keys inputs out recent live}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (prior : Execution d m root (.acceptance c) xs u s vs) (log : IO.Ref (Array Lean.Json))
    (ran : Retained.switchM (d.check log) c keys inputs s = .ok out t)
    (refused : out.failure ≠ none)
    (incumbent : RetainedOpenings m p past initial choice authority c.active recent live)
    (closed : Closed d path) (frames : VisitFrames (vs ++ switchVisits d log c keys inputs s))
    (remaining : (d.lock.state t).Continues (d.lock.state d.last)) :
    Nonempty (RetainedOpenings m p past initial choice authority out.published.active recent live) ∧
    ∃ cs, VisitCharges d (vs ++ switchVisits d log c keys inputs s) cs ∧
      (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ charge ∈ cs, ∃ entry : OwnedEntry, path.entries[charge.ticket.sequence]? = some entry ∧
        entry.request = charge.request := by
  obtain ⟨seen,trace⟩ := LivePath.switch_trace ran
  have same := trace.refusal refused
  obtain ⟨_,execution⟩ := prior.refusedSwitch log ran refused
  exact ⟨⟨same.symm ▸ incumbent⟩,execution.charges closed frames remaining⟩

end Zcash.Runtime.NU8MonetaryPublication
