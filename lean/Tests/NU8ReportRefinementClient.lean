module

import Zcash.Runtime.NU8ReportRefinementTrace
import Zcash.Runtime.NU8ReportRefinementDemand
import all Init.System.IO
import all Init.System.ST

namespace Tests.NU8ReportRefinementClient
open Zcash.Runtime.NU8ReportRefinement

/-- An output client can use any two adequate fragment schedules (including
cuts inside escapes or UTF-8 bytes) without receiving two logical reports.
The forwarding action is the live producer, not a byte-string test encoder. -/
example {a b : Nat} (apos : 0 < a) (bpos : 0 < b)
    {ar : IO.Ref (PendingPayload a)} {br : IO.Ref (PendingPayload b)}
    {asink bsink : ByteArray → IO Unit}
    {av : World → PendingPayload a → ByteArray → Prop}
    {bv : World → PendingPayload b → ByteArray → Prop}
    (ah : FragmentService ar asink av) (bh : FragmentService br bsink bv)
    (ashort : ∀ s tail prior, av s tail prior → 0 < tail.val.size →
      ∃ t, asink tail.val s = .ok () t ∧ av t tail (prior ++ tail.val))
    (bshort : ∀ s tail prior, bv s tail prior → 0 < tail.val.size →
      ∃ t, bsink tail.val s = .ok () t ∧ bv t tail (prior ++ tail.val))
    (fragments : List ByteArray) {s t : World}
    (astart : av s ⟨ByteArray.empty, apos⟩ ByteArray.empty)
    (bstart : bv t ⟨ByteArray.empty, bpos⟩ ByteArray.empty) :
    ∃ aTail bTail u v logical,
      (rowsIO (forwardFragment apos ar asink) fragments >>= fun _ => flushTail ar asink) s = .ok () u ∧
      (rowsIO (forwardFragment bpos br bsink) fragments >>= fun _ => flushTail br bsink) t = .ok () v ∧
      av u aTail logical ∧ bv v bTail logical := by
  obtain ⟨aTail, u, arun, aview⟩ := forwardFragments_complete apos ah ashort fragments astart
  obtain ⟨bTail, v, brun, bview⟩ := forwardFragments_complete bpos bh bshort fragments bstart
  exact ⟨aTail,bTail,u,v,_,arun,brun,aview,bview⟩

/-- The spool can consume the whole optional budget on its first row and
still reserve the mandatory summary and comma for the next torn append. -/
example {first next : Zcash.Runtime.NU8Report.AttemptRecord} {budget firstSummary nextSummary : Nat}
    (firstBody : MeasuredDocumentBytes first.document budget)
    (mandatory : MeasuredMandatoryRows [first,next] [firstSummary,nextSummary]) :
    requiredAttemptSpoolBytes [budget] + (nextSummary + 1) ≤
      attemptSpoolReserve budget [firstSummary,nextSummary] := by
  exact attemptSpoolReserve_torn (previous := [budget]) (next := nextSummary) mandatory
    (.verbose (Nat.le_refl _) firstBody (.mandatory .nil)) (Nat.le_refl _)

end Tests.NU8ReportRefinementClient
