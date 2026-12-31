module

public import Zcash.Runtime.NU8WorkerCapacity
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8.Resources.RouteCapacity NU8Report NU8ReportRefinement
open Zcash.Runtime.NU8Capacity.Selection

/-- Funding the priced row covers its acknowledged prefix and leaves
space for its entire selected append, including the separator. -/
theorem spoolRowNeed_remaining {host : Vector} {cut : AttemptCut} {width : Nat}
    (funded : Covers host (spoolRowNeed cut width)) :
    attemptAppendReserve cut width ≤ host .attemptSpoolBytes - cut.acknowledgedBytes := by
  have bytes := funded .attemptSpoolBytes
  change cut.acknowledgedBytes + attemptAppendReserve cut width ≤ host .attemptSpoolBytes at bytes
  omega

/-- Disk availability concerns the row reached by the *actual* preparation
at its exact invocation cut. `priced` binds the externally priced extent
before a file append; `append`/`after` supply only reached effects and are
independent of the vector coverage theorem. The caller does not supply a
`Covers` proof for an arbitrary row. -/
structure SpoolSupply {α : Type} (live : World → Prop) (attempts : Attempts)
    (prepare : IO (α × AttemptRecord)) (initial : World) (cut : AttemptCut) (width diskBytes : Nat) : Prop where
  priced : ∀ result row u, prepare initial = .ok (result,row) u → live u →
    ∃ observed, readAttemptCut attempts u = .ok cut observed ∧
      MeasuredDocumentBytes (mandatoryAttemptDocument row) width
  append : ∀ result row u, prepare initial = .ok (result,row) u → live u →
    ∀ observed bytes, readAttemptCut attempts u = .ok cut observed →
      MeasuredDocumentBytes (mandatoryAttemptDocument row) bytes →
      attemptAppendReserve cut bytes ≤ diskBytes - cut.acknowledgedBytes →
      AttemptRecordAvailable attempts row u (attemptAppendReserve cut bytes)
  after : ∀ result row u t, prepare initial = .ok (result,row) u → live u →
    attempts.record row u = .ok true t → live t

/-- Build the spool premise consumed by the concrete modern validator. Its
`reserve` is derived from one priced row matched to the actual reached cut
and measured mandatory document, not a local capacity/success hypothesis.
All append effects still use the host's available disk at that same cut. -/
theorem SpoolSupply.modern {α : Type} {live : World → Prop} {attempts : Attempts}
    {prepare : IO (α × AttemptRecord)} {initial : World} {cut : AttemptCut} {width : Nat} {host : Vector}
    (supply : SpoolSupply live attempts prepare initial cut width (host .attemptSpoolBytes))
    (funded : Covers host (spoolRowNeed cut width)) :
    ModernSpool live attempts prepare initial host := by
  refine ⟨?_,?_,supply.after⟩
  · intro result row u reached healthy
    obtain ⟨observed,cutRead,measured⟩ := supply.priced result row u reached healthy
    exact ⟨cut,observed,width,cutRead,measured,funded⟩
  · intro result row u reached healthy actualCut observed bytes cutRead measured covered
    obtain ⟨pricedAt,exactCut,_⟩ := supply.priced result row u reached healthy
    rw [exactCut] at cutRead
    cases cutRead
    exact supply.append result row u reached healthy observed bytes exactCut measured
      (spoolRowNeed_remaining covered)

end Zcash.Runtime.NU8Capacity
