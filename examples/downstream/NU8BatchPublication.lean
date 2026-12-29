module

public import Zcash.Experimental.NU8.Selection.BatchPublication

public section
namespace Downstream.NU8BatchPublication
open Zcash.Experimental.NU8
open Acceptance Selection Parallel.SpendBatch

/-- The state in the source consequence is the state actually returned by
the observer-backed candidate validator. No individual batch replies are
required on a positive aggregate. -/
theorem acceptedState {m q b out} (truth : Batch.FaithfulIO m q b)
    (parent : Fidelity m q.before) (issued : Returned (validateBatchM b q) (.ok out))
    (outside : ¬ TranscriptBad out.batch) : Source m q out.after :=
  Batch.validateIO_sound truth parent issued outside

/-- Consume an actual checked selection, not an externally supplied work
score or child. The installed branch carries source and maximum work. -/
theorem retainedState {m v root} (x : BatchPublication v)
    (registry : Registry.Sound v (primitives m) root x.before)
    (current : Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v) (outside : ¬ TranscriptBad x.events) :
    ∃ t, Greatest (roster x.before) t ∧ Certified m root x.after.current.active.image := by
  obtain ⟨t,maximum,_,_,_,state,_⟩ := x.sound registry current laws outside
  exact ⟨t,maximum,state⟩

/-- Closed typed readback is a condition on an experiment containing actual
publication returns. Failed or losing candidates do not replenish its cap. -/
theorem retainedSessionBudget {m root v cap} (s : OwnedSession cap) (id : Nat)
    (rows : s.Coordinates → List TicketReadback) (outcomes : s.Coordinates → List (BatchPublication v))
    (history : ∀ path x, x ∈ outcomes path → Registry.Sound v (primitives m) root x.before ∧
      Valid v root x.before.current.session x.before.current.active)
    (laws : RefinesOutside m v)
    (live : ∀ path x, x ∈ outcomes path → ∃ replay, s.readback id path (rows path) = some replay ∧
      ∀ e ∈ x.entries, (rows path)[e.row.sequence]? = some e.row ∧
        replay.owner.issued.toList[e.row.sequence]? = some e.request)
    {δ μ : ℚ} (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (fun path => IncorrectPublication (outcomes path) (BatchPublication.Authorized m root)) ≤
      min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) :=
  batch_publication_error_le s id rows outcomes history laws live entropy transport coupling

end Downstream.NU8BatchPublication
