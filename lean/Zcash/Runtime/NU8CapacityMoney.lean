import Zcash.Runtime.NU8SelectedSource
import Zcash.Experimental.NU8.Monetary.PublicationSelection

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Monetary Parallel.SpendBatch

/-- Consume the exact adequate selector invocation, including the recorded
worker when that is the validator. Opening laws are for the reached
original offers, not a second validation or differently selected witness. -/
theorem selected_monetary {m p book key s} {v : Selection.Validators IO} {boundary : Boundary m p}
    (selected : At (Selection.publishM v book key) s (fun result _ => result.status = .published))
    (rules : SelectionLaws boundary v (publicationInputs book))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (safe : ∀ result t, Selection.publishM v book key s = .ok result t →
      ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    At (Selection.publishM v book key) s (fun result _ =>
      (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v book key result current out) ∧
      ∀ tip ∈ Selection.eligible book, Nonempty (SelectedReadback boundary book.current.session tip.path)) := by
  obtain ⟨result,t,ran,success⟩ := selected
  obtain ⟨_,replay,eligible⟩ := selectedPublication rules current contenders ran success (safe result t ran)
  exact ⟨result,t,ran,replay,eligible⟩

/-- An operational refusal before publication has the same selected monetary
path, even though its validation prefix and the external batch owner can
have advanced in the returned world. -/
theorem refused_money {m p book key s} {v : Selection.Validators IO} {boundary : Boundary m p}
    (stopped : At (Selection.publishM v book key) s (fun result _ => result.status ≠ .published))
    (current : SelectedSpine boundary book.current.session book.current.active) :
    At (Selection.publishM v book key) s (fun result _ =>
      Nonempty (SelectedSpine boundary book.current.session result.book.current.active)) := by
  obtain ⟨result,t,ran,refused⟩ := stopped
  exact ⟨result,t,ran,⟨(selectedRefusal ran refused).symm ▸ current⟩⟩

end Zcash.Runtime.NU8Capacity
