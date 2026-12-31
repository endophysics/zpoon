module

public import Zcash.Experimental.NU8.Resources.RouteCapacity
import all Zcash.Experimental.NU8.Resources.Replacement

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Zcash.Experimental.NU8 Resources Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection

/-- The non-validator part of `Replacement.ceiling`, charged even on an
empty suffix. The source itinerary already owns every validator debit. -/
def publicationAdmin (book : Book) (tip : Tip) : Vector
  | .work axis =>
    let key := ticket book tip
    Replacement.administrative book (Nomination.budget book)
      (key.root.length + key.active.length + key.selected.length)
      book.current.active.frames.length ((replacement book.current.active tip.path).length + 1) axis
  | _ => 0

/-- Command, retained storage, replay geometry, edge work and controller
work precede the report negotiated at the immutable selected snapshot. -/
def publicationNeed (line : String) (book : Book) (tip : Tip) (edgeDemand : Vector) : Vector :=
  schedule [schedule [selectionStorage book,selectionReplay book tip,edgeDemand],
    commandNeed [line],publicationAdmin book tip]

theorem publication_command_covered {line book tip edgeDemand host}
    (cover : Covers host (publicationNeed line book tip edgeDemand)) :
    line.utf8ByteSize + 1 ≤ host .inputFrameBytes := by
  have room : Covers host (commandNeed [line]) := cover.trans (schedule_member (by simp))
  exact (command_frame (frames := [line]) (by simp)).trans (room .inputFrameBytes)

/-- Actual nomination, checked ticket, visited handles and reached cleanup.
The last charge is present for every successful or refused nomination. -/
def administrationAt (book : Book) (tip : Tip) (progress : Nat) : Attempt.Cost :=
  let key := ticket book tip
  let active := book.current.active
  Replacement.administrative book (Nomination.run book).2 (Replacement.ticketReads key key)
    (Replacement.unwind book.current active (handles active tip.path)).2 (progress + 1)

theorem publication_admin_covered {line book tip demand host progress}
    (cover : Covers host (publicationNeed line book tip demand))
    (reached : progress ≤ (replacement book.current.active tip.path).length) (axis : Attempt.UnitOfWork) :
    administrationAt book tip progress axis + demand (.work axis) ≤ host (.work axis) := by
  let key := ticket book tip
  have reads := Nat.add_le_add (Nat.add_le_add (WalkCompare.compare_bounds key.root key.root).2.2.1
    (WalkCompare.compare_bounds key.active key.active).2.2.1)
    (WalkCompare.compare_bounds key.selected key.selected).2.2.1
  have visits := (Replacement.unwind_sound book.current book.current.active
    (handles book.current.active tip.path)).2.trans (SelectionCost.geometry book.current.active tip.path).1
  have admin : administrationAt book tip progress axis ≤ publicationAdmin book tip (.work axis) :=
    Replacement.admin_le (Nomination.sound book).2 reads visits (Nat.add_le_add_right reached 1) axis
  apply Nat.le_trans _ (cover (.work axis))
  simp only [publicationNeed,schedule,serial,Axis.peak,Bool.false_eq_true,↓reduceIte]
  omega

/-- Connect the same vector to the existing measured replacement semantics.
Only the validators' source prices are taken from the edge itinerary. -/
theorem publication_work_covered {m} {v : Replacement.Host m} {line book tip demand host parents}
    (winner : nominate book = .ok tip)
    (source : Replacement.Sources v book (ticket book tip) parents)
    (edges : ∀ axis, Replacement.budget v (replacement book.current.active tip.path) parents axis ≤
      demand (.work axis))
    (cover : Covers host (publicationNeed line book tip demand)) (axis : Attempt.UnitOfWork) :
    (Replacement.execute v book (ticket book tip)).2 axis ≤ host (.work axis) := by
  have selected : Replacement.selected book (ticket book tip) = some tip := by
    simp [Replacement.selected,winner]
  apply Nat.le_trans (Replacement.bound source axis)
  simp only [Replacement.ceiling,selected,Attempt.add]
  have edge := edges axis
  apply Nat.le_trans _ (cover (.work axis))
  simp only [publicationNeed,schedule,serial,Axis.peak,Bool.false_eq_true,↓reduceIte,publicationAdmin]
  omega

end Zcash.Runtime.NU8Capacity.Selection
