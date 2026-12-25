module

public import Zcash.Chain.Historical.BranchSpec

@[expose] public section

namespace Zcash.Chain.Historical.Witness.Observer

open Zcash.Validation.Historical.CheckedHistory (AcceptedOccurrence)

/-- The selected snapshot independently reconstructed from genesis and the
chronological positive-height occurrences. No cached checkpoints are used. -/
def reconstruct {α : Type} (seed : α) (push : α → AcceptedOccurrence → Option α)
    (occurrences : List AcceptedOccurrence) : Option α :=
  occurrences.foldlM push seed

/-- Preserve the tail of a newest-first checkpoint stack. On failure no
partially extended stack is returned. The seed occupies cut zero. -/
def extendCheckpoints {α : Type} (push : α → AcceptedOccurrence → Option α) :
    List α → List AcceptedOccurrence → Option (List α)
  | checkpoints, [] => some checkpoints
  | [], _ :: _ => none
  | head :: earlier, occurrence :: rest =>
    match push head occurrence with
    | none => none
    | some next => extendCheckpoints push (next :: head :: earlier) rest

/-- One complete checkpoint per cut, newest first, including genesis. -/
def checkpoints {α : Type} (seed : α) (push : α → AcceptedOccurrence → Option α)
    (occurrences : List AcceptedOccurrence) : Option (List α) :=
  extendCheckpoints push [seed] occurrences

end Zcash.Chain.Historical.Witness.Observer
