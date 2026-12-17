module

public import Zcash.Header.Historical

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Validation.Historical (HeaderRecord)

/-- The chronological suffix of `xs` with at most `width` entries. -/
def recent (xs : List α) (width : Nat) : List α :=
  xs.drop (xs.length - width)

/-- The supplied semantic context for selecting a candidate header's difficulty.
For a cache of length `n` ending at `parentHeight`, position `i < n`
represents height `parentHeight + 1 - n + i` when `n ≤ parentHeight + 1`.
Chronology is height order, not timestamp order, and the cache is no proof
that the represented headers were accepted. -/
structure DifficultyContext where
  parentHeight : Nat
  ancestors : List HeaderRecord
  candidateTime : Nat

/-- A retained context has precisely the portion of its parent history that can
fit in the consensus difficulty cache. -/
def DifficultyContext.WellSized (context : DifficultyContext) : Prop :=
  context.ancestors.length = min (context.parentHeight + 1) historicalHeaderCapacity

/-- `context` is derived from a complete chronological history from height zero
through its stated parent height. This provenance relation is separate from the
shape condition on an arbitrary supplied context. -/
def DifficultyContext.DerivedFrom (context : DifficultyContext) (history : List HeaderRecord) : Prop :=
  history.length = context.parentHeight + 1 ∧
    context.ancestors = recent history historicalHeaderCapacity

/-- The target window is the chronological suffix of a history and is preceded
by a nonempty older context. -/
def RetargetAncestors (history : List HeaderRecord) (window : Nat)
    (older targets : List HeaderRecord) : Prop :=
  history = older ++ targets ∧ older ≠ [] ∧ targets.length = window

end Zcash.Header.Historical
