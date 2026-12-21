module

public import Zcash.Experimental.NU8.Block.WireSpec
public import Zcash.Chain.Historical.WorkSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical

/-- The original wire view and *its* compact word determine the modern
contribution. No accepted state, serialized MMR work or rank occurs here. -/
def Contribution (x : Branch.Input) (work : Nat) : Prop :=
  ∃ view, Block.Wire.ViewWireSpec ⟨x.raw,0,x.raw.size⟩ view ⟨x.raw,x.raw.size,x.raw.size⟩ ∧
    Zcash.Header.Compact.SourceCompactWork view.header.nBits.toNat work

inductive SourceTotal (past : Branch.Path) : List Branch.Input → Nat → Prop where
  | base {w} : Zcash.Chain.Historical.Selection.SourceTotal past w → SourceTotal past [] w
  | step {e : Branch.Input} {xs total w} : SourceTotal past xs total →
      Contribution e w → SourceTotal past (e :: xs) (total + w)

/-- Source-facing data for a finite set of occurrences. Suffixes are
newest-first; the base is the branch's own last historical predecessor. -/
structure Roster (α : Type) where
  known : List α
  allowed : α → Prop
  past : α → Branch.Path
  recent : α → List Branch.Input
  rank : α → Nat

def Greatest {α : Type} (s : Roster α) (t : α) : Prop :=
  t ∈ s.known ∧ s.allowed t ∧
  ∃ total, SourceTotal (s.past t) (s.recent t) total ∧ ∀ u ∈ s.known, s.allowed u →
    ∀ w, SourceTotal (s.past u) (s.recent u) w → w ≤ total ∧ (w = total → s.rank t ≤ s.rank u)

end Zcash.Experimental.NU8.Selection
