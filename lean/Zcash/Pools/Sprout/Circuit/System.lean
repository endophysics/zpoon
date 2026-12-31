module

public import Zcash.Pools.Sprout.Circuit.Artifact
public import Zcash.Pools.Sprout.Circuit.JoinSplit
public import Zcash.Pools.Sapling.Circuit.System

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.System (sameRows sameRows_eq_true)

/-- The selected wire handles and exact synthesis rows. This run records only
    allocation descriptions; it never realizes a witness assignment. -/
@[noinline, never_extract] def lower (source : Source) : Layout × System :=
  Program.lower (program source)

def selection : Thunk (Layout × System) := ⟨fun _ => lower none⟩

/-- Defer the full ordered synthesis until a circuit consumer needs it.
    Projection and the matrix checker share the resulting wire layout. -/
@[noinline, never_extract] def selected (_ : Unit) : Layout × System := selection.get

noncomputable def layout : Layout := (selected ()).1

noncomputable def system : System := (selected ()).2

def equalSystems (left right : System) : Bool :=
  (decide (left.primaryCount = right.primaryCount) && decide (left.auxCount = right.auxCount)) &&
    sameRows left.rows right.rows

private theorem equalSystems_eq_true (left right : System) :
    equalSystems left right = true ↔ left = right := by
  cases left
  cases right
  simp only [equalSystems, Bool.and_eq_true, decide_eq_true_eq, sameRows_eq_true, System.mk.injEq]
  exact and_assoc

/-- Literal comparison in both namespaces. `sameRows` traverses ordered rows
    tail-recursively and preserves every ordered term, including duplicates. -/
def check (artifact : Artifact.Validated) : Bool :=
  equalSystems artifact.system (selected ()).2

@[simp] theorem check_eq_true (artifact : Artifact.Validated) :
    check artifact = true ↔ artifact.system = system :=
  equalSystems_eq_true _ _

end Zcash.Pools.Sprout.Circuit.JoinSplit
