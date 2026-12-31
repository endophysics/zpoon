module

public import Zcash.Pools.Sprout.Circuit.System
public import Zcash.Pools.Sprout.Circuit.NoteShape
public import Zcash.Pools.Sprout.Circuit.JoinSplitHeader

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sprout.Statement
open Zcash.Pools.Sapling.Circuit.R1CS

attribute [local irreducible] core program lower selected

private theorem packRows_shape (bits : List LC) (rows : List Nat) :
    Program.ShapeEq (packRows bits rows) (packRows bits rows) := by
  induction rows with
  | nil => exact Program.ShapeEq.pure _
  | cons i is ih =>
    unfold packRows
    exact (Program.ShapeEq.allocPrimary _ _).bind fun _ => (Program.ShapeEq.emit _).bind fun _ => ih

private theorem densityRows_shape (rows : List Nat) :
    Program.ShapeEq (densityRows rows) (densityRows rows) := by
  induction rows with
  | nil => exact Program.ShapeEq.pure _
  | cons i is ih =>
    unfold densityRows
    exact (Program.ShapeEq.emit _).bind fun _ => ih

abbrev PathStageShape : Prop :=
  ∀ (anchor leaf : Vector Bit 256) (value : LC)
    (sib sib' : Fin 29 → Vector Bool 256) (pos pos' : Fin 29 → Bool) (flag flag' : Bool),
    Program.ShapeEq (pathProgram anchor leaf value sib pos flag)
      (pathProgram anchor leaf value sib' pos' flag')

private theorem oldProgram_shape (pathShape : PathStageShape) (x y : Source) (slot : Slot)
    (hSig anchor : Vector Bit 256) :
    Program.ShapeEq (oldProgram x slot hSig anchor) (oldProgram y slot hSig anchor) := by
  unfold oldProgram
  refine (valueProgram_shape _ _).bind fun value => ?_
  refine (allocBits_sameShape _ _).bind fun secret => ?_
  refine (allocBits_sameShape _ _).bind fun rho => ?_
  refine (allocBits_sameShape _ _).bind fun trapdoor => ?_
  refine (addressProgram_shape _).bind fun address => ?_
  refine (nullifierProgram_shape _ _).bind fun nullifier => ?_
  refine (macProgram_shape _ _ _).bind fun mac => ?_
  refine (commitmentProgram_shape _ _ _ _).bind fun leaf => ?_
  exact (pathShape _ _ _ _ _ _ _ _ _).bind fun path => Program.ShapeEq.pure _

private theorem newProgram_shape (x y : Source) (slot : Slot) (phi : Vector Bit 252)
    (hSig : Vector Bit 256) : Program.ShapeEq (newProgram x slot phi hSig) (newProgram y slot phi hSig) := by
  unfold newProgram
  refine (valueProgram_shape _ _).bind fun value => ?_
  refine (rhoProgram_shape _ _ _).bind fun rho => ?_
  refine (allocBits_sameShape _ _).bind fun address => ?_
  refine (allocBits_sameShape _ _).bind fun trapdoor => ?_
  exact (commitmentProgram_shape _ _ _ _).bind fun commitment => Program.ShapeEq.pure _

private theorem core_shape (pathShape : PathStageShape) (x y : Source) :
    Program.ShapeEq (core x) (core y) := by
  unfold core
  refine (headerProgram_shape _ _).bind fun header => ?_
  refine (oldProgram_shape pathShape _ _ _ _ _).bind fun old0 => ?_
  refine (oldProgram_shape pathShape _ _ _ _ _).bind fun old1 => ?_
  refine (balanceBoundProgram_shape _ _ _ _ _).bind fun total => ?_
  refine (newProgram_shape _ _ _ _ _).bind fun new0 => ?_
  refine (newProgram_shape _ _ _ _ _).bind fun new1 => ?_
  unfold balanceProgram
  exact (Program.ShapeEq.emit _).bind fun _ => Program.ShapeEq.pure _

/-- The selected layout, including every row and all variable handles, does
    not depend on witness values or on whether values were supplied at all. -/
theorem program_shape_fromPath (pathShape : PathStageShape) (x y : Source) :
    Program.ShapeEq (program x) (program y) := by
  unfold program
  refine (core_shape pathShape _ _).bind fun out => ?_
  refine (packRows_shape _ _).bind fun _ => ?_
  exact (densityRows_shape _).bind fun _ => Program.ShapeEq.pure _

private theorem lower_projections (p : Program α) :
    Program.lower p = ((p.run Build.empty).1, (p.run Build.empty).2.system) := by
  unfold Program.lower
  cases p.run Build.empty
  rfl

theorem lower_run (source : Source) :
    lower source = (((program source).run Build.empty).1, ((program source).run Build.empty).2.system) := by
  unfold lower
  exact lower_projections _

theorem selected_run :
    (layout, system) = (((program none).run Build.empty).1, ((program none).run Build.empty).2.system) := by
  have chosen : selected () = lower none := by unfold selected selection; rfl
  unfold layout system
  rw [chosen]
  exact lower_run none

theorem lower_eq_fromPath (pathShape : PathStageShape) (source : Source) :
    lower source = (layout, system) := by
  have h := program_shape_fromPath pathShape source none Build.empty Build.empty rfl
  calc
    lower source = lower none := by
      unfold lower
      rw [lower_projections, lower_projections]
      exact congrArg₂ Prod.mk h.1 h.2
    _ = (layout, system) := by
      have chosen : selected () = lower none := by unfold selected selection; rfl
      unfold layout system
      rw [chosen]

end Zcash.Pools.Sprout.Circuit.JoinSplit
