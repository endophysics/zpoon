module

public import Zcash.Pools.Sprout.Circuit.WitnessFlow
public import Zcash.Pools.Sprout.Circuit.JoinSplitOld
public import Zcash.Pools.Sprout.Circuit.JoinSplitNew

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

theorem program_shape (x y : Source) : Program.ShapeEq (program x) (program y) :=
  program_shape_fromPath pathProgram_shape x y

theorem lower_eq (source : Source) : lower source = (layout, system) :=
  lower_eq_fromPath pathProgram_shape source

private theorem oldStep : OldStageCorrect := fun s hw src slot hSig anchor ha hb =>
  ⟨oldProgram_flow s hw src slot hSig anchor ha hb, oldProgram_bounds s hw src slot hSig anchor ha hb⟩

private theorem newStep : NewStageCorrect := by
  intro s hw src slot phi hSig ha hb
  refine ⟨newProgram_flow s hw src slot phi hSig ha hb, ?_⟩
  have bounds := newProgram_bounds s hw src slot phi hSig ha hb
  generalize (newProgram src slot phi hSig).run s = r at bounds ⊢
  cases r
  exact bounds

/-- Recover both the logical public tuple and the private witness from the
same satisfying assignment. The anchor comes from the actual packing rows,
including when neither authentication path is enforced. -/
theorem readback {artifact : Artifact.Validated} {a : Assignment} {p : PublicInputs}
    (checked : check artifact = true) (sat : Satisfied artifact.system a)
    (ports : a.publicInputs = primary p) :
    projectInputs layout a.get = p ∧ Holds p (project a) :=
  sound_fromSlots oldStep newStep checked sat ports

/-- Arbitrary satisfying assignments of the complete checked matrix express
    the independent statement for exactly the selected original public tuple. -/
theorem sound {artifact : Artifact.Validated} {a : Assignment} {p : PublicInputs}
    (checked : check artifact = true) (sat : Satisfied artifact.system a)
    (ports : a.publicInputs = primary p) : Holds p (project a) :=
  (readback checked sat ports).2

/-- Every independently valid witness yields a complete assignment for the
    exact checked matrix: all ordered rows, the original primary vector and
    projection back to the same witness, including membership flags. -/
theorem complete {artifact : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (checked : check artifact = true) (valid : Holds p w) :
    Satisfied artifact.system (produce p w) ∧ (produce p w).publicInputs = primary p ∧
      project (produce p w) = w :=
  complete_fromSlots oldStep newStep pathProgram_shape checked valid

end Zcash.Pools.Sprout.Circuit.JoinSplit
