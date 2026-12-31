module

public import Zcash.Pools.Sprout.Circuit.JoinSplitSuffix
public import Zcash.Pools.Sprout.Circuit.LayoutShape

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.JoinSplit

open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

attribute [local irreducible] core program lower layout system

/-- Finish arbitrary-assignment soundness from the two locally proved slot
    certificates and the exact selected multipacking rows. -/
theorem sound_fromSlots (oldStep : OldStageCorrect) (newStep : NewStageCorrect)
    {artifact : Artifact.Validated} {a : Assignment} {p : PublicInputs}
    (checked : check artifact = true) (sat : Satisfied artifact.system a)
    (ports : a.publicInputs = primary p) :
    projectInputs layout a.get = p ∧ Holds p (project a) := by
  let r := (program none).run Build.empty
  have exactLayout : layout = r.1 := congrArg Prod.fst selected_run
  have exactSystem : artifact.system = r.2.system :=
    ((check_eq_true artifact).mp checked).trans (congrArg Prod.snd selected_run)
  have count : r.2.primaryCount = 10 := by
    change r.2.system.primaryCount = 10
    exact exactSystem ▸ artifact.primaryCount
  have rows : r.2.RowsHold a.get := by
    change ∀ row ∈ r.2.system.rows, row.Holds a.get
    rw [← exactSystem]
    exact sat.2.2
  have one : a.get (.primary 0) = 1 := by simp [Assignment.get, sat.2.1.2.2]
  have sem : LayoutMeaning layout a.get :=
    exactLayout.symm ▸ (run_flow_fromSlots oldStep newStep none count).sound a.get one rows trivial
  have packed := run_packing_rows a.get count rows
  rw [← exactLayout] at packed
  have bitsEq := (multipackRows_assignment_iff p a ports ((publicWires layout).map Bit.lc)
    (publicBits (projectInputs layout a.get)) (publicBits_length _) (sem.public_evaluations one)).mp packed
  have inputEq := publicBits_injective bitsEq
  refine ⟨inputEq, ?_⟩
  unfold project
  have chosen : (JoinSplit.selected ()).1 = layout := by unfold layout; rfl
  rw [chosen]
  exact inputEq ▸ sem.statement

private theorem finish_run (q : Program Layout) {selectedLayout : Layout}
    {artifact : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (valid : Holds p w)
    (exactLayout : (q.run Build.empty).1 = selectedLayout)
    (exactSystem : (q.run Build.empty).2.system = artifact.system)
    (hf : Program.Flow Build.empty q (fun _ => True) (fun _ => SourceHolds (some (p, w)))
      LayoutMeaning (LayoutProduced (some (p, w))))
    (packing : ∀ get, (q.run Build.empty).2.RowsHold get →
      ∀ i, i < 9 → (multipackRow i ((publicWires (q.run Build.empty).1).map Bit.lc)).Holds get) :
    let a := (q.run Build.empty).2.assignment
    Satisfied artifact.system a ∧ a.publicInputs = primary p ∧ projectWitness selectedLayout a.get = w := by
  let r := q.run Build.empty
  have count : r.2.primaryCount = 10 := by
    change r.2.system.primaryCount = 10
    rw [exactSystem]
    exact artifact.primaryCount
  obtain ⟨fit, hr, sem, realized⟩ := hf.complete Build.scoped_empty Build.fits_empty (Build.rowsHold_empty _) valid
  have bitsEq := sem.public_evaluations fit.one
  rw [realized.public_eq] at bitsEq
  have packed := packing r.2.assignment.get hr
  refine ⟨⟨artifact.wellFormed, exactSystem ▸ fit, exactSystem ▸ hr⟩, ?_, ?_⟩
  · exact multipackRows_primary p r.2.assignment ((publicWires r.1).map Bit.lc)
      (fit.1.trans count) fit.one bitsEq packed
  · rw [← exactLayout]
    exact realized.witness_eq

private theorem matched_run (pathShape : PathStageShape) (source : Source)
    {artifact : Artifact.Validated} (checked : check artifact = true) :
    (((program source).run Build.empty).1, ((program source).run Build.empty).2.system) =
      (layout, artifact.system) := by
  have equal := ((lower_run source).symm.trans (lower_eq_fromPath pathShape source))
  rw [← (check_eq_true artifact).mp checked] at equal
  exact equal

private theorem matched_count {s : Build} {artifact : Artifact.Validated}
    (exactSystem : s.system = artifact.system) : s.primaryCount = 10 :=
  (congrArg System.primaryCount exactSystem).trans artifact.primaryCount

private theorem complete_run_fromSlots (oldStep : OldStageCorrect) (newStep : NewStageCorrect)
    {artifact : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (valid : Holds p w)
    (matched : (((program (some (p, w))).run Build.empty).1,
      ((program (some (p, w))).run Build.empty).2.system) = (layout, artifact.system)) :
    let a := ((program (some (p, w))).run Build.empty).2.assignment
    Satisfied artifact.system a ∧ a.publicInputs = primary p ∧ projectWitness layout a.get = w := by
  have exactLayout : ((program (some (p, w))).run Build.empty).1 = layout := congrArg Prod.fst matched
  have exactSystem : ((program (some (p, w))).run Build.empty).2.system = artifact.system := congrArg Prod.snd matched
  have count := matched_count exactSystem
  exact finish_run (program (some (p, w))) valid exactLayout exactSystem
    (run_flow_fromSlots oldStep newStep (some (p, w)) count)
    (fun get rows => run_packing_rows (source := some (p, w)) get count rows)

private theorem produce_run (p : PublicInputs) (w : Witness) :
    produce p w = ((program (some (p, w))).run Build.empty).2.assignment := rfl

private theorem project_layout (a : Assignment) : project a = projectWitness layout a.get := by
  unfold project layout
  rfl

/-- Finish the forward assignment construction by preserving precisely the
    selected shape, public input vector and independently supplied witness. -/
theorem complete_fromSlots (oldStep : OldStageCorrect) (newStep : NewStageCorrect) (pathShape : PathStageShape)
    {artifact : Artifact.Validated} {p : PublicInputs} {w : Witness}
    (checked : check artifact = true) (valid : Holds p w) :
    Satisfied artifact.system (produce p w) ∧ (produce p w).publicInputs = primary p ∧
      project (produce p w) = w := by
  rw [project_layout, produce_run]
  exact complete_run_fromSlots oldStep newStep valid (matched_run pathShape (some (p, w)) checked)

end Zcash.Pools.Sprout.Circuit.JoinSplit
