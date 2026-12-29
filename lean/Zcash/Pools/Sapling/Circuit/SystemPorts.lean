module

public import Zcash.Pools.Sapling.Circuit.System
public import Zcash.Pools.Sapling.Circuit.Projection

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.System

open R1CS

/-- Frozen recorder indices for the selected 0.9.0 setup shapes. The indices
    identify candidate slices only: `checkCapturePorts` compares every term of
    each regenerated gadget row before its law can be applied. -/
structure RowFragment where
  start : Nat
  rows : List Constraint

def RowFragment.check (system : R1CS.System) (fragment : RowFragment) : Bool :=
  sameRows ((system.rows.drop fragment.start).take fragment.rows.length) fragment.rows

theorem RowFragment.holds (fragment : RowFragment) (system : R1CS.System)
    (assignment : Assignment) (h : Satisfied system assignment)
    (hcheck : fragment.check system = true) : GadgetRows.Holds assignment.get fragment.rows := by
  have he := (sameRows_eq_true _ _).mp hcheck
  intro row hr
  exact h.2.2 row (List.mem_of_mem_drop (List.mem_of_mem_take (he.symm ▸ hr)))

def auxRun (start count : Nat) : List Var := (List.range count).map fun i => .aux (start + i)

def boolRun (r a count : Nat) : RowFragment := ⟨r, (auxRun a count).map GadgetRows.boolean⟩

def expose (r p a : Nat) : RowFragment := ⟨r, [GadgetRows.inputize (.primary p) (.aux a)]⟩

def valueWires : SaplingCircuitKind → Vector Var 64
  | .spend => spendLayout.value
  | .output => outputLayout.value

def valueFragment : SaplingCircuitKind → RowFragment
  | .spend => boolRun 27862 27812 64
  | .output => boolRun 0 0 64

def captureValue (kind : SaplingCircuitKind) (lookup : Var → Fr) : UInt64 :=
  UInt64.ofBitVec (readWord lookup (valueWires kind))

def rootFragment : RowFragment :=
  ⟨76893, [GadgetRows.root (.aux 76803) (.aux 76805) (valueWires .spend).toList]⟩

def curveFragment (row aux : Nat) : RowFragment :=
  ⟨row, GadgetRows.interpret ⟨.aux aux, .aux (aux + 1)⟩
    (.aux (aux + 2)) (.aux (aux + 3)) (.aux (aux + 4))⟩

structure PathWires where
  current : Var
  sibling : Var
  position : Var
  outputs : GadgetRows.XY
  leftBits : List Var
  rightBits : List Var

def PathWires.rows (w : PathWires) : List Constraint :=
  GadgetRows.boolean w.position ::
    (GadgetRows.reverse w.current w.sibling w.outputs w.position ++
      w.leftBits.map GadgetRows.boolean ++ [GadgetRows.unpack w.outputs.x w.leftBits] ++
      w.rightBits.map GadgetRows.boolean ++ [GadgetRows.unpack w.outputs.y w.rightBits])

def pathWires (layer : Fin 32) : PathWires :=
  let a := 32613 + 1381 * layer.val
  let loc := spendLayout.merkle[layer]
  ⟨.aux (a - 2), .aux (a + 1), loc.position, ⟨.aux (a + 2), .aux (a + 3)⟩,
    loc.left.toList, loc.right.toList⟩

/-- Each layer starts with the position bit, conditional reversal, then the
    two non-strict 255-bit decompositions. The hash rows are not supplied by
    this fragment; the next layer uses their output wire. -/
def pathPrefix (layer : Fin 32) : RowFragment := ⟨32669 + 1382 * layer.val, (pathWires layer).rows⟩

/-- Independently transcribed boundary and bit-wiring fragments. These are
    ordered by their first enforced row; the gaps are still decoded and
    checked in their entirety, but not transcribed here as semantic gadgets. -/
def captureFragments : SaplingCircuitKind → List RowFragment
  | .output => [valueFragment .output, boolRun 255 255 252, expose 1263 1 1261,
      expose 1264 2 1262, curveFragment 1265 1263, boolRun 2061 2058 252,
      expose 5578 3 5573, expose 5579 4 5574, boolRun 5580 5575 256,
      boolRun 6818 6813 252, expose 7826 5 7819]
  | .spend => [curveFragment 0 0, boolRun 20 21 252, expose 1028 1 1027, expose 1029 2 1028,
      boolRun 1030 1029 252, curveFragment 24590 24539, valueFragment .spend,
      boolRun 28117 28067 252, expose 29125 3 29073, expose 29126 4 29074,
      boolRun 31661 31605 252] ++ (List.finRange 32).map pathPrefix ++
      [rootFragment, expose 76894 5 76805]

def checkCapturePorts {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind) : Bool :=
  (captureFragments kind).all (RowFragment.check artifact.system)

/-- Independent fragments overwrite their checked corresponding slices, never
    silently remove rows left in the literal gaps. Each output block has the
    identity placement because these fragments use global wire indices. -/
def spliceFragments : List RowFragment → Nat → Nat → List Constraint → Option (List Block)
  | [], _, _, rest => some [⟨rest, id⟩]
  | f :: fs, offset, finish, rest => do
    let next := f.start + f.rows.length
    if f.start < offset || finish < next then none else
      let suffix ← spliceFragments fs next finish (rest.drop (next - offset))
      pure (⟨rest.take (f.start - offset), id⟩ :: ⟨f.rows, id⟩ :: suffix)

/-- Recompose all rows from source-transcribed fragments, literal gaps and
    the separately generated density tail. `checkMatch` must still run on the
    result, including the tail. This is not a full Rust source transcription. -/
def captureModel {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (fragments : List RowFragment) : Option (Model kind) := do
  let finish := artifact.system.rows.length - (kind.arity + 1)
  let blocks ← spliceFragments fragments 0 finish (artifact.system.rows.take finish)
  pure ⟨artifact.system.auxCount, blocks⟩

theorem capture_port_holds {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (assignment : Assignment) (h : Satisfied artifact.system assignment)
    (hc : checkCapturePorts artifact = true) {fragment : RowFragment}
    (hf : fragment ∈ captureFragments kind) : GadgetRows.Holds assignment.get fragment.rows :=
  fragment.holds artifact.system assignment h (List.all_eq_true.mp hc _ hf)

theorem get_one {system : R1CS.System} {assignment : Assignment}
    (h : Satisfied system assignment) : assignment.get (.primary 0) = 1 := by
  simp [Assignment.get, h.2.1.2.2]

theorem inputize_holds (lookup : Var → Fr) (h1 : lookup (.primary 0) = 1) (p a : Var) :
    (GadgetRows.inputize p a).Holds lookup ↔ lookup p = lookup a := by
  simp [GadgetRows.inputize, Constraint.Holds, h1]

theorem capture_path_rows (artifact : Artifact.Validated .spend) (assignment : Assignment)
    (h : Satisfied artifact.system assignment) (hc : checkCapturePorts artifact = true)
    (layer : Fin 32) : GadgetRows.Holds assignment.get (pathWires layer).rows := by
  apply capture_port_holds artifact assignment h hc (fragment := pathPrefix layer)
  simp [captureFragments]

theorem PathWires.congruences (w : PathWires) (σ : Var → Fr) (h1 : σ (.primary 0) = 1)
    (h : GadgetRows.Holds σ w.rows) :
    (bitsNat (w.leftBits.map (readBit ∘ σ)) : Fr) =
        (if readBit (σ w.position) then σ w.sibling else σ w.current) ∧
    (bitsNat (w.rightBits.map (readBit ∘ σ)) : Fr) =
        (if readBit (σ w.position) then σ w.current else σ w.sibling) := by
  have hp := (GadgetRows.boolean_holds σ h1 w.position).mp (h _ (by simp [PathWires.rows]))
  have hrev : GadgetRows.Holds σ (GadgetRows.reverse w.current w.sibling w.outputs w.position) := by
    intro r hr
    exact h r (by simp [PathWires.rows, hr])
  have hxy := GadgetRows.reversed σ hrev hp
  have hleft (v : Var) (hv : v ∈ w.leftBits) : (1 - σ v) * σ v = 0 := by
    rw [boolean_row, ← GadgetRows.boolean_holds σ h1]
    exact h _ (by
      simp [PathWires.rows]
      exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩)))
  have hright (v : Var) (hv : v ∈ w.rightBits) : (1 - σ v) * σ v = 0 := by
    rw [boolean_row, ← GadgetRows.boolean_holds σ h1]
    exact h _ (by
      simp [PathWires.rows]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩)))))
  have hl := (GadgetRows.unpack_holds σ w.outputs.x w.leftBits hleft).mp (h _ (by simp [PathWires.rows]))
  have hr := (GadgetRows.unpack_holds σ w.outputs.y w.rightBits hright).mp (h _ (by simp [PathWires.rows]))
  exact ⟨hl.symm.trans hxy.1, hr.symm.trans hxy.2⟩

/-- At every selected layer the exact consumed representatives agree in Fr
    with the input node and sibling in the conditional order. No claim of
    canonicality below Fr is made for either parsed 255-bit word. -/
theorem capture_path_congruences (artifact : Artifact.Validated .spend) (assignment : Assignment)
    (h : Satisfied artifact.system assignment) (hc : checkCapturePorts artifact = true)
    (layer : Fin 32) :
    let w := pathWires layer
    let loc := spendLayout.merkle[layer]
    ((loc.readCurrent assignment.get).val : Fr) = assignment.get w.current ∧
    ((loc.readSibling assignment.get).val : Fr) = assignment.get w.sibling := by
  let w := pathWires layer
  let loc := spendLayout.merkle[layer]
  let σ := assignment.get
  let side := readBit (σ loc.position)
  have he : (bitsNat (loc.left.toList.map (readBit ∘ σ)) : Fr) =
        (if side then σ w.sibling else σ w.current) ∧
      (bitsNat (loc.right.toList.map (readBit ∘ σ)) : Fr) =
        (if side then σ w.current else σ w.sibling) :=
    w.congruences σ (get_one h) (capture_path_rows artifact assignment h hc layer)
  change ((readWord σ (if side then loc.right else loc.left)).toNat : Fr) = σ w.current ∧
    ((readWord σ (if side then loc.left else loc.right)).toNat : Fr) = σ w.sibling
  by_cases hs : side = true
  · simp only [hs, ite_true, readWord_toNat] at he ⊢
    exact ⟨he.2, he.1⟩
  · simp only [hs, readWord_toNat] at he ⊢
    exact he

theorem capture_value_bits {kind : SaplingCircuitKind} (artifact : Artifact.Validated kind)
    (assignment : Assignment) (h : Satisfied artifact.system assignment)
    (hc : checkCapturePorts artifact = true) :
    ∀ x ∈ (valueWires kind).toList.map assignment.get, (1 - x) * x = 0 := by
  have hm : valueFragment kind ∈ captureFragments kind := by cases kind <;> simp [captureFragments]
  have he : (valueFragment kind).rows = (valueWires kind).toList.map GadgetRows.boolean := by
    cases kind <;> decide
  have hr := capture_port_holds artifact assignment h hc hm
  rw [he] at hr
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  rw [boolean_row, ← GadgetRows.boolean_holds _ (get_one h)]
  exact hr _ (List.mem_map.mpr ⟨w, hw, rfl⟩)

/-- Checked Spend root guard on arbitrary satisfying assignments. This exposes
    the actual root *wire*, not yet a statement-level Merkle computation. -/
theorem capture_root_waiver (artifact : Artifact.Validated .spend) (assignment : Assignment)
    (h : Satisfied artifact.system assignment) (hc : checkCapturePorts artifact = true) :
    captureValue .spend assignment.get = 0 ∨ assignment.get (.aux 76803) = assignment.get (.primary 5) := by
  have hroot := capture_port_holds artifact assignment h hc (fragment := rootFragment)
    (by simp [captureFragments])
  have hlink := capture_port_holds artifact assignment h hc (fragment := expose 76894 5 76805)
    (by simp [captureFragments])
  have hlink' := (inputize_holds _ (get_one h) _ _).mp ((GadgetRows.holds_single _ _).mp hlink)
  have hr : (GadgetRows.root (.aux 76803) (.aux 76805) (valueWires .spend).toList).Holds assignment.get :=
    (GadgetRows.holds_single _ _).mp hroot
  have hv : (captureValue .spend assignment.get).toNat =
      bitsNat (((valueWires .spend).toList.map assignment.get).map readBit) := by
    simp [captureValue, List.map_map]
  have ha : LC.eval assignment.get
      [GadgetRows.term (.aux 76803), GadgetRows.term (.aux 76805) (-1)] =
      assignment.get (.aux 76803) - assignment.get (.aux 76805) := by
    simp [sub_eq_add_neg]
  change LC.eval assignment.get [_, _] * LC.eval assignment.get
    (GadgetRows.packLC (valueWires .spend).toList) = LC.eval assignment.get [] at hr
  rw [ha, GadgetRows.eval_packLC, one_mul, GadgetRows.eval_nil,
    bitsField_read (capture_value_bits artifact assignment h hc), ← hv, ← hlink'] at hr
  exact (root_row _ _ _).mp hr

end Zcash.Pools.Sapling.Circuit.System
