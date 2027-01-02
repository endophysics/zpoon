import Ironwood.Circuits.Ecc.MulFixed.FullWidth
import Clean.Halo2.Compiler.CompiledCopies

/-! Linear, symbolic replay of the full-width fixed-base inner region. -/

namespace Zcash.Snark.Keygen.WindowProjection

open Halo2 Halo2.Layout Zcash.Circuits Zcash.Circuits.Ecc
open Zcash.Circuits.Ecc.MulFixed (FixedBaseData)
open Zcash.Circuits.Ecc.MulFixed.FullWidth

variable {α β : Type}

private abbrev Windows := Vector (Witgen.MOver Fp (AssignedCell Fp) (FExpr Fp)) 85

private def processOut (cfg : Config) (self : RegionIndex) (row : ℕ) :
    Point (AssignedCell Fp) :=
  ⟨.of self row cfg.superConfig.addConfig.xP, .of self row cfg.superConfig.addConfig.yP⟩

private def accIn (cfg : Config) (self : RegionIndex) (row : ℕ) :
    Point (AssignedCell Fp) :=
  ⟨.of self row cfg.superConfig.addIncompleteConfig.xQR,
   .of self row cfg.superConfig.addIncompleteConfig.yQR⟩

private def processOps (B : FixedBaseData) (cfg : Config) (windows : Windows)
    (w row : ℕ) : RegionOperations Fp :=
  [.assignAdvice cfg.superConfig.addConfig.xP row (xPWitH B windows w),
   .assignAdvice cfg.superConfig.addConfig.yP row (yPWitH B windows w),
   .assignAdvice cfg.superConfig.u row (uWitH B windows w)]

private theorem processWindowH_operations (B : FixedBaseData) (cfg : Config)
    (windows : Windows) (w row : ℕ) (self : RegionIndex) :
    (processWindowH B cfg windows w row).operations self = processOps B cfg windows w row :=
  rfl

private theorem processWindowH_output (B : FixedBaseData) (cfg : Config)
    (windows : Windows) (w row : ℕ) (self : RegionIndex) :
    (processWindowH B cfg windows w row).output self = processOut cfg self row :=
  rfl

private def addOps (cfg : Config) (self : RegionIndex) (row : ℕ)
    (q : Point (AssignedCell Fp)) : RegionOperations Fp :=
  (AddIncomplete.add.synthesize cfg.superConfig.addIncompleteConfig row
    ⟨processOut cfg self row, q⟩).operations self

private def rows (offset count : ℕ) (body : ℕ → ℕ → List α) : List α :=
  (List.ofFn fun i : Fin count => body i.val (offset + i.val)).flatten

private theorem loop_operations (offset count : ℕ) (body : ℕ → ℕ → RegionCircuit Fp Unit)
    (self : RegionIndex) :
    (RegionCircuit.forRange' offset 1 count body).operations self =
      rows offset count fun w row => (body w row).operations self := by
  simp only [RegionCircuit.forRange'_operations, rows, Nat.mul_one]

private def windowOps (B : FixedBaseData) (cfg : Config) (windows : Windows)
    (offset count : ℕ) (self : RegionIndex) : RegionOperations Fp :=
  processOps B cfg windows 0 offset ++
    processOps B cfg windows 1 (offset + 1) ++
    addOps cfg self (offset + 1) (processOut cfg self offset) ++
    rows (offset + 2) (count - 3) (fun w row =>
      processOps B cfg windows (w + 2) row ++ addOps cfg self row (accIn cfg self row)) ++
    processOps B cfg windows (count - 1) (offset + (count - 1))

private theorem windowChain_operations (B : FixedBaseData) (cfg : Config)
    (windows : Windows) (offset count : ℕ) (self : RegionIndex) :
    (MulFixed.windowChain cfg.superConfig (processWindowH B cfg windows) offset count).operations self =
      windowOps B cfg windows offset count self := by
  simp only [MulFixed.windowChain, MulFixed.windowChainStep, windowOps, loop_operations,
    RegionCircuit.operations_bind, RegionCircuit.operations_pure,
    operations_cellAt, output_cellAt, processWindowH_operations, processWindowH_output,
    FormalRegionCircuit.call_operations, addOps, accIn, List.nil_append, List.append_nil,
    List.append_assoc]

private def witnessOps (cfg : Config) (offset : ℕ) (windows : Windows) : RegionOperations Fp :=
  (List.ofFn fun i : Fin 85 => RegionOperation.enableGate (fullWidthGate cfg) (offset + i.val)) ++
    (List.ofFn fun i : Fin 85 => RegionOperation.assignAdvice cfg.superConfig.window (offset + i.val)
      (Witgen.MOver.toIRScalar windows[i.val]!))

private theorem rows_singleton (offset count : ℕ) (body : ℕ → ℕ → α) :
    (rows offset count fun w row => [body w row]) =
      (List.ofFn fun i : Fin count => body i.val (offset + i.val)) := by
  change (List.ofFn (List.singleton ∘ fun i : Fin count => body i.val (offset + i.val))).flatten = _
  rw [← List.map_ofFn]
  induction List.ofFn (fun i : Fin count => body i.val (offset + i.val)) with
  | nil => rfl
  | cons h t ih =>
      rw [List.map_cons, List.flatten_cons, ih]
      rfl

private theorem witnessScalarLoop_operations (cfg : Config) (offset : ℕ) (windows : Windows)
    (self : RegionIndex) :
    (witnessScalarLoop cfg windows offset).operations self = witnessOps cfg offset windows := by
  simp only [witnessScalarLoop, witnessOps, RegionCircuit.operations_bind, loop_operations,
    operations_enable, operations_assignAdvice, RegionCircuit.operations_pure, List.append_nil,
    rows_singleton]

private def fixedOps (B : FixedBaseData) (cfg : Config) (offset : ℕ) (self : RegionIndex) :
    RegionOperations Fp :=
  rows offset 85 fun w row =>
    (MulFixed.fixedConstantsWindow (fullWidthGate cfg) B cfg.superConfig w row).operations self

private theorem fixedConstantsLoop_operations (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (self : RegionIndex) :
    (MulFixed.fixedConstantsLoop (fullWidthGate cfg) B cfg.superConfig offset 85).operations self =
      fixedOps B cfg offset self := by
  rw [MulFixed.fixedConstantsLoop, loop_operations]
  rfl

/-- The same region output and complete operation sequence, with the three loops in row order
instead of traversing left-associated monadic binds. -/
def innerRegionReplay (B : FixedBaseData) (cfg : Config) (offset : ℕ) (windows : Windows) :
    RegionCircuit Fp (InnerOut (AssignedCell Fp)) := fun self =>
  (innerOutCells cfg offset self,
    witnessOps cfg offset windows ++ fixedOps B cfg offset self ++ windowOps B cfg windows offset 85 self)

/-- The replay is exact, including all fixed assignments, selectors, and witness programs. -/
theorem innerRegion_eq_replay (B : FixedBaseData) (cfg : Config) (offset : ℕ) (windows : Windows) :
    innerRegion B cfg offset windows = innerRegionReplay B cfg offset windows := by
  funext self
  apply Prod.ext
  · change (innerRegion B cfg offset windows).output self = innerOutCells cfg offset self
    simp only [innerRegion, MulFixed.windowChain, processWindowH_output, innerOutCells,
      processOut, RegionCircuit.output_bind, RegionCircuit.output_pure, output_cellAt, Nat.reduceSub]
  · change (innerRegion B cfg offset windows).operations self = _
    rw [innerRegion_operations_eq, witnessScalarLoop_operations, fixedConstantsLoop_operations,
      windowChain_operations]
    rfl

private theorem filterMap_rows (f : α → Option β) (offset count : ℕ) (body : ℕ → ℕ → List α) :
    (rows offset count body).filterMap f =
      rows offset count fun w row => (body w row).filterMap f := by
  have flatten_project (chunks : List (List α)) :
      chunks.flatten.filterMap f = (chunks.map (List.filterMap f)).flatten := by
    induction chunks with
    | nil => rfl
    | cons h t ih =>
        simp only [List.flatten_cons, List.map_cons, List.filterMap_append, ih]
  simp only [rows, flatten_project, List.map_ofFn]
  rfl

private def addCopies (cfg : Config) (self : RegionIndex) (row : ℕ)
    (q : Point (AssignedCell Fp)) : List (DeclaredCopy Fp) :=
  let add := cfg.superConfig.addIncompleteConfig
  let p := processOut cfg self row
  [(.cell (.of self row add.xP), .cell p.x.cell),
   (.cell (.of self row add.yP), .cell p.y.cell),
   (.cell (.of self row add.xQR), .cell q.x.cell),
   (.cell (.of self row add.yQR), .cell q.y.cell)]

private theorem addOps_declaredCopies (cfg : Config) (self : RegionIndex) (row : ℕ)
    (q : Point (AssignedCell Fp)) :
    regionDeclaredCopies (addOps cfg self row q) = addCopies cfg self row q :=
  rfl

/-- The incomplete-addition copies, retaining the exact order and any reflexive copies. -/
def innerRegionCopies (cfg : Config) (offset : ℕ) (self : RegionIndex) :
    List (DeclaredCopy Fp) :=
  addCopies cfg self (offset + 1) (processOut cfg self offset) ++
    rows (offset + 2) 82 fun _ row => addCopies cfg self row (accIn cfg self row)

private theorem regionDeclaredCopies_append (left right : RegionOperations Fp) :
    regionDeclaredCopies (left ++ right) = regionDeclaredCopies left ++ regionDeclaredCopies right :=
  List.filterMap_append

private theorem rows_empty (offset count : ℕ) :
    (rows (α := α) offset count fun _ _ => []) = [] := by
  unfold rows
  induction count with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ, List.flatten_cons, List.nil_append] using ih

private theorem witnessOps_declaredCopies (cfg : Config) (offset : ℕ) (windows : Windows) :
    regionDeclaredCopies (witnessOps cfg offset windows) = [] := by
  have project (n : ℕ) (f : Fin n → RegionOperation Fp)
      (hf : ∀ a, regionOperationDeclaredCopy? (f a) = none) :
      regionDeclaredCopies (List.ofFn f) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simpa only [List.ofFn_succ, regionDeclaredCopies, List.filterMap_cons_none, hf]
          using ih (fun i => f i.succ) (fun i => hf i.succ)
  rw [witnessOps, regionDeclaredCopies_append, project _ _ (fun _ => rfl),
    project _ _ (fun _ => rfl)]
  rfl

private theorem fixedOps_declaredCopies (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (self : RegionIndex) :
    regionDeclaredCopies (fixedOps B cfg offset self) = [] := by
  unfold fixedOps regionDeclaredCopies
  rw [filterMap_rows]
  exact rows_empty offset 85

/-- Only the 83 incomplete additions declare copies; none of their endpoints depends on
the fixed coefficients, scalar hints, or witness expressions. -/
theorem innerRegionReplay_declaredCopies (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (windows : Windows) (self : RegionIndex) :
    regionDeclaredCopies ((innerRegionReplay B cfg offset windows).operations self) =
      innerRegionCopies cfg offset self := by
  change regionDeclaredCopies (witnessOps cfg offset windows ++ fixedOps B cfg offset self ++
    windowOps B cfg windows offset 85 self) = _
  have projectRows (base count : ℕ) (body : ℕ → ℕ → RegionOperations Fp) :
      regionDeclaredCopies (rows base count body) =
        rows base count fun w row => regionDeclaredCopies (body w row) :=
    filterMap_rows _ base count body
  simp only [windowOps, regionDeclaredCopies_append, witnessOps_declaredCopies,
    fixedOps_declaredCopies, projectRows, addOps_declaredCopies, innerRegionCopies,
    show ∀ w row, regionDeclaredCopies (processOps B cfg windows w row) = [] from fun _ _ => rfl,
    List.nil_append, List.append_nil, Nat.reduceSub]

theorem innerRegion_declaredCopies (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (windows : Windows) (self : RegionIndex) :
    regionDeclaredCopies ((innerRegion B cfg offset windows).operations self) =
      innerRegionCopies cfg offset self := by
  rw [innerRegion_eq_replay, innerRegionReplay_declaredCopies]

private theorem innerRegionCopies_noConstant (cfg : Config) (offset : ℕ) (self : RegionIndex)
    (cell : Cell) (value : Fp) :
    (CopyEndpoint.cell cell, CopyEndpoint.constant value) ∉ innerRegionCopies cfg offset self := by
  simp only [innerRegionCopies, List.mem_append, rows, List.mem_flatten, List.mem_ofFn]
  simp [addCopies]

/-- The full-width inner multiplication makes no deferred constant requests. -/
theorem innerRegionReplay_constSites (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (windows : Windows) (self : RegionIndex) :
    constSites ((innerRegionReplay B cfg offset windows).operations self) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨cell, value⟩ h
  have hcopy := (mem_constSites_iff_declaredCopy _ cell value).1 h
  rw [innerRegionReplay_declaredCopies] at hcopy
  exact innerRegionCopies_noConstant cfg offset self cell value hcopy

theorem innerRegion_constSites (B : FixedBaseData) (cfg : Config) (offset : ℕ)
    (windows : Windows) (self : RegionIndex) :
    constSites ((innerRegion B cfg offset windows).operations self) = [] := by
  rw [innerRegion_eq_replay, innerRegionReplay_constSites]

private def resolveRound (px py qx qy sx sy tx ty : ℕ) (row source : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  [(px, row, sx, row), (py, row, sy, row), (qx, row, tx, source), (qy, row, ty, source)]

/-- Ordinary V1 copies of the full-width inner multiplication. Resolve the common region
start and column indices once, then replay the ordered row pattern. -/
def innerRegionResolvedCopies (columns : List ColRef) (cfg : Config) (start offset : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  let add := cfg.superConfig.addIncompleteConfig
  let complete := cfg.superConfig.addConfig
  let px := permIndex columns add.xP
  let py := permIndex columns add.yP
  let qx := permIndex columns add.xQR
  let qy := permIndex columns add.yQR
  let sx := permIndex columns complete.xP
  let sy := permIndex columns complete.yP
  resolveRound px py qx qy sx sy sx sy (start + (offset + 1)) (start + offset) ++
    rows (offset + 2) 82 fun _ row => resolveRound px py qx qy sx sy qx qy (start + row) (start + row)

theorem innerRegionCopies_resolve (columns : List ColRef) (starts : List ℕ)
    (cfg : Config) (offset : ℕ) (self : RegionIndex) :
    (innerRegionCopies cfg offset self).filterMap (resolveDeclared columns starts) =
      innerRegionResolvedCopies columns cfg (place starts self) offset := by
  simp only [innerRegionCopies, List.filterMap_append, filterMap_rows]
  rfl

end Zcash.Snark.Keygen.WindowProjection
