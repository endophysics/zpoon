import Ironwood.Circuits.Ecc.MulFixed.Short
import Ironwood.Circuits.Ecc.MulFixed.BaseFieldElem
import Ironwood.Snark.Keygen.CertificateWindowProjection

/-! Exact linear replay for the strict running-sum variants of the fixed-base window chain. -/
namespace Zcash.Snark.Keygen.WindowProjectionRunningSum

open Halo2 Halo2.Layout Zcash.Circuits Zcash.Circuits.Ecc
open Zcash.Circuits.Ecc.MulFixed (FixedBaseData)
open Zcash.Circuits.DecomposeRunningSum (copyDecompose)

private def processOut (cfg : MulFixed.Config) (self : RegionIndex) (row : ℕ) :
    Point (AssignedCell Fp) := ⟨.of self row cfg.addConfig.xP, .of self row cfg.addConfig.yP⟩

private def accIn (cfg : MulFixed.Config) (self : RegionIndex) (row : ℕ) :
    Point (AssignedCell Fp) :=
  ⟨.of self row cfg.addIncompleteConfig.xQR, .of self row cfg.addIncompleteConfig.yQR⟩

private def addOps (cfg : MulFixed.Config) (self : RegionIndex) (row : ℕ)
    (q : Point (AssignedCell Fp)) : RegionOperations Fp :=
  (AddIncomplete.add.synthesize cfg.addIncompleteConfig row
    ⟨processOut cfg self row, q⟩).operations self

private def rows {α : Type} (offset count : ℕ) (body : ℕ → ℕ → List α) : List α :=
  (List.ofFn fun i : Fin count => body i.val (offset + i.val)).flatten

private theorem loop_operations (offset count : ℕ) (body : ℕ → ℕ → RegionCircuit Fp Unit)
    (self : RegionIndex) :
    (RegionCircuit.forRange' offset 1 count body).operations self =
      rows offset count fun w row => (body w row).operations self := by
  simp only [RegionCircuit.forRange'_operations, rows, Nat.mul_one]

private def windowOps (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp) (cfg : MulFixed.Config)
    (alpha : AssignedCell Fp) (offset count : ℕ) (self : RegionIndex) : RegionOperations Fp :=
  let process w row := (MulFixed.processWindow B tbl cfg alpha w row).operations self
  process 0 offset ++ process 1 (offset + 1) ++
    addOps cfg self (offset + 1) (processOut cfg self offset) ++
    rows (offset + 2) (count - 3) (fun w row =>
      process (w + 2) row ++ addOps cfg self row (accIn cfg self row)) ++
    process (count - 1) (offset + (count - 1))

private theorem processWindow_output (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp)
    (cfg : MulFixed.Config) (alpha : AssignedCell Fp) (w row : ℕ) (self : RegionIndex) :
    (MulFixed.processWindow B tbl cfg alpha w row).output self = processOut cfg self row := rfl

private theorem windowChain_operations (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp)
    (cfg : MulFixed.Config) (alpha : AssignedCell Fp) (offset count : ℕ) (self : RegionIndex) :
    (MulFixed.windowChain cfg (MulFixed.processWindow B tbl cfg alpha) offset count).operations self =
      windowOps B tbl cfg alpha offset count self := by
  simp only [MulFixed.windowChain, MulFixed.windowChainStep, windowOps, loop_operations,
    RegionCircuit.operations_bind, RegionCircuit.operations_pure,
    operations_cellAt, output_cellAt, processWindow_output, FormalRegionCircuit.call_operations,
    addOps, accIn, List.nil_append, List.append_nil, List.append_assoc]

private def fixedOps (B : FixedBaseData) (cfg : MulFixed.Config) (offset count : ℕ)
    (self : RegionIndex) : RegionOperations Fp :=
  rows offset count fun w row =>
    (MulFixed.fixedConstantsWindow (MulFixed.coordsGate cfg) B cfg w row).operations self

private theorem fixedConstantsLoop_operations (B : FixedBaseData) (cfg : MulFixed.Config)
    (offset count : ℕ) (self : RegionIndex) :
    (MulFixed.fixedConstantsLoop (MulFixed.coordsGate cfg) B cfg offset count).operations self =
      fixedOps B cfg offset count self := by
  rw [MulFixed.fixedConstantsLoop, loop_operations]
  rfl

private def decomposeOps (cfg : DecomposeRunningSum.Config) (alpha : AssignedCell Fp)
    (offset count : ℕ) (self : RegionIndex) : RegionOperations Fp :=
  (copyAdvice alpha cfg.z offset).operations self ++
    rows offset count (fun _ row => [.enableGate (DecomposeRunningSum.rangeCheckGate 3 cfg) row]) ++
    rows offset count (fun w row => [.assignAdvice cfg.z (row + 1)
      (DecomposeRunningSum.zWitness 3 (w + 1) alpha)]) ++
    [.constrainConstant (.of self (offset + count) cfg.z) 0]

private theorem copyDecompose_operations (cfg : DecomposeRunningSum.Config) (alpha : AssignedCell Fp)
    (offset count : ℕ) (self : RegionIndex) :
    ((copyDecompose 3 count).call cfg offset ⟨alpha⟩).operations self =
      decomposeOps cfg alpha offset count self := by
  simp only [FormalRegionCircuit.call_operations, copyDecompose, DecomposeRunningSum.body,
    DecomposeRunningSum.enableLoop, DecomposeRunningSum.assignLoop, decomposeOps, loop_operations,
    RegionCircuit.operations_bind, RegionCircuit.operations_pure, operations_cellAt, output_cellAt,
    operations_enable, operations_assignAdvice, operations_constrainConstant, operations_cellVec,
    List.nil_append, List.append_nil, List.append_assoc]
  rfl

private def commonOps (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp) (cfg : MulFixed.Config)
    (alpha : AssignedCell Fp) (offset count : ℕ) (self : RegionIndex) : RegionOperations Fp :=
  decomposeOps cfg.runningSumConfig alpha offset count self ++
    fixedOps B cfg offset count self ++ windowOps B tbl cfg alpha offset count self

/-- The base-field wrapper, retaining the witness programs and assignments verbatim. -/
def baseReplay (B : FixedBaseData) (cfg : MulFixed.BaseFieldElem.Config) (offset : ℕ)
    (alpha : AssignedCell Fp) : RegionCircuit Fp (MulFixed.BaseFieldElem.InnerOut (AssignedCell Fp)) :=
  fun self =>
    (⟨accIn cfg.superConfig self (offset + 84), processOut cfg.superConfig self (offset + 84),
      Vector.ofFn fun j => .of self (offset + j.val) cfg.superConfig.runningSumConfig.z⟩,
     commonOps B (MulFixed.windowPoint B.point) cfg.superConfig alpha offset 85 self)

/-- The short wrapper uses the same replay with its own window table and width. -/
def shortReplay (B : FixedBaseData) (cfg : MulFixed.Short.Config) (offset : ℕ)
    (alpha : AssignedCell Fp) : RegionCircuit Fp (MulFixed.Short.InnerOut (AssignedCell Fp)) :=
  fun self =>
    (⟨accIn cfg.superConfig self (offset + 21), processOut cfg.superConfig self (offset + 21),
      Vector.ofFn fun j => .of self (offset + j.val) cfg.superConfig.runningSumConfig.z⟩,
     commonOps B (MulFixed.Short.windowPoint B.point) cfg.superConfig alpha offset 22 self)

private theorem windowChain_output (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp)
    (cfg : MulFixed.Config) (alpha : AssignedCell Fp) (offset count : ℕ) (self : RegionIndex) :
    (MulFixed.windowChain cfg (MulFixed.processWindow B tbl cfg alpha) offset count).output self =
      (accIn cfg self (offset + (count - 1)), processOut cfg self (offset + (count - 1))) := by
  simp only [MulFixed.windowChain, RegionCircuit.output_bind, RegionCircuit.output_pure,
    output_cellAt, processWindow_output, accIn]

theorem baseInnerRegion_eq_replay (B : FixedBaseData) (cfg : MulFixed.BaseFieldElem.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) :
    MulFixed.BaseFieldElem.innerRegion B cfg offset alpha = baseReplay B cfg offset alpha := by
  funext self
  apply Prod.ext
  · change (MulFixed.BaseFieldElem.innerRegion B cfg offset alpha).output self = _
    simp only [MulFixed.BaseFieldElem.innerRegion, RegionCircuit.output_bind,
      RegionCircuit.output_pure, FormalRegionCircuit.call_output,
      DecomposeRunningSum.copyDecompose_output, windowChain_output, Nat.reduceSub]
    rfl
  · change (MulFixed.BaseFieldElem.innerRegion B cfg offset alpha).operations self = _
    rw [MulFixed.BaseFieldElem.innerRegion_operations_eq, copyDecompose_operations,
      fixedConstantsLoop_operations, windowChain_operations]
    rfl

theorem shortInnerRegion_eq_replay (B : FixedBaseData) (cfg : MulFixed.Short.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) :
    MulFixed.Short.innerRegion B cfg offset alpha = shortReplay B cfg offset alpha := by
  funext self
  apply Prod.ext
  · change (MulFixed.Short.innerRegion B cfg offset alpha).output self = _
    simp only [MulFixed.Short.innerRegion, RegionCircuit.output_bind,
      RegionCircuit.output_pure, FormalRegionCircuit.call_output,
      DecomposeRunningSum.copyDecompose_output, windowChain_output, Nat.reduceSub]
    rfl
  · change (MulFixed.Short.innerRegion B cfg offset alpha).operations self = _
    simp only [MulFixed.Short.innerRegion, RegionCircuit.operations_bind,
      RegionCircuit.operations_pure, List.append_nil,
      copyDecompose_operations, fixedConstantsLoop_operations, windowChain_operations]
    rfl

private theorem copies_append (left right : RegionOperations Fp) :
    regionDeclaredCopies (left ++ right) = regionDeclaredCopies left ++ regionDeclaredCopies right :=
  List.filterMap_append

private theorem projectRows {α β : Type} (f : α → Option β) (offset count : ℕ)
    (body : ℕ → ℕ → List α) :
    (rows offset count body).filterMap f =
      rows offset count fun w row => (body w row).filterMap f := by
  have project (chunks : List (List α)) :
      chunks.flatten.filterMap f = (chunks.map (List.filterMap f)).flatten := by
    induction chunks with
    | nil => rfl
    | cons h t ih => simp only [List.flatten_cons, List.map_cons, List.filterMap_append, ih]
  simp only [rows, project, List.map_ofFn]
  rfl

private theorem emptyRows {α : Type} (offset count : ℕ) :
    (rows (α := α) offset count fun _ _ => []) = [] := by
  unfold rows
  induction count with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ, List.flatten_cons, List.nil_append] using ih

private def addCopies (cfg : MulFixed.Config) (self : RegionIndex) (row : ℕ)
    (q : Point (AssignedCell Fp)) : List (DeclaredCopy Fp) :=
  let add := cfg.addIncompleteConfig
  let p := processOut cfg self row
  [(.cell (.of self row add.xP), .cell p.x.cell),
   (.cell (.of self row add.yP), .cell p.y.cell),
   (.cell (.of self row add.xQR), .cell q.x.cell),
   (.cell (.of self row add.yQR), .cell q.y.cell)]

/-- One input copy, the strict terminal zero, and four copies for each
incomplete addition. None of the coefficient values enter this projection. -/
def innerCopies (cfg : MulFixed.Config) (offset count : ℕ) (alpha : AssignedCell Fp)
    (self : RegionIndex) : List (DeclaredCopy Fp) :=
  [(.cell (.of self offset cfg.runningSumConfig.z), .cell alpha.cell),
   (.cell (.of self (offset + count) cfg.runningSumConfig.z), .constant 0)] ++
    addCopies cfg self (offset + 1) (processOut cfg self offset) ++
    rows (offset + 2) (count - 3) fun _ row => addCopies cfg self row (accIn cfg self row)

private theorem commonCopies (B : FixedBaseData) (tbl : ℕ → ℕ → Point Fp)
    (cfg : MulFixed.Config) (alpha : AssignedCell Fp) (offset count : ℕ) (self : RegionIndex) :
    regionDeclaredCopies (commonOps B tbl cfg alpha offset count self) =
      innerCopies cfg offset count alpha self := by
  have project (i n : ℕ) (body : ℕ → ℕ → RegionOperations Fp) :
      regionDeclaredCopies (rows i n body) =
        rows i n fun w row => regionDeclaredCopies (body w row) := projectRows _ _ _ _
  have none (i n : ℕ) (body : ℕ → ℕ → RegionOperations Fp)
      (no : ∀ w row, regionDeclaredCopies (body w row) = []) :
      regionDeclaredCopies (rows i n body) = [] := by
    simp only [project, no, emptyRows]
  have strict : regionDeclaredCopies (decomposeOps cfg.runningSumConfig alpha offset count self) =
      [(.cell (.of self offset cfg.runningSumConfig.z), .cell alpha.cell),
       (.cell (.of self (offset + count) cfg.runningSumConfig.z), .constant 0)] := by
    unfold decomposeOps
    simp only [copies_append]
    rw [none _ _ _ (fun _ _ => rfl), none _ _ _ (fun _ _ => rfl)]
    rfl
  have fixed : regionDeclaredCopies (fixedOps B cfg offset count self) = [] :=
    none _ _ _ (fun _ _ => rfl)
  have process (w row) :
      regionDeclaredCopies ((MulFixed.processWindow B tbl cfg alpha w row).operations self) = [] := rfl
  have add (row q) : regionDeclaredCopies (addOps cfg self row q) = addCopies cfg self row q := rfl
  simp only [commonOps, windowOps, copies_append, innerCopies, strict, fixed, project, process,
    add, List.nil_append, List.append_nil, List.append_assoc]

theorem shortReplay_declaredCopies (B : FixedBaseData) (cfg : MulFixed.Short.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) (self : RegionIndex) :
    regionDeclaredCopies ((shortReplay B cfg offset alpha).operations self) =
      innerCopies cfg.superConfig offset 22 alpha self :=
  commonCopies B (MulFixed.Short.windowPoint B.point) _ _ _ _ _

theorem baseReplay_declaredCopies (B : FixedBaseData) (cfg : MulFixed.BaseFieldElem.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) (self : RegionIndex) :
    regionDeclaredCopies ((baseReplay B cfg offset alpha).operations self) =
      innerCopies cfg.superConfig offset 85 alpha self :=
  commonCopies B (MulFixed.windowPoint B.point) _ _ _ _ _

private def constantSite : DeclaredCopy Fp → Option (Cell × Fp)
  | (.cell c, .constant value) => some (c, value)
  | _ => none

private theorem sites (ops : RegionOperations Fp) :
    constSites ops = (regionDeclaredCopies ops).filterMap constantSite := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    cases op <;> simp only [constSites, ih, regionDeclaredCopies, List.filterMap_cons,
      regionOperationDeclaredCopy?, constantSite]

private theorem innerSites (cfg : MulFixed.Config) (offset count : ℕ)
    (alpha : AssignedCell Fp) (self : RegionIndex) :
    (innerCopies cfg offset count alpha self).filterMap constantSite =
      [(.of self (offset + count) cfg.runningSumConfig.z, 0)] := by
  simp only [innerCopies, List.filterMap_append, projectRows]
  rw [show rows (offset + 2) (count - 3) (fun _ row =>
    (addCopies cfg self row (accIn cfg self row)).filterMap constantSite) = [] from emptyRows _ _]
  rfl

theorem shortReplay_constSites (B : FixedBaseData) (cfg : MulFixed.Short.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) (self : RegionIndex) :
    constSites ((shortReplay B cfg offset alpha).operations self) =
      [(.of self (offset + 22) cfg.superConfig.runningSumConfig.z, 0)] := by
  rw [sites, shortReplay_declaredCopies, innerSites]

theorem baseReplay_constSites (B : FixedBaseData) (cfg : MulFixed.BaseFieldElem.Config)
    (offset : ℕ) (alpha : AssignedCell Fp) (self : RegionIndex) :
    constSites ((baseReplay B cfg offset alpha).operations self) =
      [(.of self (offset + 85) cfg.superConfig.runningSumConfig.z, 0)] := by
  rw [sites, baseReplay_declaredCopies, innerSites]

end Zcash.Snark.Keygen.WindowProjectionRunningSum
