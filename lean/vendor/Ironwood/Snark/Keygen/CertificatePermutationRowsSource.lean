import Clean.Halo2.Compiler.CompiledCopies
import Ironwood.Circuits.Action.Shape
import Ironwood.Snark.Keygen.CertificateConstantRowsOperations
import Ironwood.Snark.Keygen.CertificatePermutationRowsCopies
import Ironwood.Snark.Keygen.CertificateWindowProjection

/-! Project the copy stream to its two ordered parts so each operation block can be
checked independently, without recomputing the V1 layout or reducing field payloads. -/

namespace Zcash.Snark.Keygen.PermutationRowsSource

open Halo2 Halo2.Layout Zcash.Circuits.Action
open Zcash.Circuits (Fp)

/-- The compiler's order: instance first, then advice, then the equality-enabled fixed columns. -/
def actionPermutationColumns : List ColRef :=
  [.instance 0, .advice 0, .advice 1, .advice 2, .advice 3, .advice 4,
   .advice 5, .advice 6, .advice 7, .advice 8, .advice 9, .fixed 3,
   .fixed 8, .fixed 9, .fixed 10]

theorem actionPermutationColumns_eq :
    permColsOf (TopLevelCompilation.constraintSystem actionFormalCircuit) = actionPermutationColumns := by
  unfold Layout.permColsOf TopLevelCompilation.constraintSystem actionFormalCircuit actionPermutationColumns
  simp only [Circuit.circuit]
  configure_norm

abbrev Copy := ℕ × ℕ × ℕ × ℕ
abbrev CopyStreams := List Copy × List (ℕ × ℕ)

def copyStreams {F : Type} (columns : List ColRef) (starts : List ℕ)
    (ops : Operations F) : CopyStreams :=
  ((operationDeclaredCopies ops).filterMap (resolveDeclared columns starts),
    (operationConstSites ops).map fun (cell, _) => resolveCell columns starts cell)

def joinStreams (left right : CopyStreams) : CopyStreams :=
  (left.1 ++ right.1, left.2 ++ right.2)

private theorem operationConstSites_append {F : Type} (left right : Operations F) :
    operationConstSites (left ++ right) = operationConstSites left ++ operationConstSites right := by
  induction left with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [operationConstSites, ih, List.append_assoc]

theorem copyStreams_append {F : Type} (columns : List ColRef) (starts : List ℕ)
    (left right : Operations F) :
    copyStreams columns starts (left ++ right) =
      joinStreams (copyStreams columns starts left) (copyStreams columns starts right) := by
  simp [copyStreams, joinStreams, operationDeclaredCopies, operationConstSites_append]

theorem copyStreams_fullWidth (columns : List ColRef) (starts : List ℕ) (name : String)
    (B : Zcash.Circuits.Ecc.MulFixed.FixedBaseData)
    (cfg : Zcash.Circuits.Ecc.MulFixed.FullWidth.Config) (offset : ℕ)
    (windows : Vector (Witgen.MOver Fp (AssignedCell Fp) (FExpr Fp)) 85) (self : RegionIndex) :
    copyStreams columns starts
      [.region name ((WindowProjection.innerRegionReplay B cfg offset windows).operations self)] =
        (WindowProjection.innerRegionResolvedCopies columns cfg (place starts self) offset, []) := by
  simp only [copyStreams, operationDeclaredCopies, operationConstSites, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, WindowProjection.innerRegionReplay_declaredCopies,
    WindowProjection.innerRegionReplay_constSites, List.map_nil,
    WindowProjection.innerRegionCopies_resolve]

def copiesFromPositions {F : Type} (columns : List ColRef) (starts : List ℕ)
    (ops : Operations F) (coordinates : List (ℕ × ℕ)) : List Copy :=
  let streams := copyStreams columns starts ops
  streams.1 ++ (streams.2.zip coordinates).map fun (cell, column, row) =>
    (permIndex columns (ColRef.toAny (.fixed column)), row, cell.1, cell.2)

/-- The compiler resolves declared copies and defers constants in the same order as
these two streams. It does not read the field representative in an allocation entry. -/
theorem copyList_eq_copiesFromPositions {F : Type}
    (columns : List ColRef) (starts : List ℕ) (ops : Operations F)
    (constants : List (ℕ × ℕ × ℕ)) :
    V1.copyList columns starts ops constants =
      copiesFromPositions columns starts ops (constants.map Prod.snd) := by
  change (V1.go columns starts ops constants).1.1 ++
    (V1.go columns starts ops constants).1.2 = _
  rw [V1_go_fst_eq, (V1_go_snd_eq columns starts ops constants).1]
  simp only [copiesFromPositions, copyStreams, List.zip_map, List.map_map, Function.comp_def]
  rfl

def copyWitnessTargets : List (ℕ × ℕ) :=
  (PermutationRowsWitness.copies.drop 2822).map fun (_, _, column, row) => (column, row)

def sourceBlock (offset count : ℕ) : CopyStreams :=
  copyStreams actionPermutationColumns actionReducedRegionStarts
    ((actionReducedOperations.drop offset).take count)

theorem sourceBlock_add (offset first second : ℕ) :
    sourceBlock offset (first + second) =
      joinStreams (sourceBlock offset first) (sourceBlock (offset + first) second) := by
  simp only [sourceBlock, List.take_add, List.drop_drop, copyStreams_append]

def witnessBlock (declaredAt declaredCount constantsAt constantsCount : ℕ) : CopyStreams :=
  ((PermutationRowsWitness.copies.drop declaredAt).take declaredCount,
    (copyWitnessTargets.drop constantsAt).take constantsCount)

theorem witnessBlock_add (declaredAt left right constantsAt leftConstants rightConstants : ℕ) :
    witnessBlock declaredAt (left + right) constantsAt (leftConstants + rightConstants) =
      joinStreams (witnessBlock declaredAt left constantsAt leftConstants)
        (witnessBlock (declaredAt + left) right (constantsAt + leftConstants) rightConstants) := by
  simp only [witnessBlock, joinStreams, List.take_add, List.drop_drop]

theorem sourceBlock_join {offset first second declaredAt left right constantsAt leftConstants
    rightConstants : ℕ}
    (hleft : sourceBlock offset first = witnessBlock declaredAt left constantsAt leftConstants)
    (hright : sourceBlock (offset + first) second =
      witnessBlock (declaredAt + left) right (constantsAt + leftConstants) rightConstants) :
    sourceBlock offset (first + second) =
      witnessBlock declaredAt (left + right) constantsAt (leftConstants + rightConstants) :=
  (sourceBlock_add offset first second).trans
    ((congrArg₂ joinStreams hleft hright).trans
      (witnessBlock_add declaredAt left right constantsAt leftConstants rightConstants).symm)

end Zcash.Snark.Keygen.PermutationRowsSource
