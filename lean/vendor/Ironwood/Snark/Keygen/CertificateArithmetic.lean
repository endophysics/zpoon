import Ironwood.Snark.Keygen.CertificateColumns.Lagrange01
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange02
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange03
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange04
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange05
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange06
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange07
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange08
import Ironwood.Snark.Keygen.CertificateColumns.Lagrange09
import Ironwood.Snark.Keygen.CertificateColumns.Fixed00
import Ironwood.Snark.Keygen.CertificateColumns.Fixed01
import Ironwood.Snark.Keygen.CertificateColumns.Fixed02
import Ironwood.Snark.Keygen.CertificateColumns.Fixed03
import Ironwood.Snark.Keygen.CertificateColumns.Fixed04
import Ironwood.Snark.Keygen.CertificateColumns.Fixed05
import Ironwood.Snark.Keygen.CertificateColumns.Fixed06
import Ironwood.Snark.Keygen.CertificateColumns.Fixed07
import Ironwood.Snark.Keygen.CertificateColumns.Fixed08
import Ironwood.Snark.Keygen.CertificateColumns.Fixed09
import Ironwood.Snark.Keygen.CertificateColumns.Fixed10
import Ironwood.Snark.Keygen.CertificateColumns.Fixed11
import Ironwood.Snark.Keygen.CertificateColumns.Fixed12
import Ironwood.Snark.Keygen.CertificateColumns.Fixed13
import Ironwood.Snark.Keygen.CertificateColumns.Fixed14
import Ironwood.Snark.Keygen.CertificateColumns.Fixed15
import Ironwood.Snark.Keygen.CertificateColumns.Fixed16
import Ironwood.Snark.Keygen.CertificateColumns.Fixed17
import Ironwood.Snark.Keygen.CertificateColumns.Fixed18
import Ironwood.Snark.Keygen.CertificateColumns.Fixed19
import Ironwood.Snark.Keygen.CertificateColumns.Fixed20
import Ironwood.Snark.Keygen.CertificateColumns.Fixed21
import Ironwood.Snark.Keygen.CertificateColumns.Fixed22
import Ironwood.Snark.Keygen.CertificateColumns.Fixed23
import Ironwood.Snark.Keygen.CertificateColumns.Fixed24
import Ironwood.Snark.Keygen.CertificateColumns.Fixed25
import Ironwood.Snark.Keygen.CertificateColumns.Fixed26
import Ironwood.Snark.Keygen.CertificateColumns.Fixed27
import Ironwood.Snark.Keygen.CertificateColumns.Fixed28
import Ironwood.Snark.Keygen.CertificateColumns.Permutation00
import Ironwood.Snark.Keygen.CertificateColumns.Permutation01
import Ironwood.Snark.Keygen.CertificateColumns.Permutation02
import Ironwood.Snark.Keygen.CertificateColumns.Permutation03
import Ironwood.Snark.Keygen.CertificateColumns.Permutation04
import Ironwood.Snark.Keygen.CertificateColumns.Permutation05
import Ironwood.Snark.Keygen.CertificateColumns.Permutation06
import Ironwood.Snark.Keygen.CertificateColumns.Permutation07
import Ironwood.Snark.Keygen.CertificateColumns.Permutation08
import Ironwood.Snark.Keygen.CertificateColumns.Permutation09
import Ironwood.Snark.Keygen.CertificateColumns.Permutation10
import Ironwood.Snark.Keygen.CertificateColumns.Permutation11
import Ironwood.Snark.Keygen.CertificateColumns.Permutation12
import Ironwood.Snark.Keygen.CertificateColumns.Permutation13
import Ironwood.Snark.Keygen.CertificateColumns.Permutation14

/-! Assemble the independently checked Action arithmetic columns, retaining the
exact fixture order and the full-domain monomial committer. The compiler row
bindings are separate; `Certificate` connects them to these scalar witnesses. -/

namespace Zcash.Snark.Keygen

open Zcash.Snark Zcash.Snark.Fixture Zcash.Arithmetic
open CompElliptic.Curves.Pasta

set_option maxRecDepth 10000 in
private theorem lagrangeAt (i : Fin 9) :
    commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis
      (lagrangeRow capturedURS.k (i.val + 1)) = (capturedUrsGLagrange.drop 1).getD i.val 0 := by
  fin_cases i
  · exact Lagrange01.checked
  · exact Lagrange02.checked
  · exact Lagrange03.checked
  · exact Lagrange04.checked
  · exact Lagrange05.checked
  · exact Lagrange06.checked
  · exact Lagrange07.checked
  · exact Lagrange08.checked
  · exact Lagrange09.checked

/-- The nonconstant rows of the exact captured Lagrange basis prefix. -/
theorem actionLagrangeTailChecked :
    (List.ofFn fun i : Fin (capturedUrsGLagrange.length - 1) =>
      commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis
        (lagrangeRow capturedURS.k (i.val + 1))) = capturedUrsGLagrange.drop 1 := by
  refine List.ext_getElem (by decide) fun i hi hj => ?_
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 hj]
  have hn : capturedUrsGLagrange.length - 1 = 9 := by decide
  exact lagrangeAt ⟨i, by rwa [List.length_ofFn, hn] at hi⟩

private def columnCommit : List Fp → G :=
  commitInvDftNatWith Fast.Msm.defaultWindow capturedURS.k capturedURS.w actionMonomialBasis

set_option maxRecDepth 10000 in
private theorem fixedAt (i : Fin 29) :
    columnCommit ((fixedScalarRows.getD i.val []).map fun n => (n : Fp)) =
      capturedFixedCommitments.getD i.val 0 := by
  fin_cases i
  · exact Fixed00.checked
  · exact Fixed01.checked
  · exact Fixed02.checked
  · exact Fixed03.checked
  · exact Fixed04.checked
  · exact Fixed05.checked
  · exact Fixed06.checked
  · exact Fixed07.checked
  · exact Fixed08.checked
  · exact Fixed09.checked
  · exact Fixed10.checked
  · exact Fixed11.checked
  · exact Fixed12.checked
  · exact Fixed13.checked
  · exact Fixed14.checked
  · exact Fixed15.checked
  · exact Fixed16.checked
  · exact Fixed17.checked
  · exact Fixed18.checked
  · exact Fixed19.checked
  · exact Fixed20.checked
  · exact Fixed21.checked
  · exact Fixed22.checked
  · exact Fixed23.checked
  · exact Fixed24.checked
  · exact Fixed25.checked
  · exact Fixed26.checked
  · exact Fixed27.checked
  · exact Fixed28.checked

set_option maxRecDepth 10000 in
private theorem permutationAt (i : Fin 15) :
    columnCommit ((permutationScalarRows.getD i.val []).map fun n => (n : Fp)) =
      capturedPermutationCommonCommitments.getD i.val 0 := by
  fin_cases i
  · exact Permutation00.checked
  · exact Permutation01.checked
  · exact Permutation02.checked
  · exact Permutation03.checked
  · exact Permutation04.checked
  · exact Permutation05.checked
  · exact Permutation06.checked
  · exact Permutation07.checked
  · exact Permutation08.checked
  · exact Permutation09.checked
  · exact Permutation10.checked
  · exact Permutation11.checked
  · exact Permutation12.checked
  · exact Permutation13.checked
  · exact Permutation14.checked

private theorem fieldRow_eq (row : List ℕ) :
    (row.map fun n => (n : Fp)) = row.map (fun n : ℕ => (n : Fp)) := by
  change List.map id (row.flatMap fun n : ℕ => [(n : Fp)]) = _
  rw [List.map_id, ← List.map_eq_flatMap]

private theorem map_columns_eq (commit : List Fp → G)
    (rows : List (List ℕ)) (points : List G) (n : ℕ)
    (hrows : rows.length = n) (hpoints : points.length = n)
    (h : ∀ i : Fin n, commit ((rows.getD i.val []).map fun a => (a : Fp)) =
      points.getD i.val 0) :
    (rows.map (List.map fun a : ℕ => (a : Fp))).map commit = points := by
  refine List.ext_getElem
    (by simpa only [List.length_map] using hrows.trans hpoints.symm) fun i hi hj => ?_
  have hi' : i < rows.length := by simpa only [List.length_map] using hi
  have hn : i < n := hrows ▸ hi'
  have hc := h ⟨i, hn⟩
  simp only [List.getD_eq_getElem _ [] hi', List.getD_eq_getElem _ 0 hj] at hc
  simpa only [List.getElem_map, fieldRow_eq] using hc

/-- All fixed-column witness rows yield the captured points, in column order. -/
theorem actionFixedCommitmentsChecked :
    (fixedScalarRows.map (List.map fun a : ℕ => (a : Fp))).map columnCommit =
      capturedFixedCommitments :=
  map_columns_eq columnCommit _ _ 29 (by decide) (by decide) fixedAt

/-- All permutation-column witness rows yield the captured points, in column order. -/
theorem actionPermutationCommitmentsChecked :
    (permutationScalarRows.map (List.map fun a : ℕ => (a : Fp))).map columnCommit =
      capturedPermutationCommonCommitments :=
  map_columns_eq columnCommit _ _ 15 (by decide) (by decide) permutationAt

end Zcash.Snark.Keygen
