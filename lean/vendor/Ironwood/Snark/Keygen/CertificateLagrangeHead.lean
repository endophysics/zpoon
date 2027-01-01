import Ironwood.Arithmetic.CommitLagrange
import Ironwood.Snark.Keygen.CertificateLagrangeHeadData
import Ironwood.Snark.Fixtures.SingleAction.Honest.Fixture

/-! The captured zero-index Lagrange basis point by a checked constant-coefficient MSM. -/

namespace Zcash.Snark.Keygen

open Zcash.Snark.Fixture Zcash.Arithmetic CompElliptic.Curves.Pasta
open Fast.NatKernel Fast.Projective.PVes

private def project (g : G) : P3 := ofPVes (ofAffine g)

/-- The projective accumulator computes a group sum, even when some inputs or
intermediate sums are the identity. -/
private theorem foldPadd_spec (ps : List P3) (a : P3)
    (ha : Valid (toPVes a)) (hp : ∀ p ∈ ps, Valid (toPVes p)) :
    Valid (toPVes (ps.foldl padd a)) ∧
      toG (ps.foldl padd a) = toG a + (ps.map toG).sum := by
  induction ps generalizing a with
  | nil => simp [ha]
  | cons p ps ih =>
    have hp' := hp p (List.mem_cons_self ..)
    have hadd : Valid (toPVes (padd a p)) := toPVes_padd a p ▸ valid_padd ha hp'
    obtain ⟨hv, heq⟩ := ih (padd a p) hadd fun q hq => hp q (List.mem_cons_of_mem _ hq)
    refine ⟨hv, ?_⟩
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, toG, toPVes_padd,
      toAffine_padd ha hp', add_assoc] using heq

private theorem foldPadd_pid_spec (ps : List P3) (hp : ∀ p ∈ ps, Valid (toPVes p)) :
    Valid (toPVes (ps.foldl padd pid)) ∧
      toG (ps.foldl padd pid) = (ps.map toG).sum := by
  have h := foldPadd_spec ps pid (toPVes_pid ▸ valid_pid) hp
  simpa only [toG, toPVes_pid, toAffine_pid, zero_add] using h

private def summed (gs : List G) : P3 := (gs.map project).foldl padd pid

private theorem summed_spec (gs : List G) :
    Valid (toPVes (summed gs)) ∧ toG (summed gs) = gs.sum := by
  have hv : ∀ p ∈ gs.map project, Valid (toPVes p) := by
    intro p hp
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hp
    exact valid_toPVes_ofPVes_ofAffine g
  simpa only [summed, List.map_map, Function.comp_def, project,
    toG_ofPVes_ofAffine, List.map_id'] using foldPadd_pid_spec (gs.map project) hv

private theorem sum_flatten (gs : List (List G)) :
    (gs.map List.sum).sum = gs.flatten.sum := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append, ih]

private theorem flatten_blocks {α : Type} (gs : List α) (width count : ℕ) :
    ((List.range count).map (fun i => (gs.drop (i * width)).take width)).flatten =
      gs.take (count * width) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]
    simp

/-- Read the densely captured coordinates in order, rather than looking each point
up again in the fixture's list of named point references. -/
private def streamedBasis : List G := (capturedPointCoordinates.take 2048).map mkVestaPoint

set_option maxRecDepth 10000 in
private theorem streamedBasis_eq : streamedBasis = capturedUrsG := by
  have href : capturedUrsG = (List.range 2048).map capturedPoint := rfl
  have hlen : 2048 ≤ capturedPointCoordinates.length := by decide +kernel
  rw [href]
  refine List.ext_getElem (by simp [streamedBasis, Nat.min_eq_left hlen]) fun i hi hi' => ?_
  simp only [streamedBasis, List.getElem_map, List.getElem_take, List.getElem_range,
    capturedPoint, capturedPoints]
  have hi2048 : i < 2048 := by simpa only [List.length_map, List.length_range] using hi'
  rw [List.getD_eq_getElem _ 0 (by
    simp only [List.length_map]
    exact hi2048.trans_le hlen), List.getElem_map]

private def basisBlock (i : ℕ) : List G := (streamedBasis.drop (i * 32)).take 32

private def basisSums : List P3 := ((List.range 64).map basisBlock).map summed

private def basisSum : P3 := basisSums.foldl padd pid

set_option maxRecDepth 10000 in
private theorem basisLength : capturedUrsG.length = 2 ^ capturedURS.k := by decide +kernel

private theorem basisSum_spec : Valid (toPVes basisSum) ∧ toG basisSum = capturedUrsG.sum := by
  have h := foldPadd_pid_spec basisSums (by
    intro p hp
    obtain ⟨gs, -, rfl⟩ := List.mem_map.mp hp
    exact (summed_spec gs).1)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    (basisSums.map toG).sum = (((List.range 64).map basisBlock).map List.sum).sum := by
      simp only [basisSums, List.map_map, Function.comp_def, (summed_spec _).2]
    _ = capturedUrsG.sum := by
      rw [sum_flatten]
      unfold basisBlock
      rw [flatten_blocks, streamedBasis_eq, List.take_of_length_le (show _ ≤ 64 * 32 from basisLength.le)]

private def coordinates (p : P3) : ℕ × ℕ × ℕ := (p.x, p.y, p.z)

private theorem coordinates_injective : Function.Injective coordinates := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [coordinates, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem block_eq (i : Fin 64) :
    coordinates (summed (basisBlock i.val)) = coordinates ActionLagrangeHeadData.blocks[i.val]! := by
  fin_cases i <;> decide +kernel

private theorem basisSums_eq : basisSums = ActionLagrangeHeadData.blocks.toList := by
  refine List.ext_getElem (by decide +kernel) fun i hi hi' => ?_
  have hi64 : i < 64 := by simpa only [basisSums, List.length_map, List.length_range] using hi
  have hiArr : i < ActionLagrangeHeadData.blocks.size := by simpa only [Array.length_toList] using hi'
  have h := block_eq ⟨i, hi64⟩
  rw [getElem!_pos ActionLagrangeHeadData.blocks i hiArr] at h
  apply coordinates_injective
  simpa only [basisSums, List.getElem_map, List.getElem_range, Array.getElem_toList] using h

set_option maxRecDepth 10000 in
private theorem basisSum_eq : basisSum = ActionLagrangeHeadData.total := by
  unfold basisSum
  rw [basisSums_eq]
  apply coordinates_injective
  decide +kernel

private def scale : ℕ := ((2048 : Fp)⁻¹).val

set_option maxRecDepth 10000 in
private theorem computedHead_eq :
    toG (pnsmul scale ActionLagrangeHeadData.total) = capturedPoint 2050 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem basis_eq : List.ofFn capturedURS.g = capturedUrsG := by
  refine List.ext_getElem ((List.length_ofFn).trans basisLength.symm) fun i _ hi' => ?_
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem capturedUrsG 0 hi'

private theorem constRow_commitment (gs : List G) (a : Fp) :
    Fast.Msm.commitLagrangeSpec 0 gs (List.replicate gs.length a) = a.val • gs.sum := by
  have hgs : (List.range gs.length).map (fun i => gs.getD i 0) = gs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simpa only [List.getElem_map, List.getElem_range] using List.getD_eq_getElem gs 0 hi
  have hsum : ∀ xs : List G, (xs.map (fun g => a.val • g)).sum = a.val • xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, nsmul_add, ih]
  simp only [Fast.Msm.commitLagrangeSpec, List.length_replicate, add_zero]
  rw [List.map_congr_left (g := fun i => a.val • gs.getD i 0) (by
    intro i hi
    rw [List.getD_eq_getElem _ 0 (by simpa using List.mem_range.mp hi), List.getElem_replicate])]
  change ((List.range gs.length).map ((fun g => a.val • g) ∘ (fun i => gs.getD i 0))).sum =
    a.val • gs.sum
  rw [← List.map_map, hgs, hsum]

/-- The full-domain monomial commitment at Lagrange index zero. The constant row
uses one group sum followed by one scalar multiplication rather than an MSM of
2048 copies of the same scalar. -/
theorem actionLagrangeHead_eq :
    Fast.Msm.commitLagrangeSpec 0 (List.ofFn capturedURS.g) (lagrangeRow capturedURS.k 0) =
      capturedPoint 2050 := by
  have hrow : lagrangeRow capturedURS.k 0 =
      List.replicate capturedUrsG.length ((2048 : Fp)⁻¹) := by
    rw [basisLength]
    simp only [lagrangeRow, Nat.zero_mul, pow_zero, mul_one]
    change (List.range (2 ^ capturedURS.k)).map (Function.const ℕ ((2048 : Fp)⁻¹)) = _
    rw [List.map_const, List.length_range]
  rw [basis_eq, hrow, constRow_commitment]
  have h := basisSum_spec
  rw [basisSum_eq] at h
  calc
    _ = toG (pnsmul scale ActionLagrangeHeadData.total) := by
      exact ((pnsmul_spec h.1 scale (val_lt_two_pow_256 _)).2.trans
        (congrArg (scale • ·) h.2)).symm
    _ = capturedPoint 2050 := computedHead_eq

end Zcash.Snark.Keygen
