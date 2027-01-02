import Ironwood.Arithmetic.CommitLagrange
import Ironwood.Snark.Keygen.CertificateMsm

/-! Reconnect bounded window checks to the exact monomial committer. -/

namespace Zcash.Snark.Keygen.CertificateMsm

open CompElliptic.Curves.Pasta.Fast NatKernel Zcash.Arithmetic

/-- The projections of every window are independently checked before the final
checkpoint is compared with the captured group element, including the blind. -/
theorem checkedCommit (basis : List P3) (coeffs : List ℕ) (blind expected : Projective.G)
    (windows : List P3) (total : P3) (hlen : windows.length = 32)
    (hwin : ∀ i : Fin 32, coords (window 8 i.val (coeffs.zip basis)) =
      coords (windows.getD i.val pid))
    (htotal : coords (recombine 8 windows) = coords total)
    (hpoint : toG total + blind = expected) :
    msmNatPre Msm.defaultWindow blind basis coeffs = expected := by
  have hw : ((List.range 32).map fun i => window 8 i (coeffs.zip basis)) = windows := by
    refine List.ext_getElem (by simp [hlen]) ?_
    intro i hi hj
    have hi' : i < 32 := by simpa using hi
    simpa only [List.getElem_map, List.getElem_range, List.getD_eq_getElem windows pid hj] using
      coords_injective (hwin ⟨i, hi'⟩)
  unfold msmNatPre
  change toG (msm 8 (coeffs.zip basis)) + blind = expected
  rw [msm_eq_recombine]
  change toG (recombine 8 ((List.range 32).map fun i => window 8 i (coeffs.zip basis))) + blind = expected
  rw [hw, coords_injective htotal, hpoint]

end Zcash.Snark.Keygen.CertificateMsm
