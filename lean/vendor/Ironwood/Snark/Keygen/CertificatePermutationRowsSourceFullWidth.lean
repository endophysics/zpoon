import Ironwood.Snark.Keygen.CertificatePermutationRowsSource
import Ironwood.Snark.Keygen.CertificateWindowProjectionAction

namespace Zcash.Snark.Keygen.PermutationRowsSource

open Halo2 Zcash.Circuits.Action
open Zcash.Circuits.Ecc.MulFixed (FixedBase)
open Zcash.Circuits (Fp)
open WindowProjectionAction

set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option pp.maxSteps 1600

private theorem fullWidthBlock (op : ℕ) (B : FixedBase) (input : Var UnconstrainedNat Fp)
    (self : RegionIndex)
    (h : (actionReducedOperations.drop op).take 1 = [fullWidthOperation B input self]) :
    sourceBlock op 1 = (WindowProjection.innerRegionResolvedCopies actionPermutationColumns
      actionConfig.eccConfig.mulFixedFull (Layout.place actionReducedRegionStarts self) 0, []) := by
  unfold sourceBlock
  rw [h]
  exact copyStreams_fullWidth _ _ _ _ _ _ _ _

theorem fullWidth271 : sourceBlock 271 1 = witnessBlock 503 332 129 0 :=
  (fullWidthBlock _ _ _ _ fullWidthOp271).trans (beq_iff_eq.mp (by decide +kernel))

theorem fullWidth286 : sourceBlock 286 1 = witnessBlock 1203 332 133 0 :=
  (fullWidthBlock _ _ _ _ fullWidthOp286).trans (beq_iff_eq.mp (by decide +kernel))

theorem fullWidth298 : sourceBlock 298 1 = witnessBlock 1545 332 136 0 :=
  (fullWidthBlock _ _ _ _ fullWidthOp298).trans (beq_iff_eq.mp (by decide +kernel))

theorem fullWidth336 : sourceBlock 336 1 = witnessBlock 1977 332 151 0 :=
  (fullWidthBlock _ _ _ _ fullWidthOp336).trans (beq_iff_eq.mp (by decide +kernel))

theorem fullWidth383 : sourceBlock 383 1 = witnessBlock 2392 332 165 0 :=
  (fullWidthBlock _ _ _ _ fullWidthOp383).trans (beq_iff_eq.mp (by decide +kernel))

end Zcash.Snark.Keygen.PermutationRowsSource
