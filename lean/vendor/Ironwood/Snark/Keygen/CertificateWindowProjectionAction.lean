import Ironwood.Snark.Keygen.CertificateConstantRowsOperations

namespace Zcash.Snark.Keygen.WindowProjectionAction

open Halo2 Zcash.Circuits.Action
open Zcash.Circuits.Ecc.MulFixed (FixedBase)
open Zcash.Circuits.Ecc.MulFixed.FullWidth (scalarWindows)
open Zcash.Circuits (Fp)
open Lean Elab Tactic Meta

-- Bypass elaborator reduction of the Action operation spine; kernel conversion still checks
-- the supplied equality in full.
elab "action_slice_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

/-- The window-chain operation with the real Action config and region index. -/
def fullWidthOperation (B : FixedBase) (input : Var UnconstrainedNat Fp)
    (self : RegionIndex) : Operation Fp :=
  .region "Full-width fixed-base mul (incomplete addition)"
    ((WindowProjection.innerRegionReplay B.toData actionConfig.eccConfig.mulFixedFull 0
      (scalarWindows input)).operations self)

set_option maxRecDepth 100000
set_option maxHeartbeats 600000

theorem fullWidthOp271 : (actionReducedOperations.drop 271).take 1 =
    [fullWidthOperation orchardBases.valueCommitR Circuit.hintWitnesses.rcv 268] := by
  action_slice_rfl

theorem fullWidthOp286 : (actionReducedOperations.drop 286).take 1 =
    [fullWidthOperation orchardBases.spendAuthG Circuit.hintWitnesses.alpha 280] := by
  action_slice_rfl

theorem fullWidthOp298 : (actionReducedOperations.drop 298).take 1 =
    [fullWidthOperation orchardBases.commitIvkR Circuit.hintWitnesses.rivk 290] := by
  action_slice_rfl

theorem fullWidthOp336 : (actionReducedOperations.drop 336).take 1 =
    [fullWidthOperation orchardBases.noteCommitR Circuit.hintWitnesses.rcmOld 328] := by
  action_slice_rfl

theorem fullWidthOp383 : (actionReducedOperations.drop 383).take 1 =
    [fullWidthOperation orchardBases.noteCommitR Circuit.hintWitnesses.rcmNew 375] := by
  action_slice_rfl

end Zcash.Snark.Keygen.WindowProjectionAction
