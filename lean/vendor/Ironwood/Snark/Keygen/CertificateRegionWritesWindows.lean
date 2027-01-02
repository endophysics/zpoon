import Ironwood.Snark.Keygen.CertificateRegionWritesSource
import Ironwood.Snark.Keygen.CertificateWindowProjectionAction
import Ironwood.Snark.Keygen.CertificateWindowFixedWrites

namespace Zcash.Snark.Keygen.RegionWritesSource

open Halo2 Zcash.Circuits Zcash.Circuits.Action
open Zcash.Circuits.Ecc.MulFixed (FixedBase)
open Zcash.Circuits.Ecc.MulFixed.FullWidth (scalarWindows)

set_option maxRecDepth 100000
set_option maxHeartbeats 600000

private theorem region266 : regionSlice 266 1 = [(266,
    (WindowProjectionRunningSum.shortReplay orchardBases.valueCommitV.toData
      actionConfig.eccConfig.mulFixedShort 0
      (.of 264 0 (actionConfig.advices 9))).operations 266)] := by
  action_slice_rfl

private theorem region275 : regionSlice 275 1 = [(275,
    (WindowProjectionRunningSum.baseReplay orchardBases.nullifierK.toData
      actionConfig.eccConfig.mulFixedBaseField 0
      (.of 274 0 actionConfig.addChipConfig.c)).operations 275)] := by
  action_slice_rfl

private def fullRegion (B : FixedBase) (input : Var UnconstrainedNat Fp)
    (self : ℕ) : ℕ × RegionOperations Fp :=
  (self, (WindowProjection.innerRegionReplay B.toData actionConfig.eccConfig.mulFixedFull 0
    (scalarWindows input)).operations self)

private theorem region268 : regionSlice 268 1 =
    [fullRegion orchardBases.valueCommitR Circuit.hintWitnesses.rcv 268] := by
  action_slice_rfl

private theorem region280 : regionSlice 280 1 =
    [fullRegion orchardBases.spendAuthG Circuit.hintWitnesses.alpha 280] := by
  action_slice_rfl

private theorem region290 : regionSlice 290 1 =
    [fullRegion orchardBases.commitIvkR Circuit.hintWitnesses.rivk 290] := by
  action_slice_rfl

private theorem region328 : regionSlice 328 1 =
    [fullRegion orchardBases.noteCommitR Circuit.hintWitnesses.rcmOld 328] := by
  action_slice_rfl

private theorem region375 : regionSlice 375 1 =
    [fullRegion orchardBases.noteCommitR Circuit.hintWitnesses.rcmNew 375] := by
  action_slice_rfl

theorem writes266 : sourceSlice 266 1 =
    windowFixedWrites orchardBases.valueCommitV.toData actionConfig.eccConfig.mulFixedShort.superConfig
      (Layout.place actionReducedRegionStarts 266) 0 22 := by
  rw [sourceSlice, region266, shortReplay_writes]

theorem writes275 : sourceSlice 275 1 =
    windowFixedWrites orchardBases.nullifierK.toData
      actionConfig.eccConfig.mulFixedBaseField.superConfig
      (Layout.place actionReducedRegionStarts 275) 0 85 := by
  rw [sourceSlice, region275, baseReplay_writes]

private def fullWrites (B : FixedBase) (self : ℕ) : List (Layout.FixedAssignment Fp) :=
  windowFixedWrites B.toData actionConfig.eccConfig.mulFixedFull.superConfig
    (Layout.place actionReducedRegionStarts self) 0 85

private theorem fullRegion_writes (B : FixedBase) (input : Var UnconstrainedNat Fp)
    (self : ℕ) (h : regionSlice self 1 = [fullRegion B input self]) :
    sourceSlice self 1 = fullWrites B self := by
  rw [sourceSlice, h, fullRegion, fullReplay_writes, fullWrites]

theorem writes268 : sourceSlice 268 1 = fullWrites orchardBases.valueCommitR 268 :=
  fullRegion_writes _ _ _ region268

theorem writes280 : sourceSlice 280 1 = fullWrites orchardBases.spendAuthG 280 :=
  fullRegion_writes _ _ _ region280

theorem writes290 : sourceSlice 290 1 = fullWrites orchardBases.commitIvkR 290 :=
  fullRegion_writes _ _ _ region290

theorem writes328 : sourceSlice 328 1 = fullWrites orchardBases.noteCommitR 328 :=
  fullRegion_writes _ _ _ region328

theorem writes375 : sourceSlice 375 1 = fullWrites orchardBases.noteCommitR 375 :=
  fullRegion_writes _ _ _ region375

end Zcash.Snark.Keygen.RegionWritesSource
