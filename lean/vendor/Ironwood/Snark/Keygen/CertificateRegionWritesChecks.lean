import Ironwood.Snark.Keygen.CertificateRegionWritesData
import Ironwood.Snark.Keygen.CertificateRegionWritesWindows

namespace Zcash.Snark.Keygen.RegionWritesSource

open RegionWritesData

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option pp.maxSteps 1600

local macro "check_block" : tactic =>
  `(tactic| exact eq_cast_of_values_eq _ _ (beq_iff_eq.mp (by decide +kernel)))

theorem block0_eq : sourceBlock 0 = block0.map castWrite := by check_block
theorem block1_eq : sourceBlock 1 = block1.map castWrite := by check_block
theorem block2_eq : sourceBlock 2 = block2.map castWrite := by check_block
theorem block3_eq : sourceBlock 3 = block3.map castWrite := by check_block
theorem block4_eq : sourceBlock 4 = block4.map castWrite := by check_block
theorem block5_eq : sourceBlock 5 = block5.map castWrite := by check_block
theorem block6_eq : sourceBlock 6 = block6.map castWrite := by check_block
theorem block7_eq : sourceBlock 7 = block7.map castWrite := by check_block
theorem block8_eq : sourceBlock 8 = block8.map castWrite := by check_block
theorem block9_eq : sourceBlock 9 = block9.map castWrite := by check_block
theorem block10_eq : sourceBlock 10 = block10.map castWrite := by check_block
theorem block11_eq : sourceBlock 11 = block11.map castWrite := by check_block
theorem block12_eq : sourceBlock 12 = block12.map castWrite := by check_block
theorem block13_eq : sourceBlock 13 = block13.map castWrite := by check_block
theorem block14_eq : sourceBlock 14 = block14.map castWrite := by check_block
theorem block15_eq : sourceBlock 15 = block15.map castWrite := by check_block
theorem block19_eq : sourceBlock 19 = block19.map castWrite := by check_block
theorem block21_eq : sourceBlock 21 = block21.map castWrite := by check_block
theorem block22_eq : sourceBlock 22 = block22.map castWrite := by check_block
theorem block24_eq : sourceBlock 24 = block24.map castWrite := by check_block

private theorem split16 : sourceBlock 16 =
    sourceSlice 256 10 ++ (sourceSlice 266 1 ++ (sourceSlice 267 1 ++
      (sourceSlice 268 1 ++ sourceSlice 269 3))) := by
  change sourceSlice 256 (10 + (1 + (1 + (1 + 3)))) = _
  simp only [sourceSlice_append]

private theorem split17 : sourceBlock 17 =
    sourceSlice 272 3 ++ (sourceSlice 275 1 ++ (sourceSlice 276 4 ++
      (sourceSlice 280 1 ++ sourceSlice 281 7))) := by
  change sourceSlice 272 (3 + (1 + (4 + (1 + 7)))) = _
  simp only [sourceSlice_append]

private theorem split18 : sourceBlock 18 =
    sourceSlice 288 2 ++ (sourceSlice 290 1 ++ sourceSlice 291 13) := by
  change sourceSlice 288 (2 + (1 + 13)) = _
  simp only [sourceSlice_append]

private theorem split20 : sourceBlock 20 =
    sourceSlice 320 8 ++ (sourceSlice 328 1 ++ sourceSlice 329 7) := by
  change sourceSlice 320 (8 + (1 + 7)) = _
  simp only [sourceSlice_append]

private theorem split23 : sourceBlock 23 =
    sourceSlice 368 7 ++ (sourceSlice 375 1 ++ sourceSlice 376 8) := by
  change sourceSlice 368 (7 + (1 + 8)) = _
  simp only [sourceSlice_append]

theorem block16_eq : sourceBlock 16 = block16.map castWrite := by
  rw [split16, writes266, writes268]
  check_block

theorem block17_eq : sourceBlock 17 = block17.map castWrite := by
  rw [split17, writes275, writes280]
  check_block

theorem block18_eq : sourceBlock 18 = block18.map castWrite := by
  rw [split18, writes290]
  check_block

theorem block20_eq : sourceBlock 20 = block20.map castWrite := by
  rw [split20, writes328]
  check_block

theorem block23_eq : sourceBlock 23 = block23.map castWrite := by
  rw [split23, writes375]
  check_block

end Zcash.Snark.Keygen.RegionWritesSource
