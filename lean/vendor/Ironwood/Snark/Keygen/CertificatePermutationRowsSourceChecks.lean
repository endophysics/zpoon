import Ironwood.Snark.Keygen.CertificatePermutationRowsSourceFullWidth

namespace Zcash.Snark.Keygen.PermutationRowsSource

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option pp.maxSteps 1600

theorem block4 : sourceBlock 269 2 = witnessBlock 416 87 128 1 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem block5Rest : sourceBlock 272 8 = witnessBlock 835 20 129 3 :=
  beq_iff_eq.mp (by decide +kernel)

theorem block5 : sourceBlock 271 9 = witnessBlock 503 352 129 3 :=
  sourceBlock_join (second := 8) (right := 20) (rightConstants := 3) fullWidth271 block5Rest

theorem block6 : sourceBlock 280 6 = witnessBlock 855 348 132 1 :=
  beq_iff_eq.mp (by decide +kernel)

private theorem block7Rest : sourceBlock 287 11 = witnessBlock 1535 10 133 3 :=
  beq_iff_eq.mp (by decide +kernel)

theorem block7 : sourceBlock 286 12 = witnessBlock 1203 342 133 3 :=
  sourceBlock_join (second := 11) (right := 10) (rightConstants := 3) fullWidth286 block7Rest

end Zcash.Snark.Keygen.PermutationRowsSource
