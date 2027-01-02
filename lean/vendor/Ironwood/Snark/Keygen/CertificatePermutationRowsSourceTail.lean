import Ironwood.Snark.Keygen.CertificatePermutationRowsSourceFullWidth

namespace Zcash.Snark.Keygen.PermutationRowsSource

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option pp.maxSteps 1600

private theorem block8Rest : sourceBlock 299 37 = witnessBlock 1877 100 136 15 :=
  beq_iff_eq.mp (by decide +kernel)

theorem block8 : sourceBlock 298 38 = witnessBlock 1545 432 136 15 :=
  sourceBlock_join (second := 37) (right := 100) (rightConstants := 15) fullWidth298 block8Rest

private theorem block9Rest : sourceBlock 337 46 = witnessBlock 2309 83 151 14 :=
  beq_iff_eq.mp (by decide +kernel)

theorem block9 : sourceBlock 336 47 = witnessBlock 1977 415 151 14 :=
  sourceBlock_join (second := 46) (right := 83) (rightConstants := 14) fullWidth336 block9Rest

private theorem block10Rest : sourceBlock 384 20 = witnessBlock 2724 98 165 17 :=
  beq_iff_eq.mp (by decide +kernel)

theorem block10 : sourceBlock 383 21 = witnessBlock 2392 430 165 17 :=
  sourceBlock_join (second := 20) (right := 98) (rightConstants := 17) fullWidth383 block10Rest

end Zcash.Snark.Keygen.PermutationRowsSource
