import Ironwood.Snark.Keygen.CertificatePermutationRowsSource

namespace Zcash.Snark.Keygen.PermutationRowsSource

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option pp.maxSteps 1600

theorem block0 : sourceBlock 0 75 = witnessBlock 0 104 0 32 :=
  beq_iff_eq.mp (by decide +kernel)
theorem block1 : sourceBlock 75 64 = witnessBlock 104 104 32 32 :=
  beq_iff_eq.mp (by decide +kernel)
theorem block2 : sourceBlock 139 64 = witnessBlock 208 104 64 32 :=
  beq_iff_eq.mp (by decide +kernel)
theorem block3 : sourceBlock 203 66 = witnessBlock 312 104 96 32 :=
  beq_iff_eq.mp (by decide +kernel)

end Zcash.Snark.Keygen.PermutationRowsSource
