import Ironwood.Snark.Keygen.CertificateRegionWritesChecks

namespace Zcash.Snark.Keygen

open Halo2 Zcash.Circuits Zcash.Circuits.Action
open RegionWritesSource

set_option maxRecDepth 10000 in
/-- The placed region writes from exact Action synthesis, in compiler order and including repeats. -/
theorem actionRegionAssignments_eq_reduced :
    Layout.regionAssignments actionReducedRegionStarts (indexedRegions actionReducedOperations 0).1 =
      actionRegionWriteData.map (fun (c, r, v) => (c, r, (v : Fp))) := by
  change _ = actionRegionWriteData.map castWrite
  rw [sourceRegions_eq_blocks]
  simp only [sourceBlocks, Nat.reduceAdd,
    block0_eq, block1_eq, block2_eq, block3_eq, block4_eq, block5_eq, block6_eq, block7_eq,
    block8_eq, block9_eq, block10_eq, block11_eq, block12_eq, block13_eq, block14_eq, block15_eq,
    block16_eq, block17_eq, block18_eq, block19_eq, block20_eq, block21_eq, block22_eq, block23_eq,
    block24_eq, actionRegionWriteData, List.flatten_cons, List.flatten_nil, List.map_append,
    List.map_nil]

end Zcash.Snark.Keygen
